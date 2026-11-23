"""The physics hookup must compute through Bend, hold manifests to the contract, and write only its outputs."""

from contextlib import redirect_stderr, redirect_stdout
import copy
from fractions import Fraction
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))


def load_runner():
    """Load experiments/physics/canonical/run.py by path without leaving bytecode beside it."""
    previous, sys.dont_write_bytecode = sys.dont_write_bytecode, True
    try:
        spec = importlib.util.spec_from_file_location("canonical_physics_run", ROOT / "experiments/physics/canonical/run.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module
    finally:
        sys.dont_write_bytecode = previous


runner = load_runner()
HAS_SYMPY = importlib.util.find_spec("sympy") is not None


def toolchain_available():
    previous, sys.dont_write_bytecode = sys.dont_write_bytecode, True
    try:
        runner.Backend()
    except runner.SetupError:
        return False
    finally:
        sys.dont_write_bytecode = previous
    return True


TOOLCHAIN = toolchain_available()
SOURCE = {"citation": "fixture", "year": 2026, "url": "https://example.org/fixture"}
ARITHMETIC = "A↑τ ≅ ε↑a\nA↑b ≅ ε↑c\n\nA↑τ ≅ ε↑r\nA↑r ≅ ε↑a\n\nε↑x ε↑x ≅ ε↑y\n"
ROOTS = "A↑τ ≅ ε↑r\nA↑r ≅ ε↑a\n"


def entry(ident, area, units, value, uncertainty=0.1):
    return {"id": ident, "area": area, "part": "B", "quantity": ident, "value": value,
            "uncertainty": uncertainty, "units": units, "source": SOURCE, "tests": "fixture",
            "reference": {"value": None, "uncertainty": None, "status": "open", "note": "none", "source": SOURCE},
            "correlated_with": []}


def bind(value, provenance, input_id=None, what="a fixture number"):
    return {"value": value, "what": what, "provenance": provenance, "input_id": input_id}


def row(ident, area, units, status, prior_status, **fields):
    result = {"id": ident, "area": area, "prior_status": prior_status, "status": status, "units": units,
              "formula": None, "formula_source": None, "value": None, "prior_value": None,
              "parity_relative_error": None, "missing": None}
    result.update(fields)
    return result


def fixture():
    """Two small domains: a product, a chained square root, a branch choice, an input, a resisted row."""
    catalogue = {"schema_version": 1, "entries": [
        entry("t.product", "mechanics", "1", 6.05), entry("t.root", "mechanics", "m", 2.83, 0.01),
        entry("t.branch", "quantum", "1", -2.0), entry("t.input", "quantum", "kg", 3.0),
        entry("t.open", "quantum", "1", 1.0), entry("t.resisted", "thermodynamics", "1", 1.0),
        entry("t.constant", "EM", "1", 2.0)]}
    prior = {
        "t.product": {"value": 6.0, "uncertainty": 0, "status": "derived", "units": "1", "note": "prior product"},
        "t.root": {"value": 2.8284271247461903, "uncertainty": None, "status": "derived", "units": "m",
                   "note": "prior root", "input_ids": ["t.constant"]},
        "t.branch": {"value": -2.0, "uncertainty": {"minus": 0.1, "plus": 0.2}, "status": "derived",
                     "units": "1", "note": "prior branch"},
        "t.input": {"value": 3.0, "uncertainty": 0.1, "status": "input", "units": "kg", "note": "fitted"},
        "t.resisted": {"value": 1.0, "uncertainty": 0, "status": "derived", "units": "1", "note": "a sum over states"},
        "t.constant": {"value": 2.0, "uncertainty": 0.1, "status": "input", "units": "1", "note": "supplied"},
    }
    alpha = {"domain": "alpha", "rows": [
        row("t.product", "mechanics", "1", "expressed", "derived", formula="c = a b",
            steps=[{"source": "arith.n", "scope": 1, "interpretation": "real",
                    "bindings": {"a": bind("2", "catalogue:t.constant", "t.constant"), "b": bind("3", "row-parameter")},
                    "domains": {}, "output": "c"}],
            value=6.0, prior_value=6.0, parity_relative_error=0.0),
        row("t.root", "mechanics", "m", "expressed", "derived", formula="y = 2 sqrt(a)",
            steps=[{"source": "arith.n", "scope": 2, "interpretation": "real",
                    "bindings": {"a": bind("2", "catalogue:t.constant", "t.constant")},
                    "domains": {"r": ["positive"]}, "output": "r"},
                   {"source": "arith.n", "scope": 3, "interpretation": "real",
                    "bindings": {"x": bind("@r", "chained")}, "domains": {}, "output": "y"}],
            value=2.8284271247461903, prior_value=2.8284271247461903, parity_relative_error=0.0),
        row("t.input", "quantum", "kg", "input", "input", prior_value=3.0),
    ]}
    beta = {"domain": "beta", "rows": [
        row("t.branch", "quantum", "1", "expressed", "derived", formula="r = -sqrt(a)",
            steps=[{"source": "roots.n", "scope": 1, "interpretation": "real",
                    "bindings": {"a": bind("4", "row-parameter")}, "domains": {"r": ["negative"]}, "output": "r"}],
            value=-2.0, prior_value=-2.0, parity_relative_error=0.0),
        row("t.resisted", "thermodynamics", "1", "resisted", "derived", formula="Z = sum over states",
            prior_value=1.0, missing={"idea": "A total over a number of terms that is not written out",
                                      "why": "a scope is a finite fixed text",
                                      "smallest_change": "a way to say 'for every state'", "kind": "new-syntax"}),
        row("t.open", "quantum", "1", "no-prior-formula", "none"),
    ]}
    return {"catalogue": catalogue, "prior": prior,
            "manifests": {"alpha": alpha, "beta": beta},
            "sources": {"alpha": {"arith.n": ARITHMETIC}, "beta": {"roots.n": ROOTS}}}


class Workspace:
    """A temporary manifest root, catalogue and prior file, apart from the repository."""

    def __init__(self, test, data=None):
        temporary = tempfile.TemporaryDirectory(prefix="canonical-physics-test-")
        test.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name).resolve()
        self.root, self.output = self.base / "root", self.base / "out"
        self.data = data or fixture()
        self.write()

    def write(self):
        (self.base / "catalogue").mkdir(exist_ok=True)
        (self.base / "catalogue" / "mini.json").write_text(json.dumps(self.data["catalogue"]), encoding="utf-8")
        (self.base / "prior.json").write_text(json.dumps(self.data["prior"]), encoding="utf-8")
        for domain, manifest in self.data["manifests"].items():
            (self.root / domain).mkdir(parents=True, exist_ok=True)
            text = manifest if isinstance(manifest, str) else json.dumps(manifest, ensure_ascii=False)
            (self.root / domain / "manifest.json").write_text(text, encoding="utf-8")
            for name, source in self.data["sources"].get(domain, {}).items():
                (self.root / domain / name).write_text(source, encoding="utf-8")

    def context(self):
        entries = {item["id"]: item for item in self.data["catalogue"]["entries"]}
        return runner.Context(entries, self.data["prior"], ROOT)

    def manifest(self, domain):
        return runner.load_manifest(self.root / domain, self.context())

    def run(self, *arguments):
        stdout, stderr = io.StringIO(), io.StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            code = runner.main(["--root", str(self.root), "--catalogue", str(self.base / "catalogue"),
                                "--prior", str(self.base / "prior.json"), "--output", str(self.output),
                                *arguments])
        return code, stdout.getvalue(), stderr.getvalue()

    def read(self, name):
        return json.loads((self.output / name).read_text(encoding="utf-8"))

    def report_row(self, ident):
        return next(item for item in self.read("report.json")["rows"] if item["id"] == ident)


def without_expressed(data):
    """The same fixture with every expressed row removed, so no compiler is needed."""
    for manifest in data["manifests"].values():
        manifest["rows"] = [item for item in manifest["rows"] if item["status"] != "expressed"]
    return data


def files(path):
    return {item.relative_to(path).as_posix(): (hashlib.sha256(item.read_bytes()).hexdigest(), item.stat().st_mtime_ns)
            for item in sorted(Path(path).rglob("*")) if item.is_file()}


class ExactValueTests(unittest.TestCase):
    def test_binding_values_are_exact_and_never_evaluated(self):
        self.assertEqual(runner.parse_exact("0.1"), ("number", Fraction(1, 10)))
        self.assertEqual(runner.parse_exact("-1/3"), ("number", Fraction(-1, 3)))
        self.assertEqual(runner.parse_exact("6.62607015e-34"), ("number", Fraction(662607015, 10**42)))
        self.assertEqual(runner.parse_exact("299792458"), ("number", Fraction(299792458)))
        self.assertEqual(runner.parse_exact("e"), ("e", None))
        self.assertEqual(runner.parse_exact("pi"), ("pi", None))
        self.assertEqual(runner.parse_exact("@r"), ("chain", "r"))
        for value in ("1/0", "__import__('os').system('echo bad')", "nan", "inf", "2**5", "2*3", "1e999999",
                      "sqrt(2)", "@", "@ab", "@ε", "", " 2", 2.0, None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                runner.parse_exact(value)

    def test_relative_error_follows_the_contract_and_stays_finite(self):
        self.assertEqual(runner.relative_error(1.5, 1.0), 0.5)
        self.assertEqual(runner.relative_error(0.0, 0.0), 0.0)
        self.assertTrue(runner.relative_error(1.0, 0.0) <= sys.float_info.max)
        self.assertIsNone(runner.relative_error(None, 1.0))
        self.assertTrue(runner.agrees(1.0 + 1e-12, 1.0, 1e-9))
        self.assertFalse(runner.agrees(1e-30, 0.0, 1e-9))
        self.assertTrue(runner.agrees(1e-30, 0.0, 1e-9, absolute=1e-20))

    def test_a_step_that_runs_too_long_is_interrupted(self):
        def spin():
            end = time.time() + 5
            while time.time() < end:
                pass
            return "finished"

        with self.assertRaises(runner.StepTimeout):
            runner.with_deadline(0.05, spin)
        self.assertEqual(runner.with_deadline(0, lambda: "no limit"), "no limit")


class ContractTests(unittest.TestCase):
    def violations(self, change, domain="alpha"):
        data = fixture()
        change(data["manifests"][domain])
        manifest = Workspace(self, data).manifest(domain)
        return manifest["violations"] + [text for item in manifest["rows"] for text in item["violations"]]

    def test_the_fixture_follows_the_contract(self):
        work = Workspace(self)
        for domain in ("alpha", "beta"):
            manifest = work.manifest(domain)
            self.assertEqual(manifest["violations"], [])
            for item in manifest["rows"]:
                self.assertEqual((item["violations"], item["warnings"]), ([], []), item["id"])

    def test_each_departure_from_the_contract_is_named(self):
        def step(manifest):
            return manifest["rows"][0]["steps"][0]

        cases = {
            "not in the observation catalogue": lambda m: m["rows"][0].update(id="t.unknown"),
            "area is 'quantum' but the catalogue has 'mechanics'": lambda m: m["rows"][0].update(area="quantum"),
            "units is 'kg' but the catalogue has '1'": lambda m: m["rows"][0].update(units="kg"),
            "prior_status is 'input' but the prior predictions file has status 'derived'":
                lambda m: m["rows"][0].update(prior_status="input"),
            "status must be": lambda m: m["rows"][0].update(status="done"),
            "status input is for prior-model inputs": lambda m: m["rows"][0].update(status="input", steps=[], value=None),
            "nonempty list of steps": lambda m: m["rows"][0].update(steps=[]),
            "needs the value computed through N": lambda m: m["rows"][0].update(value=None),
            "value must be a finite number or null": lambda m: m["rows"][0].update(value="6.0"),
            "prior_value is 7.0 but the prior predictions file has 6.0": lambda m: m["rows"][0].update(prior_value=7.0),
            "parity_relative_error must be": lambda m: m["rows"][0].update(parity_relative_error=-1),
            "must be null on a row that is not expressed": lambda m: m["rows"][2].update(value=3.0),
            "steps are only for expressed rows": lambda m: m["rows"][2].update(steps=[{"source": "arith.n"}]),
            "must stay inside the domain folder": lambda m: step(m).update(source="../beta/roots.n"),
            "does not exist in the domain folder": lambda m: step(m).update(source="absent.n"),
            "source must name a .n file": lambda m: step(m).update(source="arith.txt"),
            "scope must be a one-based whole number": lambda m: step(m).update(scope=0),
            "interpretation must be": lambda m: step(m).update(interpretation="complex"),
            "output must be one letter": lambda m: step(m).update(output="ε"),
            "is itself bound": lambda m: step(m).update(output="a"),
            "expected an exact decimal": lambda m: step(m)["bindings"]["a"].update(value="2*3"),
            "binding key 'ab' must be one letter": lambda m: step(m)["bindings"].update(ab=bind("2", "row-parameter")),
            "provenance must be catalogue:<id> or one of": lambda m: step(m)["bindings"]["b"].update(provenance="guess"),
            "does not name a catalogue id": lambda m: step(m)["bindings"]["a"].update(provenance="catalogue:t.none"),
            "input_id 't.none' is not a catalogue id": lambda m: step(m)["bindings"]["a"].update(input_id="t.none"),
            "no earlier step in this row produces 'q'": lambda m: step(m)["bindings"]["b"].update(value="@q", provenance="chained"),
            "a chained value needs provenance chained":
                lambda m: m["rows"][1]["steps"][1]["bindings"]["x"].update(provenance="row-parameter"),
            "provenance chained needs the value": lambda m: step(m)["bindings"]["b"].update(provenance="chained"),
            "must list some of: positive": lambda m: step(m).update(domains={"c": ["whole"]}),
            "rows must be a list": lambda m: m.update(rows={}),
            "domain must be a nonempty string": lambda m: m.update(domain=""),
        }
        for expected, change in cases.items():
            with self.subTest(expected=expected):
                found = self.violations(change)
                self.assertTrue(any(expected in text for text in found), found)

    def test_a_resisted_row_must_name_the_missing_idea(self):
        found = self.violations(lambda m: m["rows"][1].update(missing=None), "beta")
        self.assertTrue(any("which idea is missing" in text for text in found), found)
        found = self.violations(lambda m: m["rows"][1]["missing"].update(kind="hard"), "beta")
        self.assertTrue(any("missing.kind must be one of" in text for text in found), found)
        found = self.violations(lambda m: m["rows"][1]["missing"].update(idea=" "), "beta")
        self.assertTrue(any("missing.idea must be a nonempty string" in text for text in found), found)

    def test_rows_need_a_prior_prediction_to_be_expressed_or_resisted(self):
        def change(manifest):
            manifest["rows"][2].update(status="resisted", missing=copy.deepcopy(manifest["rows"][1]["missing"]))

        found = self.violations(change, "beta")
        self.assertTrue(any("there is no prior prediction" in text for text in found), found)

    def test_a_catalogue_row_is_claimed_once(self):
        data = fixture()
        data["manifests"]["beta"]["rows"].append(copy.deepcopy(data["manifests"]["alpha"]["rows"][2]))
        work = Workspace(self, data)
        manifests = [work.manifest("alpha"), work.manifest("beta")]
        runner.flag_duplicates(manifests)
        self.assertEqual(manifests[0]["rows"][2]["violations"], [])
        self.assertIn("already claimed by alpha/manifest.json row 3", manifests[1]["rows"][3]["violations"][0])

    def test_unreadable_and_ambiguous_json_is_refused(self):
        for text in ("{not json", '{"domain": "alpha", "domain": "alpha", "rows": []}', '{"domain": "alpha", "rows": [NaN]}', "[]"):
            with self.subTest(text=text):
                data = fixture()
                data["manifests"]["alpha"] = text
                manifest = Workspace(self, data).manifest("alpha")
                self.assertTrue(manifest["violations"], text)
                self.assertEqual(manifest["rows"], [])

    def test_a_json_number_is_read_as_the_decimal_written_and_flagged(self):
        data = fixture()
        text = json.dumps(data["manifests"]["alpha"]).replace('"value": "3"', '"value": 0.1')
        self.assertIn('"value": 0.1', text)
        data["manifests"]["alpha"] = text
        item = Workspace(self, data).manifest("alpha")["rows"][0]
        self.assertEqual(item["violations"], [])
        self.assertEqual(item["steps"][0]["bindings"]["b"]["parsed"], ("number", Fraction(1, 10)))
        self.assertTrue(any("JSON number" in text for text in item["warnings"]), item["warnings"])

    def test_oddities_that_do_not_break_the_contract_are_warnings(self):
        data = fixture()
        alpha = data["manifests"]["alpha"]
        alpha["domain"] = "renamed"
        alpha["rows"][0]["formula_source"] = "experiments/physics/ToE/src/no-such-file.py:12"
        del alpha["rows"][2]["missing"]
        manifest = Workspace(self, data).manifest("alpha")
        self.assertEqual(manifest["violations"], [])
        self.assertTrue(any("differs from its folder name" in text for text in manifest["warnings"]))
        self.assertTrue(any("does not name an existing repository path" in text for text in manifest["rows"][0]["warnings"]))
        self.assertTrue(any("missing is absent" in text for text in manifest["rows"][2]["warnings"]))
        self.assertEqual([item["violations"] for item in manifest["rows"]], [[], [], []])


class DiscoveryTests(unittest.TestCase):
    def test_domain_folders_with_a_manifest_are_found(self):
        work = Workspace(self)
        (work.root / "pending").mkdir()
        (work.root / ".hidden").mkdir()
        (work.root / "notes.txt").write_text("not a domain")
        found, without = runner.discover(work.root)
        self.assertEqual([path.name for path in found], ["alpha", "beta"])
        self.assertEqual(without, ["pending"])
        found, without = runner.discover(work.root, ["beta"])
        self.assertEqual([path.name for path in found], ["beta"])

    def test_missing_domains_and_empty_roots_are_setup_errors(self):
        work = Workspace(self, without_expressed(fixture()))
        code, _, error = work.run("--domain", "gamma")
        self.assertEqual(code, 2)
        self.assertIn("gamma", error)
        empty = work.base / "nothing"
        empty.mkdir()
        stderr = io.StringIO()
        with redirect_stdout(io.StringIO()), redirect_stderr(stderr):
            code = runner.main(["--root", str(empty), "--output", str(work.output)])
        self.assertEqual(code, 2)
        self.assertIn("manifest.json", stderr.getvalue())
        self.assertFalse(work.output.exists())

    def test_one_domain_can_be_run_alone(self):
        work = Workspace(self, without_expressed(fixture()))
        code, out, error = work.run("--domain", "beta")
        self.assertEqual(code, 0, error)
        self.assertEqual(list(work.read("coverage.json")["by_domain"]), ["beta"])
        self.assertEqual(work.read("predictions.json"), {})


class PassThroughTests(unittest.TestCase):
    def test_inputs_pass_through_unchanged_and_need_no_compiler(self):
        work = Workspace(self, without_expressed(fixture()))
        code, out, error = work.run("--bend", "/nonexistent/bend")
        self.assertEqual(code, 0, error)
        self.assertEqual(work.read("predictions.json"), {"t.input": work.data["prior"]["t.input"]})
        report = work.read("report.json")
        self.assertEqual(report["tools"]["sympy"], None)
        self.assertEqual(work.report_row("t.input")["outcome"], "passed-through")
        self.assertEqual(work.report_row("t.resisted")["outcome"], "open")
        self.assertEqual(work.report_row("t.resisted")["scorer"],
                         {"canonical": {"verdict": "open", "pull": None}, "prior": {"verdict": "pass", "pull": 0.0}})
        self.assertIn("not a derivation from FTN", out)

    def test_missing_ideas_are_gathered_with_the_rows_they_block(self):
        data = without_expressed(fixture())
        again = copy.deepcopy(data["manifests"]["beta"]["rows"][0])
        again.update(id="t.product", area="mechanics", prior_value=6.0)
        again["missing"]["idea"] = "a total over a number of terms that is NOT written out."
        data["manifests"]["alpha"]["rows"].append(again)
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 0, error)
        coverage = work.read("coverage.json")
        self.assertEqual(len(coverage["missing_ideas"]), 1)
        idea = coverage["missing_ideas"][0]
        self.assertEqual(idea["rows_blocked"], ["t.product", "t.resisted"])
        self.assertEqual((idea["kinds"], idea["domains"]), (["new-syntax"], ["alpha", "beta"]))
        self.assertEqual(coverage["rows_blocked_by_kind"], {"new-syntax": 2})
        self.assertEqual(coverage["by_area"]["mechanics"]["resisted"], 1)
        self.assertEqual(coverage["by_area"]["mechanics"]["not_in_any_manifest"], 1)
        self.assertEqual(coverage["prior_derived_predictions"]["in_no_manifest"], ["t.branch", "t.root"])
        self.assertIn("  2;   0  a total over a number of terms that is NOT written out.  [new-syntax]", out)

    def test_an_invalid_manifest_gives_exit_one_and_still_reports(self):
        data = without_expressed(fixture())
        data["manifests"]["beta"]["rows"][0]["missing"] = None
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 1, error)
        self.assertIn("which idea is missing", out)
        self.assertEqual(work.report_row("t.resisted")["outcome"], "invalid")
        self.assertFalse(work.read("report.json")["manifests"][1]["valid"])
        self.assertEqual(work.read("predictions.json"), {"t.input": work.data["prior"]["t.input"]})

    def test_a_remark_repeated_on_many_rows_is_printed_once(self):
        data = without_expressed(fixture())
        beta = data["manifests"]["beta"]["rows"]
        beta[0]["missing"] = None
        for ident, area, units, value in (("t.product", "mechanics", "1", 6.0), ("t.root", "mechanics", "m", 2.8284271247461903),
                                          ("t.branch", "quantum", "1", -2.0)):
            beta.append(row(ident, area, units, "resisted", "derived", formula="unwritten", prior_value=value))
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 1, error)
        self.assertIn("problems: 4", out)
        self.assertIn("  beta row 1 (t.resisted), row 3 (t.product), row 4 (t.root) and 1 more: "
                      "a resisted row must say which idea is missing", out)
        self.assertEqual(out.count("which idea is missing"), 1)
        self.assertEqual(work.read("coverage.json")["totals"]["invalid"], 4)

    def test_the_output_may_not_land_among_sources_or_gate_inputs(self):
        work = Workspace(self, without_expressed(fixture()))
        for target in (work.root / "alpha" / "out", ROOT / "experiments/physics" / "scorer" / "reports",
                       ROOT / "inventions/checker/benchmarks", ROOT / ".build", ROOT):
            with self.subTest(target=target):
                before = target.exists()
                work.output = target
                code, _, error = work.run()
                self.assertEqual(code, 2)
                self.assertTrue(error)
                self.assertEqual(target.exists(), before)


@unittest.skipUnless(HAS_SYMPY, "needs SymPy")
class BranchSelectionTests(unittest.TestCase):
    """Branch choice on backend results, without running Bend."""

    def result(self, status, solutions, residuals=None, conditions=None, diagnostics=()):
        residuals = residuals or tuple((0,) for _ in solutions)
        conditions = conditions or tuple(() for _ in solutions)
        return SimpleNamespace(status=status, solutions=tuple(solutions), residuals=tuple(residuals),
                               conditions=tuple(conditions), diagnostics=diagnostics)

    def test_two_values_for_the_output_are_ambiguous(self):
        import sympy as sp
        result = self.result("multiple", [{"r": sp.Integer(-2)}, {"r": sp.Integer(2)}],
                             ((sp.Integer(0),), (sp.Integer(0),)))
        chosen, error = runner.select_branch(sp, result, "r", False)
        self.assertIsNone(chosen)
        self.assertIn("declare a domain", error)

    def test_branches_that_agree_on_the_output_are_one_answer(self):
        import sympy as sp
        result = self.result("multiple", [{"r": sp.Integer(2), "A": sp.exp(2)}, {"r": sp.sqrt(4), "A": sp.exp(-2)}],
                             ((sp.Integer(0),), (sp.Integer(0),)))
        chosen, error = runner.select_branch(sp, result, "r", False)
        self.assertIsNone(error)
        self.assertEqual((chosen["value"], chosen["verification"]), (2.0, "backend"))

    def test_what_the_backend_left_undecided_is_checked_numerically_and_said(self):
        import sympy as sp
        unresolved = sp.cos(1) ** 2 + sp.sin(1) ** 2 - 1  # zero, but not simplified to 0
        self.assertNotEqual(unresolved, 0)
        condition = sp.Gt(sp.sqrt(2) - sp.Rational(1414, 1000), 0, evaluate=False)
        result = self.result("unresolved", [{"r": sp.sqrt(2)}], ((unresolved,),), ((condition,),))
        chosen, error = runner.select_branch(sp, result, "r", False)
        self.assertIsNone(error)
        self.assertEqual((chosen["verification"], chosen["backend_status"]), ("numeric", "unresolved"))
        self.assertEqual(chosen["value"], 2 ** 0.5)
        chosen, error = runner.select_branch(sp, result, "r", True)
        self.assertIsNone(chosen)
        self.assertIn("the backend reports unresolved", error)

    def test_a_false_equation_or_domain_rejects_the_branch(self):
        import sympy as sp
        wrong = self.result("unresolved", [{"r": sp.sqrt(2)}], ((sp.Rational(1, 10**20),),))
        self.assertIn("not verified", runner.select_branch(sp, wrong, "r", False)[1])
        outside = self.result("conditional", [{"r": sp.sqrt(2)}], ((sp.Integer(0),),),
                              ((sp.Lt(sp.sqrt(2), 1, evaluate=False),),))
        self.assertIn("domain is violated", runner.select_branch(sp, outside, "r", False)[1])
        free = self.result("underdetermined", [{"r": sp.Symbol("t") + 1}], ((sp.Integer(0),),))
        self.assertIn("still depends on t", runner.select_branch(sp, free, "r", False)[1])
        self.assertIn("inconsistent", runner.select_branch(sp, self.result("inconsistent", []), "r", False)[1])

    def test_outputs_become_floats_only_when_they_are_real_numbers(self):
        import sympy as sp
        self.assertEqual(runner.to_float(sp, sp.Rational(1, 3)), 1 / 3)
        self.assertEqual(runner.to_float(sp, sp.Rational(1, 10**122)), 1e-122)
        unsimplified_zero = sp.sqrt(sp.sqrt(2) + 1) * sp.sqrt(sp.sqrt(2) - 1) - 1
        self.assertEqual(runner.to_float(sp, unsimplified_zero), 0.0)
        for value in (sp.I, sp.oo, sp.Integer(10) ** 400, sp.exp(-1000), sp.Symbol("x")):
            with self.subTest(value=value), self.assertRaises(ValueError):
                runner.to_float(sp, value)


@unittest.skipUnless(TOOLCHAIN, "needs Bend 2 and SymPy")
class ToolchainTests(unittest.TestCase):
    def test_spin_force_suite_distinguishes_derived_conditional_and_open(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, "-B", str(ROOT / "experiments/physics/canonical/rule_suite.py"),
                 "--legacy-catalogue", "--output", directory], cwd=ROOT,
                capture_output=True, text=True, timeout=180)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            report = json.loads((Path(directory) / "report.json").read_text())
            predictions = json.loads((Path(directory) / "predictions.json").read_text())
            comparisons = json.loads((Path(directory) / "comparisons.json").read_text())["comparisons"]
        rows = {r["id"]: r for r in report["rows"]}
        catalogue = runner.load_scorer().load_catalogue(ROOT / "experiments/physics/scorer/catalogue")
        self.assertEqual(set(rows), {e["id"] for e in catalogue["entries"]})
        self.assertEqual(report["coverage"]["blank"], sum(r["prediction"] is None for r in rows.values()))
        self.assertEqual(rows["gravity.gw170817.absolute_speed_difference"]["status"], "candidate")
        self.assertEqual(predictions["gravity.gw170817.absolute_speed_difference"]["value"], 0)
        self.assertEqual(rows["strong.isospin.neutron_proton.borsanyi2015"]["status"], "conditional")
        self.assertEqual(rows["particle.proton.lifetime_limit"]["status"], "conditional bound")
        self.assertTrue(rows["particle.proton.lifetime_limit"]["bound_compatible"])
        self.assertNotIn("particle.proton.lifetime_limit", predictions)
        electron_limit = rows["particle.electron.lifetime_limit"]
        self.assertEqual(electron_limit["status"], "conditional bound")
        self.assertNotIn("particle.electron.lifetime_limit", predictions)
        for ident in ("cp.electron_edm_abs_hff_2023", "cp.neutron_edm_abs_psi_2020"):
            self.assertEqual(rows[ident]["status"], "conditional")
            self.assertEqual(predictions[ident]["value"], 0)
            self.assertTrue(rows[ident]["bound_compatible"])
        helium = next(c for c in comparisons if c["model"] == "Correlated helium ionization interval")
        self.assertGreater(helium["lower"], 1.8064)
        self.assertLess(helium["upper"], 1.898)
        self.assertLess(helium["lower"], helium["upper"])
        self.assertIsNone(rows["atomic.ionization.he.neutral"]["prediction"])
        self.assertEqual(sum(c["model"] == "Shared liquid-drop coefficients" for c in comparisons), 21)
        self.assertEqual(rows["em.alpha_zero"]["status"], "conditional")
        self.assertAlmostEqual(predictions["em.alpha_zero"]["value"], 1 / 137, places=15)
        self.assertEqual(rows["em.alpha_zero"]["verdict"], "fail")
        calculation = rows["em.alpha_zero"]["derivations"][0]["calculation"]
        self.assertEqual(calculation["effect_of_doubling_static_strength"]["factor_in_alpha"], "2")
        self.assertEqual(predictions["gravity.llr.dotG_over_G_2021"]["value"], 0.0)
        self.assertEqual(predictions["gravity.double_pulsar.shapiro_shape_ratio"]["value"], 1.0)
        self.assertEqual(predictions["weak.neutron_lifetime_beam_minus_bottle"]["value"], 0.0)
        self.assertEqual(predictions["qed.electron_anomaly_rb2020_history"]["value"], 0.0)
        self.assertEqual(predictions["qed.muon_anomaly_2025"]["value"], 0.0)
        self.assertAlmostEqual(predictions["quantum.chsh.aspect1982"]["value"], 2 * 2**0.5, places=12)
        self.assertEqual(predictions["cosmology.n_s"]["value"], 1.0)
        self.assertEqual(predictions["cosmology.cmb_mu_abs_limit"]["value"], 0.0)
        self.assertEqual(predictions["cosmology.cmb_y_abs_limit"]["value"], 0.0)
        self.assertEqual(sum(report["coverage"]["gaps_by_category"].values()), report["coverage"]["blank"])
        self.assertTrue(all(r["why_blank"] and r["gap_category"] for r in rows.values() if r["prediction"] is None))

    def test_deduced_run_audits_every_domain(self):
        # Iterating the catalogue with only the spin-force calculator used to
        # leave complete model domains untouched.
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            result = subprocess.run(
                [sys.executable, "-B", str(ROOT / "experiments/physics/canonical/deduced.py"),
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, timeout=120, check=False)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            report = json.loads((output / "report.json").read_text())
            predictions = json.loads((output / "predictions.json").read_text())
        scorer = runner.load_scorer()
        catalogue = scorer.load_catalogue(ROOT / "experiments/physics/scorer/catalogue")
        rows = {row["id"]: row for row in report["rows"]}
        self.assertEqual(len(rows), len(report["rows"]))
        self.assertEqual(set(rows), {entry["id"] for entry in catalogue["entries"]})
        for ident, row in rows.items():
            self.assertTrue(row["models"], ident)
            if row["prediction"] is None:
                self.assertTrue(row["why_blank"], ident)
                self.assertNotIn(ident, predictions)
            else:
                self.assertEqual(predictions[ident]["input_ids"], [])
        self.assertEqual(predictions["ckm.first_row_unitarity_pdg2025"]["value"], 1.0)
        self.assertEqual(predictions["relativity.ives_stilwell.botermann2014"]["value"], 0.0)
        self.assertEqual(predictions["cosmology.cmb_temperature_evolution_beta_2014"]["value"], 0.0)
        self.assertNotIn("cosmology.N_eff_planck_bao", predictions)
        hydrogen = rows["atomic.hydrogen_1s2s_2013"]["symbolic_n_replay"]
        self.assertIn("planck_constant", hydrogen["expression"])
        self.assertNotIn("atomic.hydrogen_1s2s_2013", predictions)

    def test_expressed_rows_are_computed_through_bend_and_scored(self):
        work = Workspace(self)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        self.assertIn("every expressed row reproduces", out)
        predictions = work.read("predictions.json")
        self.assertEqual(set(predictions), {"t.product", "t.root", "t.branch", "t.input"})
        product = predictions["t.product"]
        self.assertEqual(set(product), {"value", "uncertainty", "status", "units", "note", "input_ids"})
        self.assertEqual((product["value"], product["uncertainty"], product["status"], product["units"]),
                         (6.0, 0, "derived", "1"))
        self.assertEqual(product["input_ids"], ["t.constant"])
        self.assertTrue(product["note"].startswith(
            "Prior-model formula written in canonical N (expressibility check; not an FTN derivation)"))
        self.assertIn("a [catalogue:t.constant], b [row-parameter]", product["note"])
        self.assertEqual(predictions["t.branch"]["uncertainty"], {"minus": 0.1, "plus": 0.2})
        self.assertNotIn("input_ids", predictions["t.branch"])
        self.assertIsNone(predictions["t.root"]["uncertainty"])
        self.assertEqual(predictions["t.input"], work.data["prior"]["t.input"])
        # The file is a valid prediction document for the unmodified scorer.
        scoring = runner.load_scorer()
        scored = scoring.score(scoring.load_catalogue(work.base / "catalogue"), predictions)
        self.assertEqual(scored["summary"]["derived"], 3)
        item = work.report_row("t.product")
        self.assertEqual(item["scorer"]["canonical"], item["scorer"]["prior"])
        self.assertEqual(item["scorer"]["canonical"]["verdict"], "pass")
        self.assertAlmostEqual(item["scorer"]["canonical"]["pull"], -0.5)
        self.assertEqual((item["outcome"], item["parity"], item["parity_relative_error"]), ("reproduced", "ok", 0.0))
        self.assertEqual(item["steps"][0]["statements"], ["A↑τ ≅ ε↑a", "A↑b ≅ ε↑c"])
        self.assertEqual(item["steps"][0]["bindings"]["a"]["matches_catalogue"], True)
        coverage = work.read("coverage.json")
        self.assertEqual(coverage["totals"]["expressed_reproduced"], 3)
        self.assertEqual(coverage["prior_derived_predictions"]["computed_through_N"], 3)
        self.assertEqual(coverage["by_domain"]["alpha"]["expressed"], 2)
        self.assertEqual(coverage["by_area"]["quantum"]["expressed_reproduced"], 1)
        self.assertEqual(coverage["inputs_of_computed_rows"]["bindings_by_provenance"],
                         {"catalogue": 2, "chained": 1, "row-parameter": 2})
        report = work.read("report.json")
        self.assertEqual(report["scorer"]["verdicts_on_the_rows_computed_through_N"],
                         {"canonical": {"pass": 2, "partial": 1}, "prior": {"pass": 2, "partial": 1}})
        self.assertEqual(report["scorer"]["expressed_rows_with_a_different_verdict"], [])
        self.assertTrue(out.startswith("\n".join(report["summary"])))
        self.assertIn("scorer, on the 3 rows computed through N: 2 pass, 1 partial", out)
        self.assertIn("not an FTN derivation", product["note"])
        self.assertIn("none of these values is a new prediction of FTN", report["statement"])

    def test_fitted_numbers_and_altered_catalogue_values_stay_visible(self):
        data = fixture()
        product = data["manifests"]["alpha"]["rows"][0]
        product["steps"][0]["bindings"]["a"]["value"] = "2.5"
        product["steps"][0]["bindings"]["b"]["provenance"] = "prior-model-fitted"
        product.update(value=7.5, prior_value=7.5)
        data["prior"]["t.product"]["value"] = 7.5
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        fed = work.read("coverage.json")["inputs_of_computed_rows"]
        self.assertEqual(fed["rows_that_use_prior_model_fitted_numbers"], ["t.product"])
        self.assertEqual(fed["catalogue_bindings_that_differ_from_the_catalogue_value"],
                         [{"row": "t.product", "letter": "a", "bound": "2.5", "catalogue_id": "t.constant",
                           "catalogue_value": 2.0, "catalogue_units": "1"}])
        self.assertIn("b [prior-model-fitted]", work.read("predictions.json")["t.product"]["note"])
        self.assertIn("1 rows use numbers the prior model fitted", out)

    def test_a_scope_that_only_repeats_a_supplied_number_is_pointed_out(self):
        data = fixture()
        data["sources"]["alpha"]["arith.n"] = ARITHMETIC + "\nx↑τ ≅ y↑τ\n"
        product = data["manifests"]["alpha"]["rows"][0]
        product["steps"] = [{"source": "arith.n", "scope": 4, "interpretation": "real",
                             "bindings": {"x": bind("6.0", "prior-model-fitted")}, "domains": {}, "output": "y"}]
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        warnings = work.report_row("t.product")["warnings"]
        self.assertTrue(any("equals the supplied number bound to 'x' (prior-model-fitted)" in text for text in warnings), warnings)
        self.assertEqual(work.read("coverage.json")["inputs_of_computed_rows"]["rows_whose_value_repeats_a_supplied_number"],
                         ["t.product"])

    def test_chained_steps_feed_the_exact_earlier_output(self):
        work = Workspace(self)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        item = work.report_row("t.root")
        self.assertEqual([step["exact"] for step in item["steps"]], ["sqrt(2)", "2*sqrt(2)"])
        self.assertEqual(item["steps"][1]["chain"], "exact")
        self.assertEqual(item["value"], 2 * 2 ** 0.5)
        self.assertEqual(item["warnings"], [])
        self.assertIn("alpha/arith.n scope 2 -> arith.n scope 3", work.read("predictions.json")["t.root"]["note"])

    def test_an_undeclared_dependency_is_pointed_out(self):
        data = fixture()
        data["manifests"]["alpha"]["rows"][1]["steps"][0]["bindings"]["a"]["input_id"] = None
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        warnings = work.report_row("t.root")["warnings"]
        self.assertTrue(any("bound without an input_id" in text for text in warnings), warnings)
        self.assertTrue(any("declares input_ids that no binding carries: t.constant" in text for text in warnings), warnings)
        self.assertNotIn("input_ids", work.read("predictions.json")["t.root"])
        self.assertIn("warnings: 2", out)

    def test_the_declared_domain_selects_the_branch(self):
        for words, expected in ((["negative"], -2.0), (["positive"], 2.0), (["nonzero", "positive"], 2.0)):
            with self.subTest(words=words):
                data = fixture()
                branch = data["manifests"]["beta"]["rows"][0]
                branch["steps"][0]["domains"] = {"r": words}
                branch.update(value=expected, prior_value=expected)
                data["prior"]["t.branch"]["value"] = expected
                work = Workspace(self, data)
                code, out, error = work.run("--domain", "beta")
                self.assertEqual(code, 0, out + error)
                self.assertEqual(work.read("predictions.json")["t.branch"]["value"], expected)

    def test_without_a_domain_two_branches_are_not_guessed(self):
        data = fixture()
        data["manifests"]["beta"]["rows"][0]["steps"][0]["domains"] = {}
        work = Workspace(self, data)
        code, out, error = work.run("--domain", "beta")
        self.assertEqual(code, 1, out + error)
        self.assertIn("declare a domain that selects one", out)
        self.assertEqual(work.report_row("t.branch")["outcome"], "failed")
        self.assertNotIn("t.branch", work.read("predictions.json"))

    def test_a_parity_failure_gives_exit_one_unless_the_manifest_records_it(self):
        data = fixture()
        data["prior"]["t.product"]["value"] = 7.0
        product = data["manifests"]["alpha"]["rows"][0]
        product.update(prior_value=7.0, parity_relative_error=0.0)
        for claimed in (0.0, None, 0.5):  # silent, absent, or not the difference the value has
            with self.subTest(claimed=claimed):
                product["parity_relative_error"] = claimed
                work = Workspace(self, data)
                code, out, error = work.run()
                self.assertEqual(code, 1, out + error)
                self.assertEqual(work.report_row("t.product")["outcome"], "parity-failure")
                self.assertAlmostEqual(work.report_row("t.product")["parity_relative_error"], 1 / 7)
                self.assertNotIn("t.product", work.read("predictions.json"))
                self.assertIn("t.root", work.read("predictions.json"))
                self.assertIn("does not record that difference", out)

        product.update(parity_relative_error=1 / 7, note="The prior script rounds its inputs; the formula is the same.")
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        self.assertEqual(work.report_row("t.product")["outcome"], "documented-difference")
        self.assertIn("documented difference: t.product differs from the prior model by 0.143. "
                      "The manifest says: The prior script rounds its inputs", out)
        self.assertIn("0.143", work.read("predictions.json")["t.product"]["note"])
        self.assertEqual(work.read("coverage.json")["totals"]["expressed_with_documented_difference"], 1)

        code, out, error = work.run("--parity-tolerance", "0.2")
        self.assertEqual(code, 0, out + error)
        self.assertEqual(work.report_row("t.product")["outcome"], "reproduced")

    def test_a_value_the_compiler_does_not_reproduce_gives_exit_one(self):
        data = fixture()
        data["manifests"]["alpha"]["rows"][0].update(value=6.000001, parity_relative_error=1.6666666666e-07)
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 1, out + error)
        item = work.report_row("t.product")
        self.assertEqual((item["outcome"], item["value"], item["reproduces"]), ("mismatch", 6.0, False))
        self.assertNotIn("t.product", work.read("predictions.json"))
        code, out, error = work.run("--tolerance", "1e-6", "--parity-tolerance", "1e-9")
        self.assertEqual(code, 0, out + error)

    def test_source_and_scope_problems_fail_the_row_not_the_run(self):
        data = fixture()
        data["sources"]["beta"]["roots.n"] = "ε↑(a+b) ≅ ε↑c\n"
        data["manifests"]["alpha"]["rows"][0]["steps"][0]["scope"] = 9
        data["manifests"]["alpha"]["rows"][1]["steps"][1]["bindings"]["q"] = bind("2", "row-parameter")
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 1, out + error)
        self.assertIn("Bend rejected roots.n", work.report_row("t.branch")["error"])
        self.assertIn("there is no scope 9", work.report_row("t.product")["error"])
        self.assertIn("not in this scope: q", work.report_row("t.root")["error"])
        self.assertEqual(work.read("predictions.json"), {"t.input": work.data["prior"]["t.input"]})

    def test_a_row_that_breaks_the_contract_is_withheld_and_the_rest_still_run(self):
        data = fixture()
        data["manifests"]["alpha"]["rows"][0]["steps"][0]["bindings"]["a"]["value"] = "1+1"
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 1, out + error)
        self.assertEqual(work.report_row("t.product")["outcome"], "invalid")
        self.assertEqual(work.report_row("t.root")["outcome"], "reproduced")
        self.assertEqual(set(work.read("predictions.json")), {"t.root", "t.branch", "t.input"})

    def test_undetermined_helpers_are_reported_and_refused_when_strict(self):
        data = fixture()
        data["sources"]["alpha"]["arith.n"] = ARITHMETIC + "\nε↑a ε↑b ≅ ε↑c\nε↑x ≅ ε↑y\n"
        product = data["manifests"]["alpha"]["rows"][0]
        product["steps"][0]["scope"] = 4
        product.update(value=5.0, prior_value=5.0)
        data["prior"]["t.product"]["value"] = 5.0
        work = Workspace(self, data)
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        step = work.report_row("t.product")["steps"][0]
        self.assertEqual((step["backend_status"], step["value"]), ("underdetermined", 5.0))
        self.assertTrue(any("undetermined" in note for note in step["notes"]), step)
        code, out, error = work.run("--strict-status")
        self.assertEqual(code, 1, out + error)
        self.assertIn("the backend reports underdetermined", work.report_row("t.product")["error"])

    def test_a_step_over_its_time_limit_fails_its_row_and_leaves_the_backend_usable(self):
        work = Workspace(self)
        code, out, error = work.run("--timeout", "0.0001")
        self.assertEqual(code, 1, out + error)
        self.assertIn("the backend did not finish within 0.0001 s", work.report_row("t.product")["error"])
        self.assertEqual(work.read("predictions.json"), {"t.input": work.data["prior"]["t.input"]})
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)

    def test_the_compiler_alone_decides_what_the_source_says(self):
        from inventions.n.canonical import compiler
        doubled = {"version": 1, "scopes": [{"statements": [
            {"line": 1, "lhs": [{"base": "ε", "direction": 1, "amount": "a"}, {"base": "ε", "direction": 1, "amount": "b"}],
             "rhs": [{"base": "ε", "direction": 1, "amount": "c"}]}]}]}
        data = fixture()
        data["manifests"]["alpha"]["rows"] = data["manifests"]["alpha"]["rows"][:1]
        data["manifests"]["alpha"]["rows"][0].update(value=5.0, prior_value=5.0)
        data["prior"]["t.product"]["value"] = 5.0
        work = Workspace(self, data)
        with patch.object(compiler, "compile_file", return_value=doubled) as compiled:
            code, out, error = work.run("--domain", "alpha")
        self.assertEqual(code, 0, out + error)
        self.assertEqual(compiled.call_count, 1)
        self.assertEqual(Path(compiled.call_args.args[0]), work.root / "alpha" / "arith.n")
        self.assertEqual(work.read("predictions.json")["t.product"]["value"], 5.0)

    def test_nothing_outside_the_output_directory_is_written(self):
        work = Workspace(self)
        before = files(work.base)
        guarded = [ROOT / "experiments/physics" / "ToE" / "inventions/n" / "predictions.json", ROOT / "experiments/physics" / "scorer" / "scoring.py",
                   ROOT / "inventions/checker/benchmarks" / "observations.py", *sorted((ROOT / "inventions/checker/benchmarks").glob("*.json")),
                   *sorted((ROOT / "experiments/physics" / "scorer" / "catalogue").glob("*.json"))]
        kept = [hashlib.sha256(path.read_bytes()).hexdigest() for path in guarded]
        code, out, error = work.run()
        self.assertEqual(code, 0, out + error)
        after = files(work.base)
        self.assertEqual({name for name in after if name not in before},
                         {"out/predictions.json", "out/report.json", "out/coverage.json"})
        self.assertEqual({name: after[name] for name in before}, before)
        self.assertEqual(kept, [hashlib.sha256(path.read_bytes()).hexdigest() for path in guarded])

    def test_the_command_leaves_no_bytecode_in_the_repository(self):
        # Any bytecode this process caches lands under the prefix, at the mirrored source path.
        work = Workspace(self)
        cache = work.base / "bytecode"
        environment = {key: value for key, value in os.environ.items() if key != "PYTHONDONTWRITEBYTECODE"}
        completed = subprocess.run(
            [sys.executable, "-X", f"pycache_prefix={cache}", str(ROOT / "experiments/physics" / "canonical" / "run.py"),
             "--root", str(work.root), "--catalogue", str(work.base / "catalogue"),
             "--prior", str(work.base / "prior.json"), "--output", str(work.output)],
            capture_output=True, text=True, encoding="utf-8", env=environment, check=False)
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        self.assertIn("every expressed row reproduces", completed.stdout)
        self.assertTrue(list(cache.rglob("*.pyc")), "the interpreter was expected to cache its own library here")
        mirrored = cache.joinpath(*ROOT.parts[1:])
        self.assertEqual([str(path) for path in mirrored.rglob("*.pyc")], [])
        self.assertEqual(sorted(path.name for path in work.output.iterdir()),
                         ["coverage.json", "predictions.json", "report.json"])

    def test_missing_tools_are_setup_errors_and_write_nothing(self):
        work = Workspace(self)
        code, out, error = work.run("--bend", "/nonexistent/bend")
        self.assertEqual(code, 2)
        self.assertIn("Bend", error)
        with patch.dict(sys.modules, {"sympy": None}):
            code, out, error = work.run()
        self.assertEqual(code, 2)
        self.assertIn("SymPy", error)
        self.assertFalse(work.output.exists())


if __name__ == "__main__":
    unittest.main()
