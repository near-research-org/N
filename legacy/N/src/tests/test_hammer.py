"""`n hammer`: the TPTP adapter, the build transform, the portfolio helpers, and (with N_LEAN)
proofs found by Lean's automation and by E through Lean-auto, re-checked by a fresh Lean."""
import copy
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest
from typer.testing import CliRunner

from n import hammer, lean
from n.cli import app
from n.jsonio import write

from conftest import lean_executable

ADAPTER = hammer.TOOLS / "tptp_adapter.py"
QUERY = """thf(sortdecl_0, type, s_a0: $tType).
thf(typedecl_t_a0, type, t_a0: (s_a0 > $o)).
thf(fact0, axiom, (! [X0 : s_a0] : (((=>) @ (t_a0 @ X0)) @ (t_a1 @ X0)))).
thf(fact1, axiom, (t_a0 @ t_a2)).
thf(fact2, axiom, ((~) @ (t_a1 @ t_a2))).
thf(fact3, axiom, (t_a0 @ t_a3)).
"""
E_OUTPUT = """
# Proof found!
# SZS status Unsatisfiable
# SZS output start CNFRefutation
thf(fact2, axiom, ~((t_a1 @ t_a2)), file('<stdin>', fact2)).
thf(fact0, axiom, ![X1:s_a0]:(((t_a0 @ X1)=>(t_a1 @ X1))), file('<stdin>', fact0)).
thf(fact1, axiom, (t_a0 @ t_a2), file('<stdin>', fact1)).
thf(c_0_9, plain, ($false), inference(cn,[status(thm)],[c_0_8]), ['proof']).
# SZS output end CNFRefutation
"""
VAMPIRE_OUTPUT = """% Refutation found. Thanks to Tanya!
% SZS status Unsatisfiable for
thf(f1,axiom,(
  ! [X0 : s_a0] : ((t_a0 @ X0) => (t_a1 @ X0))),
  file('<stdin>','fact0')).
thf(f2,axiom,(
  (t_a0 @ t_a2)),
  file('<stdin>','fact1')).
thf(f3,axiom,(
  (~ (t_a1 @ t_a2))),
  file('<stdin>','fact2')).
"""


def fake_prover(tmp_path: Path, output: str) -> Path:
    script = tmp_path / "prover"
    script.write_text(f"#!{sys.executable}\nimport sys\nsys.stdin.read()\nprint({output!r})\n")
    script.chmod(0o755)
    return script


@pytest.mark.parametrize("kind,output,marker", [("e", E_OUTPUT, "% Proof found!"),
                                                 ("vampire", VAMPIRE_OUTPUT, "% Refutation found. Thanks to Tanya!")])
def test_adapter_prints_the_used_facts_in_lean_auto_syntax(tmp_path, kind, output, marker):
    log = tmp_path / "calls.jsonl"
    result = subprocess.run([sys.executable, str(ADAPTER), kind, str(fake_prover(tmp_path, output)), "--cpu-limit=5"],
                            input=QUERY, capture_output=True, text=True, env={**os.environ, "N1_HAMMER_LOG": str(log)})
    assert result.returncode == 0, result.stderr
    lines = result.stdout.splitlines()
    assert lines[:2] == ["% SZS status Unsatisfiable", marker]
    assert lines[2:] == [line for line in QUERY.splitlines() if line.startswith(("thf(fact0", "thf(fact1", "thf(fact2"))]
    [call] = [json.loads(line) for line in log.read_text().splitlines()]
    assert call["used"] == ["fact0", "fact1", "fact2"] and call["facts"] == 4


def test_adapter_reports_no_proof_without_a_refutation(tmp_path):
    prover = fake_prover(tmp_path, "% SZS status GaveUp")
    result = subprocess.run([sys.executable, str(ADAPTER), "vampire", str(prover), "--time_limit", "1"],
                            input=QUERY, capture_output=True, text=True)
    assert result.stdout.splitlines() == ["% SZS status GaveUp"]


def test_solver_evidence_distinguishes_unsat_and_reconstruction_from_fallback():
    calls = [{"prover": "e", "status": "Unsatisfiable", "facts": 5, "used": ["fact1", "fact2", "fact4"]}]
    assert hammer.solver_evidence("Native prover found proof", calls) == [{
        "solver": "eprover-ho", "status": "unsat", "supplied_facts": 5, "selected_facts": 3,
        "selected_ids": [1, 2, 4], "proof_rebuilt_by": "Duper"}]
    assert hammer.solver_evidence("Native prover found proof", [{**calls[0], "status": "GaveUp"}]) == []
    assert hammer.solver_evidence("", calls)[0]["proof_rebuilt_by"] is None
    trace = "commands |valid_fact_0| |valid_fact_1| |valid_fact_2|\n" \
            "z3 says Unsat, unsat core:\n(|valid_fact_0| |valid_fact_2|)\nNative prover found proof"
    assert hammer.solver_evidence(trace, [])[0] == {
        "solver": "z3", "status": "unsat", "supplied_facts": 3, "selected_facts": 2,
        "selected_ids": [0, 2], "proof_rebuilt_by": "Duper"}
    assert hammer.solver_evidence(trace.replace("(|valid_fact_0| |valid_fact_2|)", "(|valid_fact_9|)"), []) == []
    assert hammer.solver_evidence("Native prover found proof", []) == []


@pytest.mark.parametrize("patched", [False, True])
def test_safe_z3_candidate_requires_the_core_overlay_and_never_trusts_solver(monkeypatch, patched):
    monkeypatch.setattr(hammer, "built", lambda *args: {"smt_core_premise_selection": patched})
    monkeypatch.setattr(hammer, "native_build", lambda *args: None)
    monkeypatch.setattr(hammer, "solver_paths", lambda: {"z3": "/solver/bin/z3", "cvc5": "/solver/bin/cvc5"})
    monkeypatch.setenv("PATH", "/other-z3:/solver/bin:/usr/bin")
    candidates = {item["name"]: item for item in hammer.candidates(None, trusted=True)}
    assert ("auto+z3" in candidates) is patched
    assert candidates['auto+z3 (trusted)']["kernel_checked"] is False
    assert 'auto.smt.trust true' in candidates['auto+z3 (trusted)']["tactic"]
    if patched:
        tactic = candidates["auto+z3"]["tactic"]
        assert "auto.smt.trust false" in tactic and "auto.native true" in tactic
        assert "auto.tptp false" in tactic and "trace.auto.smt.result true" in tactic
        assert candidates["auto+z3"]["solver"] == "z3"
        assert os.environ["PATH"].split(os.pathsep)[0] == "/solver/bin"


@pytest.mark.parametrize("mismatch", [None, "pending", "record", "compiler", "libraries", "version"])
def test_native_availability_requires_a_verified_build_and_exact_selected_environment(monkeypatch, tmp_path, mismatch):
    record = {"lean": str(tmp_path / "lean"), "LEAN_PATH": str(tmp_path / "lib"),
              "leanhammer": {"result_path": str(tmp_path / "result.json")}}
    path = tmp_path / "environment.json"
    write(path, record)
    result = {"environment": str(path), "lean_version": "test"}
    monkeypatch.setattr(hammer, "_leanhammer_helper", lambda: SimpleNamespace(
        verified_build=lambda destination: None if mismatch == "pending" else result))
    env = lean.Environment(record["lean"], "test", str(tmp_path), record["LEAN_PATH"], copy.deepcopy(record), "test")
    if mismatch == "record":
        env.record["extra"] = True
    elif mismatch == "compiler":
        env = hammer.dataclasses.replace(env, lean=str(tmp_path / "other"))
    elif mismatch == "libraries":
        env = hammer.dataclasses.replace(env, lean_path="other")
    elif mismatch == "version":
        env = hammer.dataclasses.replace(env, version="other")
    assert hammer.native_build(env) == (result if mismatch is None else None)


@pytest.mark.parametrize("verified", [False, True])
def test_native_candidates_are_gated_and_keep_the_cvc5_route_isolated(monkeypatch, verified):
    monkeypatch.setattr(hammer, "native_build", lambda *args: {"base_hammer": {}} if verified else None)
    monkeypatch.setattr(hammer, "built", lambda *args: None)
    monkeypatch.setattr(hammer, "solver_paths", lambda: {})
    candidates = {item["name"]: item for item in hammer.candidates(None)}
    assert ("leanhammer" in candidates) is verified
    assert ("leanhammer+cvc5" in candidates) is verified
    if verified:
        full = candidates["leanhammer"]
        assert "hammer {parallelism := false}" in full["tactic"]
        assert "disable" not in full["tactic"] and "Premises := 0" not in full["tactic"]
        assert full.get("empty_suggestions") is not True
        full_source = hammer._candidate_source("module\npublic theorem t : True := by sorry\n", ("Hammer",))
        assert full_source.startswith("module\nmeta import Hammer\nset_library_suggestions open Lean.LibrarySuggestions in ")
        assert "sineQuaNonSelector.intersperse currentFile" in full_source
        assert "LibrarySuggestions.empty" not in full_source
        assert full["backend_warnings"]
        candidate = candidates["leanhammer+cvc5"]
        assert candidate["imports"] == ["Hammer"] and candidate["solver"] == "cvc5"
        for option in ("disableAesop", "disableDuper", "disableGrind"):
            assert f"{option} := true" in candidate["tactic"]
        assert candidate["empty_suggestions"] is True
        source = hammer._candidate_source("module\npublic theorem t : True := by sorry\n", ("Hammer",),
                                          empty_suggestions=candidate["empty_suggestions"])
        assert source.startswith("module\nmeta import Hammer\nset_library_suggestions Lean.LibrarySuggestions.empty\n")
        assert source.count("\n") == 4


def test_native_route_evidence_is_separate_from_tptp_and_z3():
    evidence = hammer.solver_evidence("[smt] unsat core: [h]\n[hammer.profiling] Total hammer runtime: 1ms", [])
    assert hammer._route_observed({"solver": "cvc5", "reconstructor": "lean-smt"}, evidence)
    assert hammer._route_observed({"solver": "LeanHammer", "reconstructor": "LeanHammer"}, evidence)
    assert not hammer._route_observed({"solver": "z3"}, evidence)


def test_full_hammer_uses_the_available_zipperposition_and_reports_no_missing_backend(monkeypatch):
    monkeypatch.setattr(hammer, "native_build", lambda *args: {"base_hammer": {}})
    monkeypatch.setattr(hammer, "solver_paths", lambda: {"zipperposition": "/pinned/zipperposition"})
    [candidate] = hammer.candidates(None, only=["leanhammer"])
    assert not candidate["backend_warnings"]
    assert "auto.tptp.zipperposition.useDefault false" in candidate["tactic"]
    assert 'auto.tptp.zipperposition.customPath "/pinned/zipperposition"' in candidate["tactic"]


@pytest.mark.parametrize("exit_code,verified", [(0, True), (0, False), (1, True)])
def test_native_build_cli_requires_success_and_a_current_verified_result(monkeypatch, tmp_path, exit_code, verified):
    commands = []
    fetched = []
    monkeypatch.setenv("N1_CLOUD_BUILD", "1")
    monkeypatch.setattr(hammer, "fetch", lambda names, **kwargs: fetched.extend(names))
    monkeypatch.setattr(hammer.subprocess, "run", lambda command, **kwargs:
                        commands.append(command) or SimpleNamespace(returncode=exit_code))
    record = {"environment": "environment.json", "package": "package", "receipt_sha256": "a" * 64}
    monkeypatch.setattr(hammer, "_leanhammer_helper", lambda: SimpleNamespace(
        verified_build=lambda destination: record if verified else None))
    result = CliRunner().invoke(app, ["hammer", "build-leanhammer", "-e", "source.json",
                                     "--destination", str(tmp_path / "new")])
    assert (result.exit_code == 0) is (exit_code == 0 and verified)
    assert commands[0][2:] == ["--environment", "source.json", "--destination", str(tmp_path / "new"),
                               "--memory-mb", "8192", "--jobs", "2"]
    assert fetched == ["zipperposition"]
    if result.exit_code == 0:
        assert json.loads(result.stdout)["provers"] == ["leanhammer", "leanhammer+cvc5"]


def test_native_build_does_not_fetch_heavy_dependencies_off_worker(monkeypatch, tmp_path):
    monkeypatch.delenv("N1_CLOUD_BUILD", raising=False)
    monkeypatch.setattr(hammer, "fetch", lambda *args, **kwargs: pytest.fail("must not fetch off worker"))
    result = CliRunner().invoke(app, ["hammer", "build-leanhammer", "-e", "source.json",
                                     "--destination", str(tmp_path / "new")])
    assert result.exit_code != 0 and "AWS worker" in result.stderr


def test_fetch_enables_required_nix_features_for_its_own_process(monkeypatch, tmp_path):
    monkeypatch.setattr(hammer, "HAMMER", tmp_path / "hammer")
    monkeypatch.setattr(hammer.shutil, "which", lambda executable: "/nix/bin/nix")
    monkeypatch.setattr(hammer, "nixpkgs", lambda: {"rev": "a" * 40, "flake": "github:test/pinned"})
    monkeypatch.setattr(hammer, "_version", lambda *args: "Z3 test")
    output = tmp_path / "output"
    (output / "bin").mkdir(parents=True)
    (output / "bin" / "z3").write_text("mock solver")
    calls = []

    def run(command, **kwargs):
        calls.append(command)
        text = str(output) if "build" in command else f"1\t{output}\n"
        return subprocess.CompletedProcess(command, 0, text, "")

    monkeypatch.setattr(hammer, "_run", run)
    assert hammer.fetch(["z3"])["solvers"]["z3"]["binary"] == str(output / "bin" / "z3")
    assert calls[0][:4] == ["/nix/bin/nix", "--extra-experimental-features", "nix-command flakes", "build"]


def test_meta_import_twins_only_in_module_headers():
    module = "/- Copyright\nimport Fake -/\nmodule\n\npublic import A\nimport B C\npublic meta import D\nimport all E\n" \
             "\npublic section\nimport F\n"
    assert hammer._meta_imports(module).split("\n")[4:10] == [
        "public import A", "public meta import A", "import B C", "meta import B C", "public meta import D",
        "import all E"]
    assert "meta import F" not in hammer._meta_imports(module)
    plain = "import A\ntheorem t : True := trivial\n"
    assert hammer._meta_imports(plain) == plain


def test_smt_overlay_uses_the_core_before_duper_and_leaves_trusted_route_explicit():
    upstream = "module\npublic import Lean\n" + hammer.SMT_CORE_ORIGINAL + "\nrest of source\n"
    staged = hammer._smt_core_source(upstream)
    assert upstream.endswith(hammer.SMT_CORE_ORIGINAL + "\nrest of source\n")
    assert staged == upstream.replace(hammer.SMT_CORE_ORIGINAL, hammer.SMT_CORE_REPLACEMENT)
    assert "let (proof, unsatCore) ← querySMT" in staged
    assert staged.index("exportFacts := unsatCore") < staged.index("-- **Native Prover**")
    assert "trust true" not in staged and "autoSMTSorry" not in staged


@pytest.mark.parametrize("source", ["unexpected source", hammer.SMT_CORE_ORIGINAL * 2,
                                    hammer.SMT_CORE_REPLACEMENT])
def test_smt_overlay_rejects_missing_duplicate_or_already_modified_caller(source):
    with pytest.raises(ValueError, match="does not match"):
        hammer._smt_core_source(source)


@pytest.mark.parametrize("status", [" M Auto/Tactic.lean\n", "?? Auto/Extra.lean\n"])
def test_hammer_build_refuses_dirty_pinned_sources_before_compiling(monkeypatch, tmp_path, status):
    monkeypatch.setattr(hammer, "HAMMER", tmp_path)
    (tmp_path / "src" / "auto").mkdir(parents=True)

    def run(command, **kwargs):
        output = hammer.SOURCES["auto"]["commit"] if "rev-parse" in command else status
        return subprocess.CompletedProcess(command, 0, output, "")

    monkeypatch.setattr(hammer, "_run", run)
    monkeypatch.setattr(hammer.subprocess, "Popen", lambda *args, **kwargs: pytest.fail("must not compile dirty sources"))
    with pytest.raises(ValueError, match="local changes"):
        hammer.build(None)


@pytest.fixture
def hammer_build_cache(monkeypatch, tmp_path):
    monkeypatch.setattr(hammer, "HAMMER", tmp_path)
    lib = tmp_path / "lib"
    lib.mkdir()
    for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
        (lib / ("N1Hammer" + suffix)).write_text(suffix)
    record = {"format": "n1.hammer-build.v2", "complete": True, "modules": 1,
              "build_spec_sha256": hammer._build_spec(),
              "build_inputs": {"environment_sha256": "a" * 64, "imports": {}},
              "tool_sha256": hammer.file_digest(hammer.TOOLS / "N1Hammer.lean"),
              "module_artifacts": {"N1Hammer": hammer._module_artifacts(lib, "N1Hammer")}}
    write(tmp_path / "build.json", record)
    return tmp_path, record


def test_hammer_build_cache_requires_the_exact_compiled_module_inventory(hammer_build_cache):
    _, record = hammer_build_cache
    assert hammer.built() == record


@pytest.mark.parametrize("mutation", ["change", "remove", "unrecord", "extra", "legacy"])
def test_hammer_build_cache_rejects_unbound_sidecars(hammer_build_cache, mutation):
    directory, record = hammer_build_cache
    sidecar = directory / "lib" / "N1Hammer.ir"
    if mutation == "change":
        sidecar.write_bytes(b"changed")
    elif mutation == "remove":
        sidecar.unlink()
    elif mutation == "unrecord":
        del record["module_artifacts"]["N1Hammer"]["N1Hammer.ir"]
        write(directory / "build.json", record)
    elif mutation == "extra":
        (directory / "lib" / "N1Hammer.so").write_bytes(b"unexpected native code")
    else:
        record["format"] = "n1.hammer-build.v1"
        write(directory / "build.json", record)
    assert hammer.built() is None


@pytest.mark.parametrize("mutation", ["spec", "environment", "dependency"])
def test_hammer_build_cache_binds_source_spec_environment_and_external_dependencies(hammer_build_cache, mutation):
    directory, record = hammer_build_cache
    env = lean.Environment("unused", "test", "unused", "", {}, "test")
    record["lean_version"] = env.version
    record["build_inputs"]["environment_sha256"] = hammer.digest(env.describe())
    dependency = directory / "external"
    dependency.mkdir()
    (dependency / "Dependency.olean").write_bytes(b"dependency")
    record["build_inputs"]["imports"] = {"Dependency": {
        "root": str(dependency), "artifacts": hammer._module_artifacts(dependency, "Dependency")}}
    write(directory / "build.json", record)
    assert hammer.built(env) == record
    if mutation == "spec":
        record["build_spec_sha256"] = "0" * 64
        write(directory / "build.json", record)
    elif mutation == "environment":
        env = lean.Environment("other lean", "test", "unused", "", {}, "test")
    else:
        (dependency / "Dependency.olean").write_bytes(b"changed dependency")
    assert hammer.built(env) is None


def test_portfolio_helpers():
    text = "import Mathlib\nimport Aesop\n\n-- comment\ntheorem t : True := by\n  sorry\n"
    assert hammer._with_import(text).split("\n")[:3] == ["import Mathlib", "import Aesop", "import N1Hammer"]
    assert hammer._with_import("theorem t : True := trivial").split("\n")[0] == "import N1Hammer"
    assert hammer._replacement("simp", "tactic") == "focus (simp; done)"
    assert hammer._replacement("simp", "term") == "(by simp)"
    symbols = [{"name": "A", "kind": 3, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 5}},
                "children": [{"name": "t", "kind": 6, "range": {"start": {"line": 1, "character": 0},
                                                              "end": {"line": 3, "character": 9}}}]},
               {"name": "example", "kind": 6, "range": {"start": {"line": 10, "character": 0},
                                                        "end": {"line": 11, "character": 9}}}]
    assert hammer._declaration(symbols, {"line": 2, "character": 2}) == "A.t"
    assert hammer._declaration(symbols, {"line": 11, "character": 2}) is None
    source, line, column = hammer.goal_source("(p : Prop) (hp : p) : p", ["Init"], [])
    assert source.split("\n")[line - 1][column:column + 5] == "sorry"
    assert "theorem n1_goal (p : Prop) (hp : p) : p := by" in source
    module = "/- outer /- nested -/ license -/\nmodule\nprelude\nimport Init\ntheorem t : True := by trivial\n"
    assert hammer._with_import(module, "KernelArchive").splitlines()[1:5] == [
        "module", "prelude", "import Init", "import KernelArchive"]
    trailing_comment = "import Init /-\ncomment\n-/\ntheorem t : True := by trivial"
    assert hammer._with_import(trailing_comment, "KernelArchive").startswith(
        "import Init\nimport KernelArchive /-\ncomment\n-/")
    assert hammer._axiom_source("module\npublic theorem t : True := by trivial", "t").startswith(
        "module\nmeta import KernelArchive\npublic theorem t")
    assert hammer._axiom_source("theorem t : True := by trivial", "t").startswith(
        "import KernelArchive\ntheorem t")


def lean_result(*axiom_messages, closure_axioms=(), **overrides):
    closure = hammer.AXIOM_MARKER + json.dumps({"declaration": "t", "complete": True,
                                               "axioms": list(closure_axioms)})
    return {"exit_code": 0, "killed": None, "elapsed_seconds": 0.1, "stderr": "", "other_output": "",
            "messages": [{"severity": "information", "data": message} for message in [*axiom_messages, closure]],
            **overrides}


def verify_result(monkeypatch, result, declaration="t", baseline_errors=0):
    monkeypatch.setattr(hammer.goals, "run_lean_source", lambda *args, **kwargs: result)
    monkeypatch.setattr(hammer.lean, "ensure_adapter", lambda *args, **kwargs: SimpleNamespace(lib=Path("/adapter")))
    env = lean.Environment("unused", "unused", "unused", "", {}, "test")
    return hammer.verify(env, "theorem t : True := by trivial", declaration, 1, 25, 35, baseline_errors)


def test_fresh_check_isolates_solver_logs_from_other_processes(monkeypatch, tmp_path):
    shared = tmp_path / "shared.jsonl"
    shared.write_text(json.dumps({"time": 9999999999, "prover": "vampire", "status": "Unsatisfiable",
                                  "facts": 5, "used": ["fact0"]}) + "\n")
    monkeypatch.setattr(hammer, "CALLS", shared)
    monkeypatch.setattr(hammer.lean, "ensure_adapter", lambda *args, **kwargs: SimpleNamespace(lib=Path("/adapter")))
    logs = []

    def run(*args, process_env, **kwargs):
        log = Path(process_env["N1_HAMMER_LOG"])
        logs.append(log)
        log.write_text(json.dumps({"time": 1, "prover": "e", "status": "Unsatisfiable",
                                   "facts": 5, "used": ["fact1", "fact2"]}) + "\n")
        return lean_result("'t' does not depend on any axioms", "Native prover found proof")

    monkeypatch.setattr(hammer.goals, "run_lean_source", run)
    env = lean.Environment("unused", "unused", "unused", "", {}, "test")
    report = hammer.verify(env, "theorem t : True := by trivial", "t", 1, 25, 35, 0)
    assert report["accepted"] and report["solver_evidence_scope"] == "source_process"
    assert [row["solver"] for row in report["solver_evidence"]] == ["eprover-ho"]
    assert not logs[0].exists() and shared.is_file()


@pytest.mark.parametrize("exit_code", [1, 2, -9, None, False])
def test_fresh_check_rejects_abnormal_exit_even_with_an_axiom_report(monkeypatch, exit_code):
    result = verify_result(monkeypatch, lean_result("'t' does not depend on any axioms", exit_code=exit_code))
    assert not result["accepted"]
    assert result["failures"]


@pytest.mark.parametrize("messages", [(), ("'other' does not depend on any axioms",),
                                      ("'t' depends on axioms: [propext",),
                                      ("'t' does not depend on any axioms extra",),
                                      ("'t' does not depend on any axioms", "'t' depends on axioms: [sorryAx]")])
def test_fresh_check_requires_one_complete_axiom_report(monkeypatch, messages):
    result = verify_result(monkeypatch, lean_result(*messages))
    assert not result["accepted"] and result["lean_precomputed_axioms"] is None


@pytest.mark.parametrize("overrides", [
    {"killed": "time limit"}, {"stderr": "fatal runtime error"}, {"other_output": "unparsed failure"},
    {"messages": None}, {"messages": [{"severity": "information", "data": None}]},
    {"messages": [{"severity": [], "data": "bad severity"}]},
    {"messages": [{"severity": "error", "data": "bad position", "pos": "bad"}]},
])
def test_fresh_check_rejects_incomplete_or_unparsed_reports(monkeypatch, overrides):
    result = verify_result(monkeypatch, lean_result("'t' does not depend on any axioms", **overrides))
    assert not result["accepted"]


def test_fresh_check_rejects_errors_elsewhere_despite_baseline(monkeypatch):
    report = lean_result("'t' does not depend on any axioms")
    # Missing diagnostic positions must not turn a failure into an exception or an acceptance.
    report["messages"].append({"severity": "error", "data": "unrelated declaration failed"})
    result = verify_result(monkeypatch, report, baseline_errors=1)
    assert not result["accepted"] and result["errors"] == 1


@pytest.mark.parametrize("message,axioms", [
    ("'t' does not depend on any axioms", []),
    ("'t' depends on axioms: [propext, Classical.choice, Quot.sound]", sorted(hammer.STANDARD_AXIOMS)),
])
def test_fresh_check_accepts_clean_zero_exit_and_records_axiom_scope(monkeypatch, message, axioms):
    result = verify_result(monkeypatch, lean_result(message, closure_axioms=axioms))
    assert result["accepted"] and not result["failures"]
    assert sorted(result["axioms"]) == axioms
    assert result["axiom_scope"] == "uncached_declaration_closure"


@pytest.mark.parametrize("axiom", ["unexplained", "autoSMTSorry", "autoTPTPSorry", "sorryAx",
                                    "Lean.trustCompiler", "User._native.bv_decide.ax_1"])
def test_fresh_check_rejects_every_nonstandard_axiom_including_uncached_dependencies(monkeypatch, axiom):
    # The cached view may hide a dependency; only the uncached report decides the policy.
    result = verify_result(monkeypatch, lean_result("'t' does not depend on any axioms", closure_axioms=[axiom]))
    assert result["elaborated"] and not result["accepted"]
    assert result["axioms"] == [axiom]


@pytest.mark.parametrize("closure", [None, {}, {"declaration": "t", "axioms": []},
                                     {"declaration": "other", "complete": True, "axioms": []},
                                     {"declaration": "t", "complete": True, "axioms": None},
                                     {"declaration": "t", "complete": True, "axioms": ["propext", "propext"]}])
def test_fresh_check_requires_complete_unique_uncached_report(monkeypatch, closure):
    report = lean_result("'t' does not depend on any axioms")
    report["messages"][-1]["data"] = hammer.AXIOM_MARKER + json.dumps(closure)
    result = verify_result(monkeypatch, report)
    assert not result["accepted"] and not result["closure_complete"]


def test_fresh_check_rejects_duplicate_uncached_report_and_missing_process_fields(monkeypatch):
    report = lean_result("'t' does not depend on any axioms")
    report["messages"].append(report["messages"][-1])
    assert not verify_result(monkeypatch, report)["accepted"]
    report = lean_result("'t' does not depend on any axioms")
    del report["exit_code"]
    assert not verify_result(monkeypatch, report)["accepted"]


def test_fresh_check_rejects_a_cached_axiom_absent_from_closure(monkeypatch):
    result = verify_result(monkeypatch, lean_result("'t' depends on axioms: [propext]"))
    assert not result["accepted"] and not result["elaborated"]


def fake_portfolio(monkeypatch, checks, *, stop_after=None, solver=None, single_goal_source=False,
                   custom_candidates=None, opened=None):
    class Server:
        def __init__(self, *args, **kwargs): pass
        def __enter__(self): return self
        def __exit__(self, *args): pass
        def open(self, path, text):
            if opened is not None:
                opened.append(text)
            return "file:///test.lean"
        def change(self, *args): pass
        def wait(self, *args, **kwargs): return []
        def symbols(self, *args):
            return [{"name": "t", "kind": 6, "range": {"start": {"line": 0, "character": 0},
                                                           "end": {"line": 2, "character": 0}}}]

    pending = iter(checks)
    monkeypatch.setattr(hammer.goals, "LeanServer", Server)
    monkeypatch.setattr(hammer.goals, "goals_at", lambda *args: {"mode": "tactic"})
    monkeypatch.setattr(hammer, "calls_since", lambda *args: [])
    monkeypatch.setattr(hammer, "verify", lambda *args, **kwargs: next(pending))
    env = lean.Environment("unused", "unused", "unused", "", {}, "test")
    candidates = [{"name": f"candidate{i}", "tactic": "trivial", "needs_n1hammer": False, "kernel_checked": True,
                   **({"solver": solver, "prover": "solver via Duper"} if solver else {})}
                  for i in range(len(checks))]
    return hammer.run_portfolio(Path("/test.lean"), "theorem t : True := by\n  sorry\n", env, 2, 2,
                                tactics=custom_candidates or candidates, stop_after=stop_after,
                                single_goal_source=single_goal_source)


def test_full_and_isolated_hammer_candidates_get_separate_source_phases(monkeypatch):
    candidate = {"name": "full", "tactic": "trivial", "needs_n1hammer": False,
                 "kernel_checked": True, "imports": ["Hammer"]}
    candidates = [candidate, {**candidate, "name": "isolated", "empty_suggestions": True}]
    opened = []
    report = fake_portfolio(monkeypatch, [{"accepted": True, "elaborated": True,
                                           "closure_complete": True, "axioms": []}] * 2,
                            custom_candidates=candidates, opened=opened)
    assert len(report["proved"]) == 2 and len(opened) == 2
    assert "sineQuaNonSelector.intersperse currentFile" in opened[0]
    assert "LibrarySuggestions.empty" not in opened[0]
    assert "set_library_suggestions Lean.LibrarySuggestions.empty" in opened[1]


@pytest.mark.parametrize("single,accepted,assisted", [(False, True, None), (True, False, False), (True, True, True)])
def test_solver_observations_only_credit_an_accepted_single_goal(monkeypatch, single, accepted, assisted):
    report = fake_portfolio(monkeypatch, [{
        "accepted": accepted, "elaborated": accepted, "closure_complete": True, "axioms": [],
        "solver_evidence": [{"solver": "z3", "proof_rebuilt_by": "Duper"}],
    }], solver="z3", single_goal_source=single)
    [attempt] = report["attempts"]
    assert attempt["solver_assisted"] is assisted
    if not single:
        assert "cannot be attributed" in attempt["proof_route"]
    elif not accepted:
        assert attempt["proof_route"] == "proof was not accepted"


def test_stop_after_counts_only_freshly_verified_proofs(monkeypatch):
    report = fake_portfolio(monkeypatch, [
        {"accepted": False, "elaborated": False, "closure_complete": False, "axioms": None},
        {"accepted": True, "elaborated": True, "closure_complete": True, "axioms": []},
    ], stop_after=1)
    assert [a["status"] for a in report["attempts"]] == ["rejected on re-check", "proved"]
    assert len(report["proved"]) == 1 and report["proved"][0]["kernel_checked"]


@pytest.mark.parametrize("axioms", [["unknownAxiom"], ["autoSMTSorry"], ["Goal._native.ax"]])
def test_trusted_results_remain_visible_without_a_proof_verdict(monkeypatch, axioms):
    report = fake_portfolio(monkeypatch, [
        {"accepted": False, "elaborated": True, "closure_complete": True, "axioms": axioms},
    ])
    assert report["proved"] == []
    [attempt] = report["attempts"]
    assert attempt["status"] == "trusted result" and attempt["trusts"] == axioms
    assert attempt["kernel_checked"] is False


def n1_report(**overrides):
    return {"complete": True, "checks": dict.fromkeys(hammer.N1_REQUIRED_CHECKS, True), "failures": [],
            "theorem_axioms_unchanged": True, "verification": lean.VERIFICATION, "axioms": [],
            "n1_goal_axioms": [], "declarations": 1, "kernel_groups_checked": 1,
            "package_sha256": "a" * 64, **overrides}


@pytest.mark.parametrize("overrides", [
    {"complete": False}, {"complete": 1}, {"checks": {}}, {"checks": {"fresh_kernel": True}},
    {"failures": ["missing proof"]}, {"failures": None}, {"theorem_axioms_unchanged": False},
    {"verification": "compiled"}, {"axioms": ["custom"]}, {"n1_goal_axioms": ["custom"]},
    {"n1_goal_axioms": None}, {"n1_goal_axioms": ["propext"], "axioms": []},
    {"declarations": None}, {"kernel_groups_checked": 0}, {"package_sha256": None},
])
def test_optional_n1_replay_policy_rejects_incomplete_reports(overrides):
    assert hammer.n1_failures(n1_report(**overrides))


@pytest.mark.parametrize("axioms", [[], sorted(hammer.STANDARD_AXIOMS)])
def test_optional_n1_replay_policy_accepts_complete_standard_axioms(axioms):
    assert hammer.n1_failures(n1_report(axioms=axioms, n1_goal_axioms=axioms)) == []


@pytest.mark.parametrize("closure,expected", [(n1_report(), 0), (n1_report(complete=False), 1),
                                               (n1_report(n1_goal_axioms=None), 1),
                                               (n1_report(axioms=["custom"]), 1)])
def test_requested_n1_replay_failure_sets_command_exit_code(monkeypatch, closure, expected):
    monkeypatch.setattr(hammer.lean, "resolve_environment", lambda *args: object())
    monkeypatch.setattr(hammer, "candidates", lambda *args, **kwargs: [])
    monkeypatch.setattr(hammer, "run_portfolio", lambda *args, **kwargs: {"attempts": [
        {"status": "proved", "kernel_checked": True, "needs_n1hammer": False,
         "name": "trivial", "replacement": "focus (trivial; done)"}]})
    monkeypatch.setattr(hammer, "n1_replay", lambda *args, **kwargs: copy.deepcopy(closure))
    code, output = cli("hammer", "prove", "True", "--n1")
    assert code == expected, output
    assert json.loads(output)["n1"]["complete"] is (expected == 0)


def test_requested_n1_replay_without_a_proof_fails(monkeypatch):
    monkeypatch.setattr(hammer.lean, "resolve_environment", lambda *args: object())
    monkeypatch.setattr(hammer, "candidates", lambda *args, **kwargs: [])
    monkeypatch.setattr(hammer, "run_portfolio", lambda *args, **kwargs: {"attempts": []})
    code, output = cli("hammer", "prove", "True", "--n1")
    assert code == 1 and json.loads(output)["n1"]["complete"] is False


@pytest.mark.parametrize("theorem_rows", [[], [["other", []]], [["n1_goal", []], ["n1_goal", []]]])
def test_n1_replay_requires_exactly_one_goal_axiom_row(monkeypatch, tmp_path, theorem_rows):
    monkeypatch.setattr(hammer, "HAMMER", tmp_path)
    monkeypatch.setattr(hammer, "_run", lambda *args, **kwargs: subprocess.CompletedProcess([], 0, "", ""))
    monkeypatch.setattr(hammer.lean, "export", lambda *args, **kwargs: None)
    monkeypatch.setattr(hammer.packages, "import_archive", lambda *args, **kwargs:
                        {"counts": {"declarations": 1}, "package_sha256": "a" * 64})

    def checked(package, *args, **kwargs):
        (package / "checks").mkdir(parents=True)
        write(package / "checks" / "replay.json", {"theorem_axioms": theorem_rows})
        return n1_report(declarations=1, kernel_groups_checked=1)

    monkeypatch.setattr(hammer.lean, "check", checked)
    monkeypatch.setattr(hammer.registry, "install", lambda *args, **kwargs: pytest.fail("must not install a failed proof"))
    env = lean.Environment("unused", "unused", "unused", "", {}, "test")
    result = hammer.n1_replay(env, "theorem n1_goal : True := by trivial")
    assert result["complete"] is False and result["n1_goal_axioms"] is None


@pytest.mark.parametrize("admission_fails", [False, True])
def test_n1_replay_retains_checked_package_after_registry_admission(monkeypatch, tmp_path, admission_fails):
    monkeypatch.setattr(hammer, "HAMMER", tmp_path / "hammer")
    monkeypatch.setattr(hammer, "_run", lambda *args, **kwargs: subprocess.CompletedProcess([], 0, "", ""))
    monkeypatch.setattr(hammer.lean, "export", lambda *args, **kwargs: None)
    monkeypatch.setattr(hammer.packages, "import_archive", lambda *args, **kwargs:
                        {"counts": {"declarations": 1}, "package_sha256": "a" * 64})

    def checked(package, *args, **kwargs):
        (package / "checks").mkdir(parents=True)
        write(package / "checks" / "replay.json", {"theorem_axioms": [["n1_goal", []]]})
        return n1_report()

    seen = []

    def install(package, destination):
        assert (package / "checks" / "replay.json").is_file()
        seen.append(package)
        if admission_fails:
            raise lean.LeanError("no trusted local execution record")
        relative = "packages/hammer-goal/" + "a" * 64
        target = destination / relative
        target.mkdir(parents=True)
        (target / "retained-proof").write_text("checked")
        return {"path": relative, "status": "installed"}

    monkeypatch.setattr(hammer.lean, "check", checked)
    monkeypatch.setattr(hammer.registry, "install", install)
    env = lean.Environment("unused", "unused", "unused", "", {}, "test")
    result = hammer.n1_replay(env, "theorem n1_goal : True := by trivial", registry_dir=tmp_path / "registry")
    assert result["complete"] is not admission_fails and result["registered"] is not admission_fails
    assert Path(result["package"]).is_dir()
    if admission_fails:
        assert result["retained"] and result["installation_error"] == "no trusted local execution record"
        assert seen[0].is_dir() and not (tmp_path / "registry").exists()
    else:
        assert (Path(result["package"]) / "retained-proof").is_file()
        assert not seen[0].exists()


LEAN = lean_executable()
needs_lean = pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable")


@pytest.fixture(scope="module")
def environment(tmp_path_factory):
    path = tmp_path_factory.mktemp("environment") / "environment.json"
    write(path, lean.environment_record(LEAN, []))
    return path


def cli(*arguments):
    result = CliRunner().invoke(app, [str(argument) for argument in arguments])
    return result.exit_code, result.stdout


@needs_lean
def test_builtin_portfolio_proves_and_rechecks(environment):
    code, output = cli("hammer", "prove", "(a b : Nat) (h : a ≤ b) : a < b + 1", "-e", environment, "--no-external",
                       "-t", "simp", "-t", "omega", "-t", "exact?", "-t", "linarith", "--memory-mb", 4096, "--threads", 1)
    assert code == 0, output
    report = json.loads(output)
    status = {attempt["name"]: attempt["status"] for attempt in report["attempts"]}
    assert status == {"simp": "failed", "omega": "proved", "exact?": "proved", "linarith": "unavailable"}
    proved = {item["name"]: item for item in report["proved"]}
    assert proved["omega"]["kernel_checked"] and proved["exact?"]["kernel_checked"]
    assert "sorryAx" not in proved["omega"]["axioms"] and proved["exact?"]["axioms"] == []
    assert report["hole"]["declaration"] == "n1_goal" and report["hole"]["mode"] == "tactic"


@needs_lean
@pytest.mark.parametrize("source,expected", [
    ("theorem t : True := by trivial", []),
    ("def t := Float.Model.valid", ["propext", "Quot.sound"]),
    ("axiom custom : True\ntheorem t : True := custom", ["custom"]),
])
def test_uncached_axiom_helper_checks_real_lean_dependencies(environment, source, expected):
    result = hammer.verify(lean.resolve_environment(environment), source, "t", 1, 0, 100, 0,
                           memory_mb=4096, threads=1)
    assert result["elaborated"], result
    assert set(result["axioms"]) == set(expected), result
    assert result["accepted"] is (set(expected) <= hammer.STANDARD_AXIOMS)
    if "Float.Model.valid" in source:
        assert result["lean_precomputed_axioms"] == [], result


@needs_lean
def test_uncached_axiom_helper_in_a_module_file(environment):
    source = "module\npublic theorem t : True := by trivial"
    result = hammer.verify(lean.resolve_environment(environment), source, "t", 2, 0, 100, 0,
                           memory_mb=4096, threads=1)
    assert result["accepted"] and result["axioms"] == [], result


@needs_lean
def test_optional_n1_replays_a_zero_axiom_proof(environment, tmp_path):
    code, output = cli("hammer", "prove", "True", "-e", environment, "--no-external", "-t", "trivial", "--n1",
                       "--memory-mb", 4096, "--threads", 1, "--registry", tmp_path / "registry")
    assert code == 0, output
    report = json.loads(output)
    assert report["n1"]["complete"] and report["n1"]["n1_goal_axioms"] == []
    assert report["n1"]["registered"] and Path(report["n1"]["package"]).is_dir()
    assert hammer.registry.entries(tmp_path / "registry", verify=True)[0]["verified_now"]


@needs_lean
def test_try_on_a_file_reports_the_goal_and_leaves_failures_visible(environment, tmp_path):
    path = tmp_path / "Goal.lean"
    path.write_text("theorem bad (n : Nat) : n + 0 = n + 1 := by\n  sorry\n\ntheorem good (n : Nat) : n + 0 = n := by\n  sorry\n")
    code, output = cli("hammer", "try", path, "5", "-e", environment, "--no-external", "-t", "omega", "-t", "rfl",
                       "--memory-mb", 4096, "--threads", 1)
    report = json.loads(output)
    assert code == 0 and report["hole"]["line"] == 5 and report["hole"]["declaration"] == "good"
    assert {attempt["name"] for attempt in report["attempts"] if attempt["status"] == "proved"} == {"omega", "rfl"}
    code, output = cli("hammer", "try", path, "2", "-e", environment, "--no-external", "-t", "omega",
                       "--memory-mb", 4096, "--threads", 1)
    assert [attempt["status"] for attempt in json.loads(output)["attempts"]] == ["failed"]


SLICE = os.environ.get("N1_TEST_HAMMER_ENVIRONMENT")


@needs_lean
@pytest.mark.skipif(not SLICE or not os.environ.get("N1_TEST_HAMMER_N1"),
                    reason="explicit AWS solver-to-registry checks require N1_TEST_HAMMER_N1=1")
@pytest.mark.parametrize("solver", ["eprover-ho", "vampire", "z3"])
def test_named_solver_cli_imports_a_retained_checked_package(solver, tmp_path):
    statement = "(α : Type) (a b : α) (P Q R : α → Prop) (hRP : ∀ x, R x → P x) " \
                "(hPQ : ∀ x, P x → Q x) (hPa : P a) (hRb : R b) : Q a"
    destination = Path(os.environ.get("N1_TEST_HAMMER_RESULTS", tmp_path)) / solver
    destination.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, "-c", "from n.cli import app; app()", "hammer", "prove", statement,
               "-e", str(SLICE), "-t", f"auto+{solver}", "--n1", "--registry", str(destination / "registry"),
               "--memory-mb", "8192", "--threads", "1", "--each-timeout", "120"]
    result = subprocess.run(command, capture_output=True, text=True, timeout=1800)
    (destination / "stdout.json").write_text(result.stdout)
    (destination / "stderr.log").write_text(result.stderr)
    assert result.returncode == 0, result.stdout + result.stderr
    report = json.loads(result.stdout)
    [attempt] = report["attempts"]
    assert attempt["name"] == f"auto+{solver}" and attempt["status"] == "proved"
    assert attempt["kernel_checked"] and attempt["solver_assisted"]
    assert report["n1"]["complete"] and report["n1"]["solver_assisted"] and report["n1"]["registered"]
    for observed in (attempt["fresh_check"], report["n1"]):
        [evidence] = [e for e in observed["solver_evidence"] if e["solver"] == solver]
        assert evidence["status"] == "unsat" and evidence["proof_rebuilt_by"] == "Duper"
        assert 0 < evidence["selected_facts"] < evidence["supplied_facts"]
    assert hammer.standard_axioms(report["n1"]["axioms"])
    assert hammer.standard_axioms(report["n1"]["n1_goal_axioms"])
    assert Path(report["n1"]["package"]).is_dir()
    assert hammer.registry.entries(destination / "registry", verify=True)[0]["verified_now"]


@needs_lean
@pytest.mark.skipif(not os.environ.get("N1_TEST_LEANHAMMER_ENVIRONMENT"),
                    reason="requires the verified native AWS build environment")
@pytest.mark.parametrize("name,solver,reconstructor,statement", [
    ("leanhammer", "LeanHammer", "LeanHammer", "(p q : Prop) (hp : p) (h : p → q) : q"),
    ("leanhammer+cvc5", "cvc5", "lean-smt", "(a b : Int) (h : a ≤ b) : a + 1 ≤ b + 1"),
])
def test_native_cli_imports_a_retained_checked_package(name, solver, reconstructor, statement, tmp_path):
    environment = os.environ["N1_TEST_LEANHAMMER_ENVIRONMENT"]
    destination = Path(os.environ.get("N1_TEST_HAMMER_RESULTS", tmp_path)) / name
    destination.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, "-c", "from n.cli import app; app()", "hammer", "prove", statement,
               "-e", environment, "-t", name, "--n1", "--registry", str(destination / "registry"),
               "--memory-mb", "8192", "--threads", "1", "--each-timeout", "120"]
    result = subprocess.run(command, capture_output=True, text=True, timeout=1800)
    (destination / "stdout.json").write_text(result.stdout)
    (destination / "stderr.log").write_text(result.stderr)
    assert result.returncode == 0, result.stdout + result.stderr
    report = json.loads(result.stdout)
    [attempt] = report["attempts"]
    assert attempt["name"] == name and attempt["status"] == "proved" and attempt["kernel_checked"]
    assert attempt["solver_assisted"] and report["n1"]["solver_assisted"]
    for observed in (attempt["fresh_check"], report["n1"]):
        assert any(e["solver"] == solver and e["proof_rebuilt_by"] == reconstructor
                   for e in observed["solver_evidence"])
    assert report["n1"]["complete"] and report["n1"]["registered"]
    assert hammer.standard_axioms(report["n1"]["axioms"]) and hammer.standard_axioms(report["n1"]["n1_goal_axioms"])
    assert Path(report["n1"]["package"]).is_dir()
    assert hammer.registry.entries(destination / "registry", verify=True)[0]["verified_now"]
    receipt = json.loads((Path(report["n1"]["package"]) / "checks/receipt.json").read_text())
    assert receipt["replay_environment"]["LEAN_PATH"] == ""
    assert receipt["runs"]["replay"]["command"][0] != receipt["environment"]["lean"]


@needs_lean
@pytest.mark.skipif(not os.environ.get("N1_TEST_LEANHAMMER_ENVIRONMENT"),
                    reason="requires the verified native AWS build environment")
def test_full_offline_hammer_retrieves_a_current_file_premise_and_replays_it(tmp_path):
    environment = os.environ["N1_TEST_LEANHAMMER_ENVIRONMENT"]
    destination = Path(os.environ.get("N1_TEST_HAMMER_RESULTS", tmp_path)) / "full-offline-premise"
    destination.mkdir(parents=True, exist_ok=True)
    path = destination / "LocalPremise.lean"
    source = ("structure LocalWitnessData where\n"
              "  val : Nat\n"
              "  certificate : val = 37\n"
              "opaque localWitness : LocalWitnessData := ⟨37, rfl⟩\n"
              "theorem local_witness_eq : localWitness.val + 1 = 38 :=\n"
              "  congrArg (fun n : Nat => n + 1) localWitness.certificate\n"
              "theorem n1_goal : localWitness.val + 1 = 38 := by\n  sorry\n")
    path.write_text(source)
    line, column, _ = hammer.goals.sorries(source)[0]
    command = [sys.executable, "-c", "from n.cli import app; app()", "hammer", "try", str(path), f"{line}:{column}",
               "-e", environment, "-t", "leanhammer", "--memory-mb", "8192", "--threads", "1",
               "--each-timeout", "120"]
    result = subprocess.run(command, capture_output=True, text=True, timeout=600)
    (destination / "stdout.json").write_text(result.stdout)
    (destination / "stderr.log").write_text(result.stderr)
    assert result.returncode == 0, result.stdout + result.stderr
    report = json.loads(result.stdout)
    [attempt] = report["attempts"]
    assert attempt["status"] == "proved" and attempt["kernel_checked"], attempt
    assert any("local_witness_eq" in observation for observation in attempt["fresh_check"]["premise_observations"]), attempt
    assert any("LocalWitnessData.certificate" in observation
               for observation in attempt["fresh_check"]["premise_observations"]), attempt
    assert any(re.search(r"user input terms:\s*#?\[\s*\]", observation)
               for observation in attempt["fresh_check"]["premise_observations"]), attempt
    assert "disable" not in attempt["tactic"] and "Premises := 0" not in attempt["tactic"]
    assert not attempt.get("empty_suggestions")
    assert not attempt["backend_warnings"], attempt
    assert not attempt["fresh_check"]["warnings"], attempt["fresh_check"]["warnings"]
    finished = hammer._candidate_source(source.replace("sorry", attempt["replacement"], 1),
                                         hammer._candidate_imports(attempt))
    (destination / "Proved.lean").write_text(finished)
    replayed = hammer.n1_replay(lean.resolve_environment(Path(environment)), finished,
                                memory_mb=8192, threads=1, registry_dir=destination / "registry")
    write(destination / "replay-result.json", replayed)
    assert replayed["complete"] and replayed["registered"], replayed
    package = Path(replayed["package"])
    names, dependencies, table = {}, {}, None
    for _, _, record, name in hammer.packages.archive_records(package, hammer.packages.validate(package)):
        if record["kind"] == "table":
            table = record["name"]
        elif record["kind"] == "node" and table == "declarations":
            names[name] = record["value"][1]
        elif record["kind"] == "node" and table == "dependency_edges":
            row = record["value"]
            dependencies[row[0]] = row[1]
    # Full automation may use the retrieved structure certificate directly after simplification.
    # The goal's type does not reference the certificate, so this direct expression edge proves value use.
    used_premise = "LocalWitnessData.certificate"
    assert used_premise in names and names[used_premise] in dependencies[names["n1_goal"]]
    assert hammer.standard_axioms(replayed["axioms"]) and hammer.standard_axioms(replayed["n1_goal_axioms"])
    assert hammer.registry.entries(destination / "registry", verify=True)[0]["verified_now"]
    receipt = json.loads((package / "checks/receipt.json").read_text())
    assert receipt["replay_environment"]["LEAN_PATH"] == ""
    assert receipt["runs"]["replay"]["command"][0] != receipt["environment"]["lean"]
    write(destination / "premise-use.json", {"root": "n1_goal", "used_current_file_premise": used_premise,
          "retrieved": True, "in_direct_expression_dependencies": True,
          "package_sha256": replayed["package_sha256"], "kernel_checked": replayed["complete"]})


@needs_lean
@pytest.mark.skipif(not (hammer.built() and "eprover-ho" in hammer.solver_paths() and SLICE),
                    reason="needs `n hammer build`, `n hammer fetch` and N1_TEST_HAMMER_ENVIRONMENT (an environment "
                           "record with Batteries on LEAN_PATH)")
def test_e_selects_premises_and_duper_rebuilds_a_kernel_checked_proof():
    statement = "(α : Type) (P Q R : α → Prop) (a b : α) (h0 : ∀ x, R x → P x) (h1 : ∀ x, P x → Q x) (h2 : P a) (h3 : R b) : Q a"
    code, output = cli("hammer", "prove", statement, "-e", SLICE, "-t", "auto+eprover-ho", "-t", "auto+vampire")
    assert code == 0, output
    report = json.loads(output)
    for attempt in report["attempts"]:
        if attempt["name"] == "auto+vampire" and "vampire" not in hammer.solver_paths():
            continue
        assert attempt["status"] == "proved" and attempt["kernel_checked"], attempt
        [call] = attempt["external_calls"]
        assert call["status"] == "Unsatisfiable" and len(call["used"]) < call["facts"]
        assert set(attempt["fresh_check"]["axioms"]) <= hammer.STANDARD_AXIOMS
