#!/usr/bin/env python3
"""Compute the prior physics model's formulas through canonical N and score them.

Every domain folder beside this file holds N sources and a ``manifest.json``
that says, row by row of the observation catalogue, whether the prior model's
formula could be written as canonical N scopes.  This runner checks each
manifest against the shared contract, recomputes every "expressed" row through
the real compiler path (the Bend frontend, then the ordinary-mathematics
backend), hands the values to the unmodified scorer, and collects the ideas
the manifests report as missing.

Writing a prior-model formula in N shows that N can express it.  It is not a
derivation from FTN, and no value here is a new prediction of FTN.  Fitted or
supplied numbers stay labelled as inputs.

Exit status: 0 when every expressed row reproduces; 1 when a row fails or a
manifest is invalid; 2 for setup errors (no Bend, no SymPy, nothing to run).
The only files written are predictions.json, report.json and coverage.json
in the output directory (default ``.build/canonical-physics/``).
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import decimal
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import re
import signal
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DEFAULT_OUTPUT = REPO / ".build" / "canonical-physics"
SCORER = REPO / "experiments/physics" / "scorer"
PRIOR_PREDICTIONS = REPO / "experiments/physics" / "ToE" / "inventions/n" / "predictions.json"
COMMAND = "uv run --quiet --with sympy==1.14.0 python experiments/physics/canonical/run.py"

STATUSES = ("expressed", "resisted", "input", "no-prior-formula")
PRIOR_STATUSES = ("derived", "input", "none")
PROVENANCES = ("prior-model-fitted", "prior-model-chosen", "measured-not-in-catalogue",
               "mathematical-constant", "row-parameter", "chained")
DOMAIN_WORDS = ("positive", "nonnegative", "negative", "nonpositive", "nonzero")
INTERPRETATIONS = ("real", "amount", "circle")
MISSING_KINDS = ("backend-or-metadata", "new-reading", "new-syntax", "impossible-in-principle")
ROW_KEYS = {"id", "area", "prior_status", "status", "units", "formula", "formula_source", "steps",
            "value", "prior_value", "parity_relative_error", "missing"}
NULLABLE_ROW_KEYS = ("formula", "formula_source", "value", "prior_value", "parity_relative_error", "missing")
STEP_KEYS = {"source", "scope", "interpretation", "bindings", "domains", "output"}

HONESTY = ("Prior-model formulas written in canonical N. This checks that N can express them; "
           "it is not a derivation from FTN and none of these values is a new prediction of FTN. "
           "Fitted or supplied numbers stay labelled as inputs.")
NOTE_PREFIX = "Prior-model formula written in canonical N (expressibility check; not an FTN derivation)"
TINY = 1e-300
_NUMBER = re.compile(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?(?:/[+-]?\d+)?")


class SetupError(RuntimeError):
    """The run cannot start: a tool, the catalogue or the manifests are missing."""


class StepTimeout(BaseException):
    """Raised by the alarm; a BaseException so that library code cannot swallow it."""


# ---------------------------------------------------------------------------
# Exact reading of JSON and of binding values
# ---------------------------------------------------------------------------

def parse_json(text):
    """Parse JSON keeping decimals exact and refusing duplicate keys and non-finite numbers."""
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key {key!r}")
            result[key] = value
        return result

    def constant(name):
        raise ValueError(f"non-finite JSON number {name}")

    return json.loads(text, object_pairs_hook=unique, parse_float=decimal.Decimal, parse_constant=constant)


def as_float(value):
    """A finite float for a JSON number, otherwise None (booleans are not numbers)."""
    if isinstance(value, bool) or not isinstance(value, (int, float, decimal.Decimal)):
        return None
    try:
        result = float(value)
    except (OverflowError, ValueError):
        return None
    return result if math.isfinite(result) else None


def is_letter(value):
    """One Unicode letter other than the reserved ε and τ."""
    return isinstance(value, str) and len(value) == 1 and value.isalpha() and value not in ("ε", "τ")


def parse_exact(text):
    """Read a binding value without evaluating it.

    Returns ("number", Fraction), ("e", None), ("pi", None) or ("chain", letter).
    The numeric grammar is the one ``n.py solve --bind`` accepts.
    """
    if not isinstance(text, str):
        raise ValueError("a binding value must be a string")
    if text in ("e", "pi"):
        return text, None
    if text.startswith("@"):
        if not is_letter(text[1:]):
            raise ValueError("a chained value is @ followed by the output letter of an earlier step")
        return "chain", text[1:]
    if len(text) > 400 or not _NUMBER.fullmatch(text):
        raise ValueError("expected an exact decimal, a fraction, e, pi or @letter")
    exponent = re.search(r"[eE]([+-]?\d+)", text)
    if exponent and abs(int(exponent.group(1))) > 4000:
        raise ValueError("the exponent is out of range")
    try:
        if "/" in text:
            numerator, denominator = text.split("/")
            return "number", Fraction(numerator) / int(denominator)
        return "number", Fraction(text)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("invalid number or zero denominator") from error


def relative_error(value, reference):
    """|value - reference| / max(|reference|, tiny), as the manifest contract defines parity."""
    if value is None or reference is None:
        return None
    return min(abs(value - reference) / max(abs(reference), TINY), sys.float_info.max)


def agrees(value, reference, tolerance, absolute=0.0):
    return abs(value - reference) <= max(tolerance * abs(reference), absolute)


# ---------------------------------------------------------------------------
# Manifest contract
# ---------------------------------------------------------------------------

class Context:
    """Read-only facts the manifests are checked against."""

    def __init__(self, entries, prior, repo=REPO):
        self.entries = entries
        self.prior = prior
        self.repo = repo


def discover(root, wanted=()):
    """Domain folders under root that hold a manifest.json, and those that do not."""
    root = Path(root)
    if not root.is_dir():
        raise SetupError(f"no such manifest root: {root}")
    folders = sorted(path for path in root.iterdir()
                     if path.is_dir() and not path.name.startswith((".", "__")))
    found = [path for path in folders if (path / "manifest.json").is_file()]
    without = [path.name for path in folders if not (path / "manifest.json").is_file()]
    if wanted:
        names = {path.name for path in found}
        unknown = [name for name in wanted if name not in names]
        if unknown:
            raise SetupError("no manifest for domain: " + ", ".join(unknown))
        found = [path for path in found if path.name in set(wanted)]
        without = []
    if not found:
        raise SetupError(f"no <domain>/manifest.json under {root}")
    return found, without


def load_manifest(folder, context):
    """Read one manifest and check it against the contract; nothing is evaluated here."""
    path = folder / "manifest.json"
    manifest = {"folder": folder.name, "path": path, "domain": folder.name, "sha256": None,
                "violations": [], "warnings": [], "rows": []}
    try:
        data = path.read_bytes()
        manifest["sha256"] = hashlib.sha256(data).hexdigest()
        document = parse_json(data.decode("utf-8"))
    except (OSError, UnicodeError, ValueError, RecursionError) as error:
        manifest["violations"].append(f"manifest.json is not readable JSON: {error}")
        return manifest
    if not isinstance(document, dict):
        manifest["violations"].append("manifest.json must be an object with domain and rows")
        return manifest
    domain = document.get("domain")
    if not isinstance(domain, str) or not domain.strip():
        manifest["violations"].append("domain must be a nonempty string")
    else:
        manifest["domain"] = domain
        if domain != folder.name:
            manifest["warnings"].append(f"domain {domain!r} differs from its folder name {folder.name!r}")
    rows = document.get("rows")
    if not isinstance(rows, list):
        manifest["violations"].append("rows must be a list")
        return manifest
    if not rows:
        manifest["warnings"].append("the manifest has no rows")
    manifest["rows"] = [check_row(raw, index, folder, context) for index, raw in enumerate(rows, start=1)]
    return manifest


def check_row(raw, index, folder, context):
    """Normalize one manifest row and list every departure from the contract."""
    row = {"domain": folder.name, "index": index, "id": None, "status": None, "prior_status": None,
           "area": None, "units": None, "formula": None, "formula_source": None,
           "recorded_value": None, "recorded_prior_value": None, "recorded_parity": None,
           "missing": None, "steps": [], "texts": {}, "violations": [], "warnings": []}
    bad, warn = row["violations"].append, row["warnings"].append
    if not isinstance(raw, dict):
        bad("the row must be an object")
        return row

    ident = raw.get("id")
    entry = None
    if not isinstance(ident, str) or not ident:
        bad("id must be a nonempty string")
    else:
        row["id"] = ident
        entry = context.entries.get(ident)
        if entry is None:
            bad(f"id {ident!r} is not in the observation catalogue")
    for key in NULLABLE_ROW_KEYS:
        if key not in raw:
            warn(f"{key} is absent; read as null")
    row["texts"] = {key: value for key, value in raw.items()
                    if key not in ROW_KEYS and isinstance(value, str) and value.strip()}

    for key in ("area", "units"):
        value = raw.get(key)
        if not isinstance(value, str) or not value:
            bad(f"{key} must be a nonempty string")
            continue
        row[key] = value
        if entry is not None and value != entry[key]:
            bad(f"{key} is {value!r} but the catalogue has {entry[key]!r}")

    prior = context.prior.get(ident) if isinstance(ident, str) else None
    actual = prior["status"] if prior is not None else "none"
    prior_status = raw.get("prior_status")
    if prior_status not in PRIOR_STATUSES:
        bad("prior_status must be derived, input or none")
    else:
        row["prior_status"] = prior_status
        if entry is not None and prior_status != actual:
            bad(f"prior_status is {prior_status!r} but the prior predictions file has "
                + ("no prediction for this id" if prior is None else f"status {actual!r}"))
    status = raw.get("status")
    if status not in STATUSES:
        bad("status must be expressed, resisted, input or no-prior-formula")
    else:
        row["status"] = status
        if entry is not None:
            if status in ("expressed", "resisted") and prior is None:
                bad(f"a row can only be {status} when the prior model predicts it; there is no prior prediction")
            elif status == "input" and actual != "input":
                bad("status input is for prior-model inputs; the prior predictions file "
                    + ("has no prediction for this id" if prior is None else f"marks this id {actual!r}"))
            elif status == "no-prior-formula" and prior is not None:
                warn(f"status no-prior-formula, yet the prior predictions file has a {actual} prediction for this id")

    for key in ("formula", "formula_source"):
        value = raw.get(key)
        if value is not None and (not isinstance(value, str) or not value.strip()):
            bad(f"{key} must be a nonempty string or null")
        else:
            row[key] = value
    if status in ("expressed", "resisted") and row["formula"] is None:
        warn("no formula is recorded")
    if row["formula_source"]:
        located = re.sub(r":[\d,\s:-]*$", "", row["formula_source"].split(" ")[0])
        if not (context.repo / located).exists():
            warn(f"formula_source {row['formula_source']!r} does not name an existing repository path")

    value = raw.get("value")
    number = as_float(value)
    if value is not None and number is None:
        bad("value must be a finite number or null")
    row["recorded_value"] = number
    if status == "expressed" and number is None:
        bad("an expressed row needs the value computed through N")
    if status in STATUSES and status != "expressed" and number is not None:
        bad("value is the number computed through N; it must be null on a row that is not expressed")

    value = raw.get("prior_value")
    number = as_float(value)
    if value is not None and number is None:
        bad("prior_value must be a finite number or null")
    row["recorded_prior_value"] = number
    if entry is not None:
        if prior is None and number is not None:
            bad("prior_value must be null: the prior predictions file has no prediction for this id")
        elif prior is not None and number is None and "prior_value" in raw and value is None:
            warn(f"prior_value is null; the prior predictions file has {prior['value']!r}")
        elif prior is not None and number is not None and not agrees(number, float(prior["value"]), 1e-12):
            bad(f"prior_value is {number!r} but the prior predictions file has {prior['value']!r}")

    value = raw.get("parity_relative_error")
    number = as_float(value)
    if value is not None and (number is None or number < 0):
        bad("parity_relative_error must be a nonnegative finite number or null")
    else:
        row["recorded_parity"] = number

    missing = raw.get("missing")
    if missing is not None:
        if not isinstance(missing, dict):
            bad("missing must be null or an object with idea, why, smallest_change and kind")
        else:
            for key in ("idea", "why", "smallest_change"):
                if not isinstance(missing.get(key), str) or not missing[key].strip():
                    bad(f"missing.{key} must be a nonempty string")
            if missing.get("kind") not in MISSING_KINDS:
                bad("missing.kind must be one of: " + ", ".join(MISSING_KINDS))
            row["missing"] = {key: missing.get(key) for key in ("idea", "why", "smallest_change", "kind")}
    elif status == "resisted":
        bad("a resisted row must say which idea is missing")

    steps = raw.get("steps")
    if status == "expressed":
        if not isinstance(steps, list) or not steps:
            bad("an expressed row needs a nonempty list of steps")
        else:
            produced = []
            for number, step in enumerate(steps, start=1):
                row["steps"].append(check_step(step, number, folder, context, produced, row))
    elif steps not in (None, []):
        bad("steps are only for expressed rows")
    return row


def check_step(raw, number, folder, context, produced, row):
    """Normalize one step; ``produced`` lists the output letters of the earlier steps."""
    step = {"source": None, "path": None, "scope": None, "interpretation": "real",
            "bindings": {}, "domains": {}, "output": None}
    where = f"step {number}: "
    bad = lambda message: row["violations"].append(where + message)
    warn = lambda message: row["warnings"].append(where + message)
    if not isinstance(raw, dict):
        bad("a step must be an object")
        return step
    extra = sorted(set(raw) - STEP_KEYS)
    if extra:
        warn("keys outside the contract are ignored: " + ", ".join(extra))

    source = raw.get("source")
    if not isinstance(source, str) or not source.endswith(".n"):
        bad("source must name a .n file in the domain folder")
    else:
        step["source"] = source
        path = (folder / source).resolve()
        if Path(source).is_absolute() or not path.is_relative_to(folder.resolve()):
            bad(f"source {source!r} must stay inside the domain folder")
        elif not path.is_file():
            bad(f"source {source!r} does not exist in the domain folder")
        else:
            step["path"] = path
    scope = raw.get("scope")
    if type(scope) is not int or scope < 1:
        bad("scope must be a one-based whole number")
    else:
        step["scope"] = scope
    if "interpretation" not in raw:
        warn("interpretation is absent; read as real")
    elif raw["interpretation"] not in INTERPRETATIONS:
        bad("interpretation must be real (amount and circle are the other readings the backend has)")
    else:
        step["interpretation"] = raw["interpretation"]

    output = raw.get("output")
    if not is_letter(output):
        bad("output must be one letter (ε and τ are reserved)")
    else:
        step["output"] = output

    bindings = raw.get("bindings", {})
    if "bindings" not in raw:
        warn("bindings is absent; read as empty")
    if not isinstance(bindings, dict):
        bad("bindings must be an object keyed by letter")
        bindings = {}
    for letter, binding in bindings.items():
        checked = check_binding(letter, binding, context, produced, row, where)
        if checked is not None:
            step["bindings"][letter] = checked
    if step["output"] in bindings:
        bad(f"the output {step['output']!r} is itself bound; a step must compute its output")

    domains = raw.get("domains", {})
    if not isinstance(domains, dict):
        bad("domains must be an object keyed by letter")
        domains = {}
    for letter, words in domains.items():
        if isinstance(words, str):
            warn(f"domain of {letter!r} should be a list; read as [{words!r}]")
            words = [words]
        if not is_letter(letter):
            bad(f"domain key {letter!r} must be one letter")
        elif (not isinstance(words, list) or not words
              or any(word not in DOMAIN_WORDS for word in words)):
            bad(f"domain of {letter!r} must list some of: " + ", ".join(DOMAIN_WORDS))
        else:
            step["domains"][letter] = list(dict.fromkeys(words))
    if step["output"]:
        produced.append(step["output"])
    return step


def check_binding(letter, raw, context, produced, row, where):
    bad = lambda message: row["violations"].append(f"{where}binding {letter!r}: {message}")
    warn = lambda message: row["warnings"].append(f"{where}binding {letter!r}: {message}")
    if not is_letter(letter):
        row["violations"].append(f"{where}binding key {letter!r} must be one letter (ε and τ are reserved)")
        return None
    if not isinstance(raw, dict):
        bad("must be an object with value, what, provenance and input_id")
        return None
    binding = {"value": None, "parsed": None, "what": None, "provenance": None, "input_id": None}
    value = raw.get("value")
    if isinstance(value, (int, decimal.Decimal)) and not isinstance(value, bool):
        warn(f"value is a JSON number; the contract asks for a string. Read as the exact decimal {value}")
        value = str(value)
    try:
        binding["parsed"] = parse_exact(value)
        binding["value"] = value
    except ValueError as error:
        bad(f"value {value!r}: {error}")
    what = raw.get("what")
    if not isinstance(what, str) or not what.strip():
        warn("what should say in plain words what the number is")
    else:
        binding["what"] = what
    provenance = raw.get("provenance")
    chained = binding["parsed"] is not None and binding["parsed"][0] == "chain"
    if not isinstance(provenance, str):
        bad("provenance is required")
    elif provenance.startswith("catalogue:"):
        binding["provenance"] = provenance
        if provenance[len("catalogue:"):] not in context.entries:
            bad(f"provenance {provenance!r} does not name a catalogue id")
    elif provenance not in PROVENANCES:
        bad("provenance must be catalogue:<id> or one of: " + ", ".join(PROVENANCES))
    else:
        binding["provenance"] = provenance
    if binding["parsed"] is not None and binding["provenance"] is not None:
        if chained and provenance != "chained":
            bad(f"a chained value needs provenance chained, not {provenance!r}")
        if not chained and provenance == "chained":
            bad("provenance chained needs the value @<output letter of an earlier step>")
    if chained and binding["parsed"][1] not in produced:
        bad(f"no earlier step in this row produces {binding['parsed'][1]!r}")
    input_id = raw.get("input_id")
    if "input_id" not in raw:
        warn("input_id is absent; read as null")
    if input_id is not None:
        if not isinstance(input_id, str) or input_id not in context.entries:
            bad(f"input_id {input_id!r} is not a catalogue id")
        else:
            binding["input_id"] = input_id
            if input_id == row["id"]:
                warn("the row's own measured value is bound as an input")
    elif binding["provenance"] and binding["provenance"].startswith("catalogue:") and "input_id" in raw:
        warn("a catalogue value is bound without an input_id, so the scorer is not told of the dependency")
    if binding["provenance"] and binding["provenance"].startswith("catalogue:") and binding["parsed"] \
            and binding["parsed"][0] == "number":
        entry = context.entries.get(binding["provenance"][len("catalogue:"):])
        if entry is not None and entry.get("value") is not None:
            binding["catalogue_value"] = float(entry["value"])
            binding["catalogue_units"] = entry["units"]
            binding["matches_catalogue"] = agrees(float(binding["parsed"][1]), float(entry["value"]), 1e-9)
    return binding


def flag_duplicates(manifests):
    """A catalogue row may be claimed once; every further claim is a violation."""
    seen = {}
    for manifest in manifests:
        for row in manifest["rows"]:
            if row["id"] is None:
                continue
            first = seen.setdefault(row["id"], row)
            if first is not row:
                row["violations"].append(
                    f"id is already claimed by {first['domain']}/manifest.json row {first['index']}")


# ---------------------------------------------------------------------------
# Computing through N
# ---------------------------------------------------------------------------

@contextmanager
def no_bytecode():
    """Import the compiler and the scorer without leaving bytecode beside them."""
    previous, sys.dont_write_bytecode = sys.dont_write_bytecode, True
    try:
        yield
    finally:
        sys.dont_write_bytecode = previous


class Backend:
    """The real compiler path: Bend frontend, then the ordinary-mathematics backend."""

    def __init__(self, bend=None):
        if str(REPO) not in sys.path:
            sys.path.insert(0, str(REPO))
        with no_bytecode():
            from inventions.n.canonical import compiler
            try:
                self.bend = compiler.find_bend(bend)
            except compiler.CompilerUnavailable as error:
                raise SetupError(str(error)) from error
            try:
                import sympy
            except ImportError as error:
                raise SetupError("SymPy is required to compute through N. Run: " + COMMAND) from error
            from inventions.n.canonical import math as mathematics
        self.sympy, self.compiler, self.mathematics = sympy, compiler, mathematics
        self._compiled = {}

    def compile(self, path):
        """Bend's IR for one source file; each file is compiled once per run."""
        if path not in self._compiled:
            try:
                self._compiled[path] = self.compiler.compile_file(path, bend=self.bend)
            except (self.compiler.CompileError, self.compiler.CompilerUnavailable, OSError) as error:
                self._compiled[path] = error
        if isinstance(self._compiled[path], Exception):
            raise self._compiled[path]
        return self._compiled[path]

    def compile_all(self, paths):
        """Compile the distinct sources side by side; Bend is a separate process for each."""
        def attempt(path):
            try:
                self.compile(path)
            except Exception:  # kept in the cache and raised where the step is evaluated
                pass

        if paths:
            with ThreadPoolExecutor(max_workers=min(8, len(paths))) as pool:
                list(pool.map(attempt, paths))


def with_deadline(seconds, function):
    """Run function(), raising StepTimeout after ``seconds`` where alarms are available."""
    usable = (seconds and seconds > 0 and hasattr(signal, "setitimer")
              and threading.current_thread() is threading.main_thread())
    if not usable:
        return function()

    def expire(signum, frame):
        raise StepTimeout()

    previous = signal.signal(signal.SIGALRM, expire)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return function()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


def scope_letters(scope):
    return {term[key] for statement in scope["statements"]
            for side in (statement["lhs"], statement.get("rhs") or [])
            for term in side for key in ("base", "amount")} - {"ε", "τ"}


def ordinary_math(model):
    """The backend's reading of each statement, in source order, to print under the N text."""
    equations, observations = iter(model.equations), iter(model.observations)
    return [f"value {next(observations)}" if statement["rhs"] is None else f"{next(equations)} = 0"
            for statement in model.statements]


def to_float(sp, value):
    """A double from an exact output, or a ValueError saying why there is none."""
    if value.free_symbols:
        raise ValueError("the output still depends on " + ", ".join(sorted(map(str, value.free_symbols))))
    if value.is_zero:
        return 0.0
    number = sp.N(value, 34)
    if not number.is_Float:
        raise ValueError(f"the output is not a real number ({str(number)[:60]})")
    if number == 0 or number._prec <= 2:
        # No significant digit: an exact zero the backend left unsimplified, or too close to tell.
        if value.equals(0):
            return 0.0
        raise ValueError("the output cannot be told from zero")
    result = float(number)
    if not math.isfinite(result) or result == 0.0:
        raise ValueError(f"the output {str(number)[:40]} is outside floating-point range")
    return result


def numerically_zero(sp, expression):
    """True when a symbol-free residual vanishes to 30 digits; None when that cannot be told."""
    if expression == 0:
        return True
    if expression.free_symbols:
        return None
    try:
        number = sp.N(expression, 60)
        return bool(abs(number) < sp.Float("1e-30"))
    except (TypeError, ValueError):
        return None


def decide(sp, condition):
    """Decide a symbol-free domain condition numerically; None when it cannot be told."""
    if condition is sp.true:
        return True
    if condition is sp.false:
        return False
    if isinstance(condition, sp.Not):
        inner = decide(sp, condition.args[0])
        return None if inner is None else not inner
    if condition.free_symbols or not isinstance(condition, sp.Rel):
        return None
    try:
        gap = sp.N(condition.lhs - condition.rhs, 50)
    except (TypeError, ValueError):
        return None
    if not gap.is_Float:
        return None
    gap = float(gap)
    if abs(gap) < 1e-30:
        return None if isinstance(condition, (sp.Gt, sp.Lt, sp.Ne)) else True
    verdicts = {sp.Gt: gap > 0, sp.Ge: gap > 0, sp.Lt: gap < 0, sp.Le: gap < 0, sp.Ne: True, sp.Eq: False}
    return verdicts.get(type(condition))


def select_branch(sp, result, output, strict):
    """Choose the verified assignment of ``output`` among the backend's branches.

    The backend has already dropped branches that contradict a declared
    domain.  A branch is kept when its equations hold and its remaining
    conditions are true; where the backend left either undecided for a
    symbol-free expression the runner decides it numerically and says so.
    Several kept branches must agree on the output, otherwise the step is
    ambiguous and a domain has to be declared.
    """
    diagnostics = "; ".join(result.diagnostics)
    if result.status == "inconsistent":
        return None, "the scope is inconsistent with its bindings and domains" + (f" ({diagnostics})" if diagnostics else "")
    if strict and result.status not in ("solved", "multiple"):
        return None, f"the backend reports {result.status}" + (f" ({diagnostics})" if diagnostics else "")
    if not result.solutions:
        return None, f"the backend reports {result.status} and returns no assignment" + (f" ({diagnostics})" if diagnostics else "")
    kept, rejected = [], []
    for solution, residuals, conditions in zip(result.solutions, result.residuals, result.conditions):
        if output not in solution:
            rejected.append("the output is not assigned")
            continue
        help_used = []
        zero = [numerically_zero(sp, residual) for residual in residuals]
        if not all(zero):
            rejected.append("an equation is not verified")
            continue
        if any(residual != 0 for residual in residuals):
            help_used.append("equations checked numerically to 30 digits")
        verdicts = [decide(sp, condition) for condition in conditions]
        if any(verdict is False for verdict in verdicts):
            rejected.append("a declared domain is violated")
            continue
        if any(verdict is None for verdict in verdicts):
            rejected.append("a domain condition is undecided: " + ", ".join(
                str(condition) for condition, verdict in zip(conditions, verdicts) if verdict is None)[:160])
            continue
        if conditions:
            help_used.append("domain conditions decided numerically")
        try:
            number = to_float(sp, solution[output])
        except ValueError as error:
            rejected.append(str(error))
            continue
        kept.append((solution[output], number, help_used))
    if not kept:
        reasons = "; ".join(dict.fromkeys(rejected))
        return None, f"the backend reports {result.status}; no branch gives the output ({reasons})"
    distinct = []
    for item in kept:
        if not any(agrees(item[1], other[1], 1e-13) for other in distinct):
            distinct.append(item)
    if len(distinct) > 1:
        values = ", ".join(repr(item[1]) for item in distinct)
        return None, (f"{len(distinct)} branches remain with different values for {output!r} ({values}); "
                      "declare a domain that selects one")
    exact, number, help_used = distinct[0]
    notes = list(help_used)
    free = sorted({str(symbol) for solution in result.solutions for value in solution.values()
                   for symbol in value.free_symbols})
    if free:
        notes.append("the scope leaves " + ", ".join(free) + " undetermined; the output does not depend on them")
    return {"exact": exact, "value": number, "backend_status": result.status,
            "verification": "numeric" if help_used else "backend", "notes": notes}, None


def evaluate_step(backend, step, outputs, options):
    """Solve one step's scope. Returns (detail for the report, exact output or None, error or None)."""
    sp, mathematics, compiler = backend.sympy, backend.mathematics, backend.compiler
    detail = {"source": step["source"], "scope": step["scope"], "interpretation": step["interpretation"],
              "output": step["output"], "statements": [], "ordinary_math": [], "bindings": {},
              "domains": step["domains"], "backend_status": None, "verification": None, "value": None,
              "exact": None, "notes": []}
    for letter, binding in step["bindings"].items():
        shown = {key: binding[key] for key in ("value", "what", "provenance", "input_id")}
        for key in ("catalogue_value", "catalogue_units", "matches_catalogue"):
            if key in binding:
                shown[key] = binding[key]
        detail["bindings"][letter] = shown
    try:
        ir = backend.compile(step["path"])
    except compiler.CompileError as error:
        return detail, None, f"Bend rejected {step['source']}: " + " ".join(str(error).split())[-300:]
    except (compiler.CompilerUnavailable, OSError) as error:
        return detail, None, f"Bend could not compile {step['source']}: {error}"
    if step["scope"] > len(ir["scopes"]):
        return detail, None, f"{step['source']} has {len(ir['scopes'])} scope(s); there is no scope {step['scope']}"
    scope = ir["scopes"][step["scope"] - 1]
    detail["statements"] = [compiler.render_statement(statement) for statement in scope["statements"]]
    letters = scope_letters(scope)
    named = {step["output"], *step["bindings"], *step["domains"]}
    if named - letters:
        return detail, None, ("not in this scope: " + ", ".join(sorted(named - letters))
                              + " (its symbols are " + ", ".join(sorted(letters)) + ")")
    assumptions = {letter: dict.fromkeys(words, True) for letter, words in step["domains"].items()}
    chained = {letter: outputs[binding["parsed"][1]] for letter, binding in step["bindings"].items()
               if binding["parsed"][0] == "chain"}
    modes = ["exact"]
    if chained and not all(value.is_Rational for value in chained.values()):
        modes.append("rational")
    error = None
    for mode in modes:
        inputs = {}
        for letter, binding in step["bindings"].items():
            kind, payload = binding["parsed"]
            if kind == "number":
                inputs[letter] = sp.Rational(payload.numerator, payload.denominator)
            elif kind == "chain":
                inputs[letter] = chained[letter] if mode == "exact" else sp.Rational(sp.N(chained[letter], 50))
            else:
                inputs[letter] = sp.E if kind == "e" else sp.pi
        def attempt():
            result = mathematics.solve_scope(scope, inputs=inputs, assumptions=assumptions,
                                             interpretation=step["interpretation"])
            return (result, *select_branch(sp, result, step["output"], options.strict_status))

        try:
            result, chosen, error = with_deadline(options.timeout, attempt)
        except mathematics.CanonicalMathError as failure:
            return detail, None, f"the backend rejects the step: {failure}"
        except StepTimeout:
            error = f"the backend did not finish within {options.timeout:g} s"
            continue
        except Exception as failure:  # SymPy can fail in ways it does not document
            error = f"the backend failed: {type(failure).__name__}: {failure}"[:300]
            continue
        detail["ordinary_math"] = ordinary_math(result.model)
        if chosen is None:
            detail["backend_status"] = result.status
            continue
        text = str(chosen["exact"])
        detail.update(backend_status=chosen["backend_status"], verification=chosen["verification"],
                      value=chosen["value"], exact=text if len(text) <= 240 else text[:237] + "...",
                      notes=chosen["notes"])
        if chained:
            detail["chain"] = mode
            if mode == "rational":
                detail["notes"].append("the chained value entered as a 50-digit rational; the exact form defeated the backend")
        return detail, chosen["exact"], None
    return detail, None, error


def evaluate_row(backend, row, options):
    """Evaluate the row's steps in order; a chained binding takes the latest earlier output."""
    outputs, details = {}, []
    for number, step in enumerate(row["steps"], start=1):
        detail, exact, error = evaluate_step(backend, step, outputs, options)
        details.append(detail)
        if error:
            return details, None, f"step {number}: {error}"
        outputs[step["output"]] = exact
    return details, details[-1]["value"], None


# ---------------------------------------------------------------------------
# Scorer
# ---------------------------------------------------------------------------

def load_scorer(directory=SCORER):
    """The existing scoring module, loaded from its file and left untouched."""
    path = Path(directory) / "scoring.py"
    if not path.is_file():
        raise SetupError(f"missing scorer: {path}")
    spec = importlib.util.spec_from_file_location("ftn_physics_scoring", path)
    module = importlib.util.module_from_spec(spec)
    with no_bytecode():
        spec.loader.exec_module(module)
    return module


def prediction_note(row, parity):
    parts = [NOTE_PREFIX + "."]
    if row["formula"]:
        formula = " ".join(row["formula"].split())
        parts.append("Formula: " + (formula.rstrip(". ") + "." if len(formula) <= 600 else formula[:600] + "..."))
    route = " -> ".join(f"{step['source']} scope {step['scope']}" for step in row["steps"])
    parts.append(f"N source: {row['domain']}/{route}.")
    bound = []
    for step in row["steps"]:
        for letter, binding in step["bindings"].items():
            if binding["provenance"] != "chained":
                item = f"{letter} [{binding['provenance']}]"
                if item not in bound:
                    bound.append(item)
    if bound:
        parts.append("Bound inputs: " + ", ".join(bound) + ".")
    if parity is not None:
        parts.append(f"Relative difference from the prior model's value: {parity:.3g}.")
    return " ".join(parts)


def records_difference(row, options):
    """True when the manifest itself records the gap between the N value and the prior value.

    The contract lets an expressed row differ from the prior value when the
    difference is explained and documented.  The runner cannot judge an
    explanation; it requires the manifest to state the difference it has in
    parity_relative_error, and prints the row's own words beside it.
    """
    recorded, found = row["recorded_parity"], row["parity_error"]
    if recorded is None or recorded <= options.parity_tolerance:
        return False
    if row["prior_value"] == 0:
        return True  # a relative difference from zero has no agreed size
    return abs(recorded - found) <= max(0.01 * found, 2 * options.tolerance)


def copied_input(row):
    """Name a supplied (measured, fitted or chosen) number that the row's value merely repeats, if any."""
    for step in row["steps"]:
        for letter, binding in step["bindings"].items():
            supplied = binding["provenance"] not in ("row-parameter", "mathematical-constant", "chained")
            if supplied and binding["parsed"][0] == "number" and agrees(row["value"], float(binding["parsed"][1]), 1e-12):
                return f"{letter!r} ({binding['provenance']})"
    return None


def explanation(row):
    """The row's own words about a difference: a free-text field, the missing idea, or the formula."""
    text = next(iter(row["texts"].values()), None) or (row["missing"] or {}).get("why") or row["formula"] or ""
    return " ".join(str(text).split())


def summarize_score(result):
    summary = result["summary"]
    return {key: summary[key] for key in ("entries", "derived", "input_entries", "scored_entries", "chi2", "verdicts")}


# ---------------------------------------------------------------------------
# The run
# ---------------------------------------------------------------------------

def run(options):
    """Do everything except writing and printing; returns (exit code, documents, summary lines)."""
    root = Path(options.root).resolve()
    folders, without = discover(root, options.domain)
    scoring = load_scorer()
    try:
        catalogue = scoring.load_catalogue(options.catalogue)
        prior_document = scoring.read_json(options.prior)
        prior_score = scoring.score(catalogue, prior_document)
        prior_sha256 = hashlib.sha256(Path(options.prior).read_bytes()).hexdigest()
    except (OSError, ValueError) as error:
        raise SetupError(f"cannot read the catalogue or the prior predictions: {error}") from error
    if "predictions" in prior_document:
        prior_document = prior_document["predictions"]
    # A prior entry marked open predicts nothing; only derived and input entries count as predictions.
    prior = {ident: prediction for ident, prediction in prior_document.items()
             if prediction["status"] in ("derived", "input")}
    entries = {entry["id"]: entry for entry in catalogue["entries"]}
    context = Context(entries, prior)

    manifests = [load_manifest(folder, context) for folder in folders]
    flag_duplicates(manifests)
    rows = [row for manifest in manifests for row in manifest["rows"]]

    # Compute every valid expressed row through the compiler.
    todo = [row for row in rows if row["status"] == "expressed" and not row["violations"]]
    backend = Backend(options.bend) if todo else None
    if backend:
        backend.compile_all(sorted({step["path"] for row in todo for step in row["steps"]}))
    sources = {}
    for row in rows:
        row.update(value=None, error=None, step_details=[], reproduction_error=None, parity_error=None,
                   reproduces=None, parity=None, outcome=None)
        prior_row = prior.get(row["id"]) if row["id"] else None
        row["prior_value"] = None if prior_row is None else float(prior_row["value"])
        if row["violations"]:
            row["outcome"] = "invalid"
        elif row["status"] == "input":
            row["outcome"] = "passed-through"
        elif row["status"] != "expressed":
            row["outcome"] = "open"
    for position, row in enumerate(todo, start=1):
        for step in row["steps"]:
            if step["path"] not in sources:
                sources[step["path"]] = hashlib.sha256(step["path"].read_bytes()).hexdigest()
        started = time.monotonic()
        row["step_details"], row["value"], row["error"] = evaluate_row(backend, row, options)
        if options.verbose:
            print(f"[{position}/{len(todo)}] {row['domain']} {row['id']}: "
                  f"{'no value' if row['value'] is None else repr(row['value'])} "
                  f"({time.monotonic() - started:.1f} s)", file=sys.stderr, flush=True)
        if row["value"] is None:
            row["outcome"] = "failed"
            continue
        row["reproduction_error"] = relative_error(row["value"], row["recorded_value"])
        row["reproduces"] = agrees(row["value"], row["recorded_value"], options.tolerance, options.absolute_tolerance)
        row["parity_error"] = relative_error(row["value"], row["prior_value"])
        if agrees(row["value"], row["prior_value"], options.parity_tolerance, options.absolute_tolerance):
            row["parity"] = "ok"
        else:
            row["parity"] = "documented" if records_difference(row, options) else "undocumented"
        if not row["reproduces"]:
            row["outcome"] = "mismatch"
            row["error"] = (f"N gives {row['value']!r}; the manifest records {row['recorded_value']!r} "
                            f"(relative difference {row['reproduction_error']:.3g})")
        elif row["parity"] == "undocumented":
            row["outcome"] = "parity-failure"
            row["error"] = (f"N gives {row['value']!r}; the prior model has {row['prior_value']!r} "
                            f"(relative difference {row['parity_error']:.3g}), and the manifest's "
                            f"parity_relative_error ({row['recorded_parity']!r}) does not record that difference")
        else:
            row["outcome"] = "reproduced" if row["parity"] == "ok" else "documented-difference"
        expected = relative_error(row["recorded_value"], row["recorded_prior_value"])
        if row["recorded_parity"] is None:
            row["warnings"].append("parity_relative_error is not recorded")
        elif (expected is not None and row["recorded_prior_value"] != 0
              and abs(row["recorded_parity"] - expected) > max(1e-12, 1e-3 * expected)):
            row["warnings"].append(f"parity_relative_error is {row['recorded_parity']:.3g}; "
                                   f"value and prior_value give {expected:.3g}")
        row["copied_input"] = copied_input(row)
        if row["copied_input"]:
            row["warnings"].append("the value equals the supplied number bound to "
                                   + row["copied_input"] + "; the scopes pass it through unchanged")

    # Predictions in the scorer's contract: verified expressed rows, and inputs passed through.
    predictions = {}
    for row in rows:
        if row["outcome"] == "passed-through":
            predictions[row["id"]] = json.loads(json.dumps(prior[row["id"]]))
        elif row["outcome"] in ("reproduced", "documented-difference"):
            base = prior[row["id"]]
            prediction = {"value": row["value"], "uncertainty": base["uncertainty"], "status": base["status"],
                          "units": entries[row["id"]]["units"],
                          "note": prediction_note(row, row["parity_error"])}
            input_ids = list(dict.fromkeys(binding["input_id"] for step in row["steps"]
                                           for binding in step["bindings"].values() if binding["input_id"]))
            if input_ids:
                prediction["input_ids"] = input_ids
            undeclared = [ident for ident in base.get("input_ids", []) if ident not in input_ids]
            if undeclared:
                row["warnings"].append("the prior prediction declares input_ids that no binding carries: "
                                       + ", ".join(undeclared))
            try:
                scoring.validate_prediction(prediction, row["id"], entries[row["id"]]["units"],
                                            entries[row["id"]].get("physical_domain"))
            except ValueError as error:
                row["outcome"], row["error"] = "failed", f"the scorer rejects the value: {error}"
                continue
            predictions[row["id"]] = prediction
    scorer_error = None
    try:
        canonical_score = scoring.score(catalogue, predictions)
    except ValueError as error:
        canonical_score, scorer_error = None, f"the scorer rejects the predictions: {error}"
    scored = {name: {item["id"]: item for item in result["rows"]} if result else {}
              for name, result in (("canonical", canonical_score), ("prior", prior_score))}

    def verdict(name, ident):
        item = scored[name].get(ident)
        return None if item is None else {"verdict": item["verdict"], "pull": item["pull"]}

    # Per-row report.
    report_rows = []
    for row in rows:
        ident = row["id"]
        report_rows.append({
            "id": ident, "domain": row["domain"], "manifest_row": row["index"],
            "area": entries[ident]["area"] if ident in entries else row["area"],
            "units": entries[ident]["units"] if ident in entries else row["units"],
            "status": row["status"], "prior_status": row["prior_status"], "outcome": row["outcome"],
            "formula": row["formula"], "formula_source": row["formula_source"],
            "value": row["value"], "recorded_value": row["recorded_value"],
            "reproduces": row["reproduces"], "reproduction_relative_error": row["reproduction_error"],
            "prior_value": row["prior_value"], "parity_relative_error": row["parity_error"],
            "parity": row["parity"], "in_predictions": ident in predictions,
            "scorer": {"canonical": verdict("canonical", ident) if ident in entries else None,
                       "prior": verdict("prior", ident) if ident in entries else None},
            "steps": row["step_details"], "missing": row["missing"], "documentation": row["texts"],
            "error": row["error"], "violations": row["violations"], "warnings": row["warnings"],
        })

    coverage = build_coverage(manifests, rows, entries, prior, without)
    failing = [row for row in rows if row["outcome"] in ("invalid", "failed", "mismatch", "parity-failure")]
    invalid_manifests = [manifest for manifest in manifests if manifest["violations"]]
    code = 1 if failing or invalid_manifests or scorer_error else 0

    computed = [item for item in report_rows if item["in_predictions"] and item["status"] == "expressed"]
    changed = [item["id"] for item in computed
               if (item["scorer"]["canonical"] or {}).get("verdict") != (item["scorer"]["prior"] or {}).get("verdict")]
    on_computed = {}
    for name in ("canonical", "prior"):
        counts = Counter((item["scorer"][name] or {}).get("verdict") or "unscored" for item in computed)
        on_computed[name] = {verdict: counts[verdict] for verdict in (*scoring.VERDICTS, "unscored") if counts[verdict]}
    report = {
        "schema_version": 1,
        "statement": HONESTY,
        "exit_code": code,
        "settings": {"root": str(root), "domains": [manifest["folder"] for manifest in manifests],
                     "tolerance": options.tolerance, "parity_tolerance": options.parity_tolerance,
                     "absolute_tolerance": options.absolute_tolerance, "strict_status": options.strict_status,
                     "step_timeout_seconds": options.timeout,
                     "catalogue": str(Path(options.catalogue).resolve()), "prior_predictions": str(Path(options.prior).resolve())},
        "tools": {"python": platform.python_version(),
                  "sympy": backend.sympy.__version__ if backend else None,
                  "bend": backend.bend if backend else None},
        "manifests": [{"domain": manifest["domain"], "folder": manifest["folder"],
                       "path": str(manifest["path"]), "sha256": manifest["sha256"], "rows": len(manifest["rows"]),
                       "valid": not manifest["violations"] and not any(row["violations"] for row in manifest["rows"]),
                       "violations": manifest["violations"], "warnings": manifest["warnings"]}
                      for manifest in manifests],
        "folders_without_manifest": without,
        "sources": [{"path": str(path), "sha256": digest} for path, digest in sorted(sources.items())],
        "prior_predictions_sha256": prior_sha256,
        "scorer": {"canonical": summarize_score(canonical_score) if canonical_score else None,
                   "prior": summarize_score(prior_score), "error": scorer_error,
                   "verdicts_on_the_rows_computed_through_N": on_computed,
                   "expressed_rows_with_a_different_verdict": changed,
                   "note": "The canonical file holds only the rows the manifests cover; every other catalogue row is open there."},
        "summary": [],
        "rows": report_rows,
    }
    report["summary"] = summary_lines(options, manifests, rows, coverage, report, without)
    return code, {"predictions.json": predictions, "report.json": report, "coverage.json": coverage}, report["summary"]


def build_coverage(manifests, rows, entries, prior, without):
    """Counts per domain and per area, and the missing ideas with the rows each blocks."""
    def tally(selected):
        outcomes = Counter(row["outcome"] for row in selected)
        statuses = Counter(row["status"] for row in selected if row["status"])
        return {"rows": len(selected),
                "expressed": statuses["expressed"], "resisted": statuses["resisted"],
                "input": statuses["input"], "no-prior-formula": statuses["no-prior-formula"],
                "expressed_reproduced": outcomes["reproduced"],
                "expressed_with_documented_difference": outcomes["documented-difference"],
                "expressed_not_reproduced": outcomes["failed"] + outcomes["mismatch"] + outcomes["parity-failure"],
                "expressed_invalid": sum(row["outcome"] == "invalid" and row["status"] == "expressed" for row in selected),
                "invalid": outcomes["invalid"]}

    by_id = {}
    for row in rows:
        if row["id"] in entries:
            by_id.setdefault(row["id"], row)
    by_area = {}
    for area in sorted({entry["area"] for entry in entries.values()}):
        idents = [ident for ident, entry in entries.items() if entry["area"] == area]
        counts = tally([by_id[ident] for ident in idents if ident in by_id])
        counts.update(catalogue_rows=len(idents),
                      prior_derived=sum(prior.get(ident, {}).get("status") == "derived" for ident in idents),
                      prior_input=sum(prior.get(ident, {}).get("status") == "input" for ident in idents),
                      not_in_any_manifest=sum(ident not in by_id for ident in idents))
        by_area[area] = counts

    ideas = {}
    for row in rows:
        missing = row["missing"]
        if not missing or not isinstance(missing.get("idea"), str):
            continue
        key = re.sub(r"[\W_]+", " ", missing["idea"].casefold()).strip()
        item = ideas.setdefault(key, {"idea": missing["idea"].strip(), "kinds": [], "rows_blocked": [],
                                      "also_noted_on": [], "domains": [], "why": [], "smallest_change": []})
        label = row["id"] or f"{row['domain']} row {row['index']}"
        (item["rows_blocked"] if row["status"] == "resisted" else item["also_noted_on"]).append(label)
        for name, value in (("kinds", missing.get("kind")), ("domains", row["domain"]),
                            ("why", missing.get("why")), ("smallest_change", missing.get("smallest_change"))):
            if isinstance(value, str) and value.strip() and value.strip() not in item[name]:
                item[name].append(value.strip())
    missing_ideas = sorted(ideas.values(), key=lambda item: (-len(item["rows_blocked"]), -len(item["also_noted_on"]), item["idea"]))
    for item in missing_ideas:
        item["rows_blocked_count"] = len(item["rows_blocked"])

    # What the computed rows were fed: fitted and supplied numbers stay visible as inputs.
    computed = [row for row in rows if row["outcome"] in ("reproduced", "documented-difference")]
    provenances, fitted_rows, off_catalogue = Counter(), [], []
    for row in computed:
        seen = {}
        for step in row["steps"]:
            for letter, binding in step["bindings"].items():
                seen[(letter, binding["value"])] = binding
        for (letter, value), binding in seen.items():
            provenances[binding["provenance"].split(":")[0]] += 1
            if binding.get("matches_catalogue") is False:
                off_catalogue.append({"row": row["id"], "letter": letter, "bound": value,
                                      "catalogue_id": binding["provenance"].split(":", 1)[1],
                                      "catalogue_value": binding["catalogue_value"],
                                      "catalogue_units": binding["catalogue_units"]})
        if any(binding["provenance"] == "prior-model-fitted" for binding in seen.values()):
            fitted_rows.append(row["id"])

    derived = [ident for ident, prediction in prior.items() if prediction["status"] == "derived"]
    outcome = lambda ident: by_id[ident]["outcome"] if ident in by_id else None
    status = lambda ident: by_id[ident]["status"] if ident in by_id else None
    totals = tally(rows)
    totals.update(catalogue_rows=len(entries), manifests=len(manifests),
                  catalogue_rows_in_a_manifest=len(by_id), catalogue_rows_in_no_manifest=len(entries) - len(by_id),
                  prior_predictions=len(prior), prior_derived=len(derived),
                  prior_input=sum(prediction["status"] == "input" for prediction in prior.values()))
    return {
        "schema_version": 1,
        "statement": HONESTY,
        "totals": totals,
        "by_domain": {manifest["folder"]: tally(manifest["rows"]) for manifest in manifests},
        "by_area": by_area,
        "prior_derived_predictions": {
            "total": len(derived),
            "computed_through_N": sum(outcome(ident) in ("reproduced", "documented-difference") for ident in derived),
            "expressed_but_not_reproduced": sorted(ident for ident in derived if status(ident) == "expressed"
                                                   and outcome(ident) not in ("reproduced", "documented-difference")),
            "resisted": sum(status(ident) == "resisted" for ident in derived),
            "other_status": sorted(ident for ident in derived if status(ident) in ("input", "no-prior-formula", None)
                                   and ident in by_id),
            "in_no_manifest": sorted(ident for ident in derived if ident not in by_id),
        },
        "prior_input_predictions_in_no_manifest": sorted(
            ident for ident, prediction in prior.items() if prediction["status"] == "input" and ident not in by_id),
        "missing_ideas": missing_ideas,
        "rows_blocked_by_kind": dict(Counter(row["missing"]["kind"] for row in rows
                                             if row["status"] == "resisted" and row["missing"]
                                             and row["missing"].get("kind") in MISSING_KINDS)),
        "inputs_of_computed_rows": {
            "bindings_by_provenance": dict(sorted(provenances.items())),
            "rows_that_use_prior_model_fitted_numbers": sorted(fitted_rows),
            "rows_whose_value_repeats_a_supplied_number": sorted(row["id"] for row in computed if row.get("copied_input")),
            "catalogue_bindings_that_differ_from_the_catalogue_value": off_catalogue,
        },
        "backend_weakness": {
            "rows_verified_numerically": sorted(row["id"] for row in rows if any(
                detail.get("verification") == "numeric" for detail in row["step_details"]) and row["value"] is not None),
            "rows_chained_as_rationals": sorted(row["id"] for row in rows if any(
                detail.get("chain") == "rational" for detail in row["step_details"]) and row["value"] is not None),
        },
        "folders_without_manifest": without,
    }


def summary_lines(options, manifests, rows, coverage, report, without):
    totals, lines = coverage["totals"], []
    add = lines.append
    add("Canonical N through the physics scorer: prior-model formulas written in N.")
    add("This checks that N can express them. It is not a derivation from FTN.")
    add(f"manifests: {len(manifests)} ({', '.join(manifest['folder'] for manifest in manifests)})")
    add(f"rows: {totals['rows']} listed, {totals['catalogue_rows_in_a_manifest']} of {totals['catalogue_rows']} catalogue rows")
    add(f"  expressed {totals['expressed']}: {totals['expressed_reproduced']} reproduced, "
        f"{totals['expressed_with_documented_difference']} with a documented difference, "
        f"{totals['expressed_not_reproduced']} not reproduced, {totals['expressed_invalid']} invalid")
    add(f"  resisted {totals['resisted']}, input {totals['input']}, no-prior-formula {totals['no-prior-formula']}; "
        f"rows breaking the contract: {totals['invalid']}")
    for name, counts in coverage["by_domain"].items():
        passed = counts["expressed_reproduced"] + counts["expressed_with_documented_difference"]
        add(f"  {name}: {counts['rows']} rows; expressed {counts['expressed']} ({passed} pass), resisted {counts['resisted']}, "
            f"input {counts['input']}, no-prior-formula {counts['no-prior-formula']}")
    derived = coverage["prior_derived_predictions"]
    add(f"prior derived predictions: {derived['total']}; computed through N {derived['computed_through_N']}, "
        f"resisted {derived['resisted']}, in no manifest {len(derived['in_no_manifest'])}")
    errors = [row["parity_error"] for row in rows if row["parity_error"] is not None and row["parity"] == "ok"]
    if errors:
        add(f"parity with the prior model: {len(errors)} rows within {options.parity_tolerance:g} (largest {max(errors):.3g})")
    if report["scorer"]["error"]:
        add("scorer: " + report["scorer"]["error"])
    else:
        tally = lambda counts: ", ".join(f"{count} {verdict}" for verdict, count in counts.items() if count) or "none"
        on_computed = report["scorer"]["verdicts_on_the_rows_computed_through_N"]
        add(f"scorer, on the {sum(on_computed['canonical'].values())} rows computed through N: {tally(on_computed['canonical'])}")
        add(f"  the prior model's own values on those rows: {tally(on_computed['prior'])}")
        changed = report["scorer"]["expressed_rows_with_a_different_verdict"]
        add(f"  rows whose verdict differs from the prior model's: {len(changed)}"
            + (f" ({', '.join(changed[:5])}{', ...' if len(changed) > 5 else ''})" if changed else ""))
        add(f"scorer, whole catalogue, N-computed file (rows outside it are open): {tally(report['scorer']['canonical']['verdicts'])}")
        add(f"scorer, whole catalogue, prior predictions: {tally(report['scorer']['prior']['verdicts'])}")
    fed = coverage["inputs_of_computed_rows"]
    if fed["bindings_by_provenance"]:
        add("numbers bound into the computed rows: "
            + ", ".join(f"{count} {name}" for name, count in fed["bindings_by_provenance"].items())
            + f"; {len(fed['rows_that_use_prior_model_fitted_numbers'])} rows use numbers the prior model fitted")
    weakness = coverage["backend_weakness"]
    if weakness["rows_verified_numerically"] or weakness["rows_chained_as_rationals"]:
        add(f"backend weakness: {len(weakness['rows_verified_numerically'])} rows needed a numeric check, "
            f"{len(weakness['rows_chained_as_rationals'])} a rational chain")
    clip = lambda text: text if len(text) <= options.width else text[:options.width] + "..."
    if coverage["missing_ideas"]:
        add("missing ideas (rows blocked; rows computed anyway that also note it):")
        for item in coverage["missing_ideas"][:options.show]:
            add(f"  {item['rows_blocked_count']:3d}; {len(item['also_noted_on']):3d}  {clip(item['idea'])}  [{', '.join(item['kinds'])}]")
        if len(coverage["missing_ideas"]) > options.show:
            add(f"  ... {len(coverage['missing_ideas']) - options.show} more in coverage.json")
    for row in rows:
        if row["outcome"] == "documented-difference":
            add(f"documented difference: {row['id']} differs from the prior model by {row['parity_error']:.3g}. "
                f"The manifest says: {clip(explanation(row))}")
    if without:
        add("folders without a manifest: " + ", ".join(without))

    # The same remark on many rows is printed once, with the rows it concerns.
    problems, warnings = {}, {}
    for manifest in manifests:
        folder = manifest["folder"]
        for text in manifest["violations"]:
            problems.setdefault((folder, text), []).append("manifest.json")
        for text in manifest["warnings"]:
            warnings.setdefault((folder, text), []).append("manifest.json")
        for row in manifest["rows"]:
            label = f"row {row['index']} ({row['id']})"
            for text in row["violations"]:
                problems.setdefault((folder, text), []).append(label)
            if row["outcome"] in ("failed", "mismatch", "parity-failure"):
                problems.setdefault((folder, f"{row['outcome']}: {row['error']}"), []).append(label)
            for text in row["warnings"]:
                warnings.setdefault((folder, re.sub(r"^step \d+: ", "", text)), []).append(label)
    for title, found, shown in (("warnings", warnings, min(options.show, 10)), ("problems", problems, options.show)):
        if not found:
            continue
        add(f"{title}: {sum(len(labels) for labels in found.values())}"
            + (" (they do not fail the run; all are in report.json)" if title == "warnings" else ""))
        for (folder, text), labels in list(found.items())[:shown]:
            where = ", ".join(labels[:3]) + (f" and {len(labels) - 3} more" if len(labels) > 3 else "")
            add(f"  {folder} {where}: {clip(text) if title == 'warnings' else text}")
        if len(found) > shown:
            add(f"  ... {len(found) - shown} more kinds in report.json")
    return lines


def checked_output(path, root):
    """The output directory, refused when it would put files among sources or gate inputs."""
    output = Path(path).resolve()
    build = REPO / ".build"
    if output.is_relative_to(REPO) and not (output != build and output.is_relative_to(build)):
        raise SetupError(f"inside the repository the output must be a folder under {build}: {output}")
    if output.is_relative_to(root):
        raise SetupError(f"the output directory must be apart from the manifests: {output}")
    if output.exists() and not output.is_dir():
        raise SetupError(f"the output path is not a directory: {output}")
    return output


def write_outputs(output, documents):
    """Write the three documents atomically; nothing else is ever written."""
    encoded = {name: json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
               for name, document in documents.items()}
    output.mkdir(parents=True, exist_ok=True)
    for name, text in encoded.items():
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=output,
                                             prefix="." + name + "-", delete=False) as handle:
                temporary = Path(handle.name)
                handle.write(text)
            os.chmod(temporary, 0o644)
            os.replace(temporary, output / name)
        finally:
            if temporary is not None and temporary.exists():
                temporary.unlink()


def parser():
    result = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    result.add_argument("--root", type=Path, default=HERE, help="folder holding <domain>/manifest.json (default: this folder)")
    result.add_argument("--domain", action="append", default=[], help="only this domain folder; repeat for several")
    result.add_argument("--output", type=Path, default=DEFAULT_OUTPUT, help="where the three JSON files go")
    result.add_argument("--tolerance", type=float, default=1e-9,
                        help="relative tolerance between the value computed here and the manifest's value")
    result.add_argument("--parity-tolerance", type=float, default=None,
                        help="relative tolerance against the prior model's value (default: --tolerance)")
    result.add_argument("--absolute-tolerance", type=float, default=0.0,
                        help="absolute tolerance, for values whose reference is exactly zero")
    result.add_argument("--timeout", type=float, default=120.0, help="seconds allowed per step in the backend; 0 for no limit")
    result.add_argument("--strict-status", action="store_true",
                        help="accept only steps the backend itself reports as solved or multiple")
    result.add_argument("--catalogue", type=Path, default=SCORER / "catalogue", help="observation catalogue (read only)")
    result.add_argument("--prior", type=Path, default=PRIOR_PREDICTIONS, help="prior-model predictions (read only)")
    result.add_argument("--bend", help="Bend 2 executable (or set FTN_BEND)")
    result.add_argument("--verbose", action="store_true", help="print one line per computed row on standard error")
    result.add_argument("--show", type=int, default=25, help="how many problems and missing ideas to print")
    result.add_argument("--width", type=int, default=300, help="how many characters of a manifest's own text to print")
    return result


def main(argv=None):
    options = parser().parse_args(argv)
    if options.parity_tolerance is None:
        options.parity_tolerance = options.tolerance
    with no_bytecode():  # SymPy imports parts of itself lazily while solving
        return _main(options)


def _main(options):
    try:
        for name in ("tolerance", "parity_tolerance", "absolute_tolerance", "timeout"):
            if not math.isfinite(getattr(options, name)) or getattr(options, name) < 0:
                raise SetupError(f"--{name.replace('_', '-')} must be a nonnegative finite number")
        output = checked_output(options.output, Path(options.root).resolve())
        code, documents, lines = run(options)
        try:
            write_outputs(output, documents)
        except OSError as error:
            raise SetupError(f"cannot write the output: {error}") from error
    except SetupError as error:
        print(f"canonical physics: {error}", file=sys.stderr)
        return 2
    print("\n".join(lines))
    print(f"written: {output}/predictions.json, report.json, coverage.json")
    print("result: " + ("every expressed row reproduces" if code == 0 else "see the problems above") + f" (exit {code})")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
