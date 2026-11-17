"""Emit Lean 4 (Mathlib) statements from the canonical Bend compiler IR.

This module never parses N source: the Bend frontend supplies terms and scope
boundaries. Each scope becomes a Lean structure whose fields are its statements
under an explicitly chosen interpretation, together with its domain facts.

In the positive-real reading the emitter also states and proves that every
assignment of a scope satisfies the accumulated amount (logarithmic) equations,
the ones the SymPy backend solves. Only that direction is emitted.

Emitting Lean asserts nothing about truth. A structure is a statement; a scope
has an assignment exactly when its ``Consistent`` proposition holds.
"""

from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any, Iterable, Mapping


class LeanEmitError(ValueError):
    """The IR or the requested reading has no Lean form in this backend."""


class LeanUnavailable(RuntimeError):
    """Lean or the pinned Mathlib build cannot be run."""


READINGS = ("real", "amount", "circle")
_LEAN_KEYWORDS = frozenset("""
    abbrev at axiom by class def deriving do else end example extends export from fun have if
    import in inductive instance lemma let match mutual namespace noncomputable notation open
    partial private protected section set_option show structure then theorem universe unsafe
    variable where with Prop Sort Type
""".split())
DOMAINS = ("positive", "nonnegative", "negative", "nonpositive", "nonzero", "natural", "prime")
_RESERVED = {"ε", "τ"}


def _letter_like(char: str) -> bool:
    """Lean 4 identifier letters; other letters are emitted as «quoted» names."""
    code = ord(char)
    return (
        (char.isascii() and char.isalpha())
        or (0x3B1 <= code <= 0x3C9 and code != 0x3BB)
        or (0x391 <= code <= 0x3A9 and code not in (0x3A0, 0x3A3, 0x3A2))
        or 0x3CA <= code <= 0x3FB
        or 0x1F00 <= code <= 0x1FFE
    )  # ℝ ℕ ℂ and the other letter-like blocks hold Mathlib notation: always quoted


def ident(name: str) -> str:
    """The Lean identifier for one N symbol."""
    _glyph(name)
    return name if _letter_like(name) else f"«{name}»"


def tag(name: str) -> str:
    """An ASCII-safe label for field names."""
    return name if name.isascii() else f"u{ord(name):04X}"


def _glyph(value: Any) -> str:
    if not isinstance(value, str) or len(value) != 1 or not value.isalpha():
        raise LeanEmitError("symbols must be single Unicode letters")
    return value


def _terms(terms: Any) -> list[dict]:
    if not isinstance(terms, list) or not terms:
        raise LeanEmitError("each expression must contain at least one term")
    result = []
    for term in terms:
        if not isinstance(term, dict) or set(term) - {"base", "amount", "direction", "unit"}:
            raise LeanEmitError("invalid term fields")
        if not {"base", "amount", "direction"} <= set(term):
            raise LeanEmitError("missing term fields")
        _glyph(term["base"])
        _glyph(term["amount"])
        if type(term["direction"]) is not int or term["direction"] not in (-1, 1):
            raise LeanEmitError("direction must be the integer +1 or -1")
        if "unit" in term and term["unit"] != "τ":
            raise LeanEmitError("the only parameterized amount unit is τ")
        result.append(dict(term))
    return result


def _source(statement: dict) -> str:
    def side(terms):
        out = []
        for term in terms:
            amount = term["amount"]
            if term.get("unit") == "τ":
                amount = f"({amount}·τ)"
            out.append(term["base"] + ("↑" if term["direction"] == 1 else "↓") + amount)
        return " ".join(out)

    left = side(statement["lhs"])
    return left if statement["rhs"] is None else left + " ≅ " + side(statement["rhs"])


def _number(value: Any) -> str:
    if value == "e":
        return "Real.exp 1"
    if value == "pi":
        return "Real.pi"
    if isinstance(value, int):
        value = Fraction(value)
    if not isinstance(value, Fraction):
        raise LeanEmitError("bindings must be exact numbers, fractions, e, or pi")
    if value.denominator == 1:
        return f"({value.numerator} : ℝ)"
    return f"({value.numerator} / {value.denominator} : ℝ)"


# ---------------------------------------------------------------------------
# Readings of one term and one expression
# ---------------------------------------------------------------------------

def _amount_real(term: dict) -> str:
    amount = term["amount"]
    text = "(1 : ℝ)" if amount == "τ" else "Real.exp 1" if amount == "ε" else ident(amount)
    return text if term["direction"] == 1 else f"-{text}" if text == ident(amount) else f"-({text})"


def _term_real(term: dict) -> str:
    base, exponent = term["base"], _amount_real(term)
    if base == "τ":
        raise LeanEmitError("τ in a base position has no Lean reading in this backend")
    plain = exponent == ident(term["amount"])
    wrapped = exponent if plain or (exponent.startswith("(") and exponent.endswith(")")) else f"({exponent})"
    if base == "ε":
        return f"Real.exp {wrapped}"
    return f"{ident(base)} ^ {wrapped}"


def _product_real(terms: list[dict]) -> str:
    return " * ".join(_term_real(term) for term in terms)


def _log_real(terms: list[dict]) -> str:
    """The accumulated amount Σ ±amount·ln(base) of an expression."""
    parts = []
    for term in terms:
        amount = term["amount"]
        scalar = "1" if amount == "τ" else "Real.exp 1" if amount == "ε" else ident(amount)
        if term["base"] == "ε":
            piece = scalar
        elif scalar == "1":
            piece = f"Real.log {ident(term['base'])}"
        else:
            piece = f"{scalar} * Real.log {ident(term['base'])}"
        parts.append((term["direction"], piece))
    text = ""
    for index, (direction, piece) in enumerate(parts):
        grouped = piece if " " not in piece else f"({piece})"
        if index == 0:
            text = piece if direction == 1 else f"-{grouped}"
        else:
            text += " + " + piece if direction == 1 else " - " + grouped
    return text


def _turns(terms: list[dict], reading: str) -> str:
    bases = {term["base"] for term in terms}
    if reading == "circle" and bases != {"ε"}:
        raise LeanEmitError("circular conversion is defined only for epsilon bases")
    if reading == "amount" and len(bases) != 1:
        raise LeanEmitError("mixed-base amount comparison requires an explicit base conversion")
    if any(term["amount"] == "ε" for term in terms):
        raise LeanEmitError("epsilon as an amount needs an explicit amount interpretation")
    text = ""
    for index, term in enumerate(terms):
        piece = "1" if term["amount"] == "τ" else ident(term["amount"])
        if index == 0:
            text = piece if term["direction"] == 1 else f"-{piece}"
        else:
            text += (" + " if term["direction"] == 1 else " - ") + piece
    return text


def _value(terms: list[dict], reading: str) -> str:
    if reading == "real":
        return _product_real(terms)
    turns = _turns(terms, reading)
    if reading == "amount":
        return f"({turns} : ℝ)"
    return f"Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (({turns} : ℝ) : ℂ))"


# ---------------------------------------------------------------------------
# Scopes
# ---------------------------------------------------------------------------

def _scope_names(statements: list[dict]) -> tuple[list[str], set[str]]:
    names, bases = set(), set()
    for statement in statements:
        for term in statement["lhs"] + (statement["rhs"] or []):
            names.update((term["base"], term["amount"]))
            bases.add(term["base"])
    return sorted(names - _RESERVED), bases - _RESERVED


def _binders(names: Iterable[str], implicit: bool = False) -> str:
    names = list(names)
    if not names:
        return ""
    inner = " ".join(ident(name) for name in names) + " : ℝ"
    return " {" + inner + "}" if implicit else " (" + inner + ")"


def _domain_fact(name: str, domain: str) -> str:
    x = ident(name)
    return {
        "positive": f"0 < {x}",
        "nonnegative": f"0 ≤ {x}",
        "negative": f"{x} < 0",
        "nonpositive": f"{x} ≤ 0",
        "nonzero": f"{x} ≠ 0",
        # Symbols are single letters, so a longer binder can never capture one.
        "natural": f"∃ nat : ℕ, {x} = (nat : ℝ)",
        "prime": f"∃ nat : ℕ, Nat.Prime nat ∧ {x} = (nat : ℝ)",
    }[domain]


def emit_scope(scope: dict, index: int, *, reading: str = "real",
               inputs: Iterable[str] = (), bindings: Mapping[str, Any] | None = None,
               domains: Mapping[str, Iterable[str]] | None = None) -> str:
    """Lean text for one scope: its structure, consistency, values and amount form."""
    if reading not in READINGS:
        raise LeanEmitError(f"unknown interpretation: {reading}")
    if not isinstance(scope, dict) or set(scope) != {"statements"}:
        raise LeanEmitError("scope must contain only statements")
    raw = scope["statements"]
    if not isinstance(raw, list) or not raw:
        raise LeanEmitError("scope must contain at least one statement or expression")
    statements = []
    for statement in raw:
        if not isinstance(statement, dict) or set(statement) != {"line", "lhs", "rhs"}:
            raise LeanEmitError("invalid statement fields")
        if type(statement["line"]) is not int or statement["line"] < 1:
            raise LeanEmitError("line must be a positive integer")
        statements.append({
            "line": statement["line"],
            "lhs": _terms(statement["lhs"]),
            "rhs": None if statement["rhs"] is None else _terms(statement["rhs"]),
        })
    names, bases = _scope_names(statements)
    inputs = [name for name in dict.fromkeys(inputs)]
    bindings = dict(bindings or {})
    domains = {name: list(dict.fromkeys(values)) for name, values in (domains or {}).items()}
    unknown = (set(inputs) | set(bindings) | set(domains)) - set(names)
    if unknown:
        raise LeanEmitError("metadata names not found in this scope: " + ", ".join(sorted(unknown)))
    if set(inputs) & set(bindings):
        raise LeanEmitError("a symbol cannot be both a free input and a bound value")
    for name, values in domains.items():
        bad = set(values) - set(DOMAINS)
        if bad:
            raise LeanEmitError(f"unsupported domain for {name}: {', '.join(sorted(bad))}")

    name = f"Scope{index}"
    comparisons = [s for s in statements if s["rhs"] is not None]
    if reading == "amount":
        for statement in comparisons:
            if len({term["base"] for term in statement["lhs"] + statement["rhs"]}) != 1:
                raise LeanEmitError("amount equations must compare a common base; "
                                    "use an explicit real conversion for mixed bases")
    observations = [s for s in statements if s["rhs"] is None]
    lines = [s["line"] for s in statements]
    doc = [f"/-- Scope {index}, source line{'s' if len(lines) > 1 else ''} "
           f"{lines[0]}{'–' + str(lines[-1]) if len(lines) > 1 else ''} ({reading} reading).",
           "", "```text", *(_source(s) for s in statements), "```", "-/"]
    out: list[str] = []

    fields: list[tuple[str, str]] = []
    if reading == "real":
        for base in sorted(bases):
            if "positive" not in domains.get(base, ()):  # stated once below otherwise
                fields.append((f"pos_{tag(base)}", f"0 < {ident(base)}"))
    for symbol in names:
        for domain in domains.get(symbol, ()):
            label = f"pos_{tag(symbol)}" if domain == "positive" else f"dom_{tag(symbol)}_{domain}"
            fields.append((label, _domain_fact(symbol, domain)))
    for symbol in names:
        if symbol in bindings:
            fields.append((f"bind_{tag(symbol)}", f"{ident(symbol)} = {_number(bindings[symbol])}"))
    for statement in comparisons:
        fields.append((f"line{statement['line']}",
                       f"{_value(statement['lhs'], reading)} = {_value(statement['rhs'], reading)}"))

    if fields:
        out += doc if comparisons else doc[:-1] + [
            "", "Only standalone expressions: no comparison is asserted.",
            "The fields are the scope's domain facts.", "-/"]
        out.append(f"structure {name}{_binders(names)} : Prop where")
        out += [f"  {label} : {fact}" for label, fact in fields]
        out.append("")
        free = [symbol for symbol in names if symbol in inputs]
        hidden = [symbol for symbol in names if symbol not in inputs]
        applied = " ".join([name, *(ident(symbol) for symbol in names)])
        out.append(f"/-- Scope {index} has an assignment"
                   f"{' for the given inputs' if free else ''}. -/")
        if hidden:
            out.append(f"def {name}.Consistent{_binders(free)} : Prop :=")
            out.append(f"  ∃ {' '.join(ident(symbol) for symbol in hidden)} : ℝ, {applied}")
        else:
            out.append(f"def {name}.Consistent{_binders(free)} : Prop := {applied}")
        out.append("")
        if reading == "real" and comparisons:
            out += _amount_theorem(name, index, names, comparisons)
    for number, statement in enumerate(observations, start=1):
        used, _ = _scope_names([statement])
        kind = "ℂ" if reading == "circle" else "ℝ"
        out += [f"/-- Scope {index}, line {statement['line']}: the value of `{_source(statement)}`"
                f" ({reading} reading). -/",
                f"def {name}.value{number}{_binders(used)} : {kind} :=",
                f"  {_value(statement['lhs'], reading)}", ""]
    if not fields and observations:
        out = doc[:-1] + ["", "Only standalone expressions: no comparison is asserted.", "-/",
                          f"abbrev {name}.source : String := "
                          + json.dumps("\n".join(_source(s) for s in statements), ensure_ascii=False),
                          ""] + out
    return "\n".join(out).rstrip() + "\n"


def _amount_theorem(name: str, index: int, names: list[str], comparisons: list[dict]) -> list[str]:
    goals = [f"({_log_real(s['lhs'])} : ℝ) = {_log_real(s['rhs'])}" for s in comparisons]
    out = [f"/-- Every assignment of scope {index} satisfies its accumulated-amount equations:",
           "each comparison of positive values gives the equality of their logarithms,",
           "`Σ ±amount · ln base`. Proved in this direction; the converse is not emitted. -/",
           f"theorem {name}.amounts{_binders(names, implicit=True)}",
           f"    (hS : {' '.join([name, *(ident(symbol) for symbol in names)])}) :"]
    if len(goals) == 1:
        out.append(f"    {goals[0]} := by")
    else:
        out += [f"    ({goal}) ∧" for goal in goals[:-1]]
        out.append(f"    ({goals[-1]}) := by")
        out.append("  refine ⟨" + ", ".join("?_" for _ in goals) + "⟩")
    for statement in comparisons:
        used = sorted({term["base"] for term in statement["lhs"] + statement["rhs"]} - _RESERVED)
        lemmas = [f"Real.rpow_def_of_pos hS.pos_{tag(base)}" for base in used]
        lemmas += ["← Real.exp_add", "Real.exp_eq_exp"]
        bullet = "  · " if len(goals) > 1 else "  "
        pad = "    " if len(goals) > 1 else "  "
        out.append(f"{bullet}have hline := hS.line{statement['line']}")
        out.append(f"{pad}simp only [{', '.join(lemmas)}] at hline")
        out.append(f"{pad}linear_combination hline")
    out.append("")
    return out


def namespace_for(source: str | Path) -> str:
    stem = re.sub(r"[^0-9A-Za-z]+", " ", Path(source).stem).title().replace(" ", "")
    if not stem or not stem[0].isalpha():
        stem = "Source" + stem
    return "NCanonical." + stem


def emit_lean(ir: dict, *, reading: str = "real", namespace: str = "NCanonical.Source",
              source_name: str = "", inputs: Iterable[str] = (),
              bindings: Mapping[str, Any] | None = None,
              domains: Mapping[str, Iterable[str]] | None = None,
              scope: int | None = None) -> str:
    """Lean 4 text for a compiled program. Metadata applies to every scope that
    contains the named symbol; a name found in no selected scope is an error."""
    if not isinstance(ir, dict) or ir.get("version") != 1 or not isinstance(ir.get("scopes"), list):
        raise LeanEmitError("unsupported IR format")
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*", namespace):
        raise LeanEmitError("the namespace must be a dotted ASCII identifier")
    if set(namespace.split(".")) & _LEAN_KEYWORDS:
        raise LeanEmitError("the namespace uses a word Lean reserves")
    if namespace.split(".")[0] != "NCanonical":
        # Never enter an existing namespace: that would switch on its scoped notation.
        namespace = "NCanonical." + namespace
    selected = list(enumerate(ir["scopes"], start=1))
    if scope is not None:
        if not 1 <= scope <= len(selected):
            raise LeanEmitError(f"scope index must be between 1 and {len(selected)}")
        selected = [selected[scope - 1]]
    inputs = list(dict.fromkeys(inputs))
    bindings = dict(bindings or {})
    domains = {name: list(values) for name, values in (domains or {}).items()}
    present: set[str] = set()
    bodies = []
    for index, item in selected:
        statements = item.get("statements") if isinstance(item, dict) else None
        if not isinstance(statements, list):
            raise LeanEmitError("scope must contain statements")
        local = set()
        for statement in statements:
            if not isinstance(statement, dict):
                raise LeanEmitError("invalid statement fields")
            for side in (statement.get("lhs") or [], statement.get("rhs") or []):
                for term in side:
                    if isinstance(term, dict):
                        local.update(value for value in (term.get("base"), term.get("amount"))
                                     if isinstance(value, str))
        local -= _RESERVED
        present |= local
        bodies.append(emit_scope(
            item, index, reading=reading,
            inputs=[name for name in inputs if name in local],
            bindings={name: value for name, value in bindings.items() if name in local},
            domains={name: values for name, values in domains.items() if name in local},
        ))
    unknown = (set(inputs) | set(bindings) | set(domains)) - present
    if unknown:
        raise LeanEmitError("metadata names not found in the selected scopes: " + ", ".join(sorted(unknown)))
    conventions = {
        "real": "positive-real exponential: τ has amount 1, ε is e, `A↑x` is `A ^ x` for a positive base,\n"
                "`A↓x` is `A ^ (-x)`, and adjacent terms multiply.",
        "amount": "accumulated amounts at a common base: τ has amount 1, `↑` adds and `↓` subtracts.",
        "circle": "final circular position: `ε↑x` is `exp (2π i x)`; only ε bases are read.",
    }[reading]
    header = [
        "import Mathlib", "",
        "/-!",
        f"Generated by `python3 n.py lean` from canonical N source{' `' + source_name + '`' if source_name else ''}.",
        "Do not edit: change the N source and regenerate.", "",
        f"Reading: {conventions}", "",
        "Each scope with something to state is a `structure` whose fields are its",
        "statements and domain facts.",
        "`ScopeK.Consistent` says the scope has an assignment. Nothing here asserts that it does.",
        "-/", "",
        "set_option linter.unusedVariables false",
        "set_option linter.unusedSimpArgs false", "",
        "noncomputable section", "",
        f"namespace {namespace}", "", "",
    ]
    footer = ["", f"end {namespace}", "", "end", ""]
    return "\n".join(header) + "\n".join(bodies) + "\n".join(footer)


# ---------------------------------------------------------------------------
# Checking emitted Lean with the pinned toolchain
# ---------------------------------------------------------------------------

def lean_environment(root: str | Path) -> tuple[str, list[Path]]:
    """Locate Lean and the built Mathlib search path without modifying the checkout."""
    root = Path(root).resolve()
    lean = os.environ.get("FTN_LEAN") or shutil.which("lean")
    if not lean:
        raise LeanUnavailable("Lean is not on PATH; set FTN_LEAN to the pinned Lean executable.")
    selected = os.environ.get("FTN_MATHLIB") or root / ".lake/packages/mathlib"
    library = Path(selected).expanduser().resolve()
    first = library / ".lake/build/lib/lean"
    if not (first / "Mathlib.olean").exists():
        raise LeanUnavailable("Mathlib.olean is missing; fetch or build the Mathlib cache, or set FTN_MATHLIB.")
    try:
        toolchain = (root / "lean-toolchain").read_text().strip()
        version = subprocess.run([lean, "--version"], cwd=root, text=True, capture_output=True,
                                 timeout=120, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError) as exc:
        raise LeanUnavailable(f"Unable to identify the Lean toolchain: {exc}") from exc
    if toolchain.rsplit(":v", 1)[-1] not in version:
        raise LeanUnavailable(f"Wrong Lean version for {toolchain}: {version}")
    pin = re.search(r'rev\s*=\s*"([0-9a-f]{40})"', (root / "lakefile.toml").read_text())
    try:
        revision = subprocess.run(["git", "-C", str(library), "rev-parse", "HEAD"], text=True,
                                  capture_output=True, timeout=120, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        revision = None
    if pin and revision and revision != pin.group(1):
        raise LeanUnavailable(f"Mathlib revision {revision} differs from the pinned {pin.group(1)}.")
    paths = [first]
    manifest = library / "lake-manifest.json"
    if manifest.exists():
        for package in json.loads(manifest.read_text())["packages"]:
            for parent in (library / ".lake/packages", library.parent):
                candidate = parent / package["name"] / ".lake/build/lib/lean"
                if candidate.is_dir():
                    paths.append(candidate)
                    break
    return lean, paths


def check_lean(text: str, *, root: str | Path, timeout: float = 900) -> tuple[bool, str]:
    """Compile Lean text with the pinned toolchain. Returns success and the messages.

    Lean runs with the checkout as its working directory so that the toolchain
    named in `lean-toolchain` is the one selected; the file itself stays in a
    temporary directory and nothing is written into the checkout.
    """
    root = Path(root).resolve()
    lean, paths = lean_environment(root)
    with tempfile.TemporaryDirectory(prefix="n-lean-") as temp:
        path = Path(temp) / "Generated.lean"
        path.write_text(text, encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        try:
            process = subprocess.run([lean, str(path)], cwd=root, env=env, text=True,
                                     capture_output=True, timeout=timeout, check=False)
        except subprocess.TimeoutExpired as exc:
            raise LeanUnavailable(f"Lean exceeded {timeout:g} seconds.") from exc
        except OSError as exc:
            raise LeanUnavailable(f"Unable to run Lean: {exc}") from exc
    messages = (process.stdout + process.stderr).replace(str(path), "Generated.lean").strip()
    return process.returncode == 0, messages
