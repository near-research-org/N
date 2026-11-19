"""Exact shared proofs in the finite native atomic equality fragment."""

from dataclasses import dataclass
from itertools import combinations
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from .compiler import ROOT, CompilerUnavailable, _compile_resolved
from .lean import LeanEmitError, LeanUnavailable
from .packages import package_build


def edge(a, b):
    return (a, b) if a <= b else (b, a)


@dataclass(frozen=True)
class Join:
    claim: tuple[str, str]
    pivot: str


def atom(terms):
    if len(terms or []) == 1:
        term = terms[0]
        amount = term["amount"]
        if (term["base"] == "ε" and term["direction"] == 1 and "unit" not in term
                and amount.isidentifier() and amount not in {"ε", "τ"}):
            return amount
    raise ValueError("Shared proof search supports comparisons between forward ε turns with named amounts.")


def problem(ir, lines):
    givens = None
    goals = []
    for scope in ir["scopes"]:
        rows = scope["statements"]
        markers = ["≅?" in lines[row["line"] - 1] for row in rows]
        if markers != [False] * (len(rows) - 1) + [True]:
            raise ValueError("Mark the final comparison in each scope with ≅?.")
        claims = [edge(atom(row["lhs"]), atom(row["rhs"])) for row in rows[:-1]]
        context = frozenset(claim for claim in claims if claim[0] != claim[1])
        if givens is None:
            givens = context
        elif givens != context:
            raise ValueError("All target scopes must have the same comparison givens.")
        goals.append((rows[-1]["line"], atom(rows[-1]["lhs"]), atom(rows[-1]["rhs"])))
    return givens, goals


def saturate(givens, requested, atoms, deadline):
    """Use only requested conclusions, recording the first derivation of each."""
    known = set(givens)
    pending = sorted(requested - known)
    steps = []
    while pending:
        if time.monotonic() >= deadline:
            raise TimeoutError
        next_pending = []
        for claim in pending:
            a, b = claim
            pivot = next((c for c in atoms if c != a and c != b
                          and edge(a, c) in known and edge(c, b) in known), None)
            if pivot is None:
                next_pending.append(claim)
                continue
            known.add(claim)
            steps.append(Join(claim, pivot))
        if len(next_pending) == len(pending):
            break
        pending = next_pending
    return known, steps


def optimize(givens, goals, deadline):
    """Choose the smallest producible superset of the nontrivial targets."""
    if time.monotonic() >= deadline:
        raise TimeoutError
    atoms = sorted({v for pair in givens | goals for v in pair})
    needed = {pair for pair in goals - givens if pair[0] != pair[1]}
    if not needed:
        return []
    universe = set(combinations(atoms, 2))
    reachable, _ = saturate(givens, universe, atoms, deadline)
    if not needed <= reachable:
        return None
    auxiliary = sorted(reachable - needed - givens)
    # One proof per equality suffices. The selected conclusions must admit an
    # ordering from the givens, which restricted saturation checks.
    for size in range(len(auxiliary) + 1):
        for extra in combinations(auxiliary, size):
            if time.monotonic() >= deadline:
                raise TimeoutError
            known, steps = saturate(givens, needed.union(extra), atoms, deadline)
            if needed <= known:
                return steps


def certificate(givens, goals, steps):
    """Replay in an arbitrary carrier, using only initial hypotheses and Eq rules."""
    atoms = sorted({v for pair in givens for v in pair} | {v for _, a, b in goals for v in (a, b)})
    names = {v: f"x{i}" for i, v in enumerate(atoms, 1)}
    arguments = " ".join(names.values())
    out = [
        "set_option linter.unusedVariables false",
        "theorem nShared.{u} {Carrier : Sort u}",
        f"    ({arguments} : Carrier)",
    ]
    known = {}
    for i, (a, b) in enumerate(sorted(givens), 1):
        known[a, b] = f"h{i}"
        out.append(f"    (h{i} : {names[a]} = {names[b]})")

    def orient(a, b):
        if a == b:
            return f"(Eq.refl {names[a]})"
        proof = known.get(edge(a, b))
        if proof is None:
            raise LeanEmitError(f"Shared proof refers to unavailable equality {a} = {b}.")
        return proof if a < b else f"(Eq.symm {proof})"

    conjunction = " ∧ ".join(f"({names[a]} = {names[b]})" for _, a, b in goals)
    out.append(f"    : {conjunction} := by")
    for i, step in enumerate(steps, 1):
        a, b = step.claim
        c = step.pivot
        if step.claim in known or len({a, b, c}) != 3:
            raise LeanEmitError("Invalid shared proof step.")
        lhs, rhs = orient(a, c), orient(c, b)
        out.append(f"  have d{i} : {names[a]} = {names[b]} := Eq.trans {lhs} {rhs}")
        known[step.claim] = f"d{i}"
    proofs = [orient(a, b) for _, a, b in goals]
    proof = proofs[0] if len(proofs) == 1 else "⟨" + ", ".join(proofs) + "⟩"
    out.extend((f"  exact {proof}", "#print axioms nShared", ""))
    atom_map = " ".join(f"{names[v]}={v}" for v in atoms)
    goal_lines = ", ".join(str(line) for line, _, _ in goals)
    return f"-- N amount names {atom_map}\n-- N target lines {goal_lines}\n" + "\n".join(out)


def compress(source, *, seconds=60, bend=None):
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError("Search time must be positive and finite.")
    source = Path(source).resolve(strict=True)
    if any(Path(str(source) + suffix).is_file() for suffix in (".scope", ".order")):
        raise ValueError("Shared proof search requires a native N comparison document.")
    deadline = time.monotonic() + seconds
    report = {"rule": "atomic-equality-transitivity"}
    try:
        with package_build(source, bend=bend) as build:
            original = build.source.read_bytes()
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError
            try:
                ir = _compile_resolved(build.source, ROOT, bend, remaining)
            except CompilerUnavailable as exc:
                if isinstance(exc.__cause__, subprocess.TimeoutExpired):
                    raise TimeoutError from exc
                raise
            if original != build.source.read_bytes():
                raise ValueError("The N source changed during compilation.")
            if ir.keys() - {"version", "scopes", "goal_scopes"}:
                raise ValueError("Shared proof search requires unlinked atomic comparisons.")
            givens, goals = problem(ir, original.decode("utf-8").split("\n"))
            report["imports"] = build.closure(build.direct)
            steps = optimize(givens, {edge(a, b) for _, a, b in goals}, deadline)
            if steps is None:
                return dict(report, status="unreachable"), None
            text = build.annotate(certificate(givens, goals, steps))
        lean = os.environ.get("FTN_LEAN") or shutil.which("lean")
        if lean is None:
            raise LeanUnavailable("Lean is not on PATH.")
        with tempfile.TemporaryDirectory(prefix="n-shared-proof-") as temp:
            path = Path(temp) / "Proof.lean"
            path.write_text(text, encoding="utf-8")
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError
            result = subprocess.run([lean, path], cwd=ROOT, capture_output=True,
                                    text=True, timeout=remaining)
            if result.returncode or "'nShared' does not depend on any axioms" not in result.stdout:
                raise LeanEmitError("Shared proof replay failed: " + (result.stdout + result.stderr).strip())
    except (TimeoutError, subprocess.TimeoutExpired):
        return dict(report, status="unresolved", diagnostic="Shared proof search or replay timed out."), None
    return dict(report, status="optimal", cost=len(steps), goals=goals,
                steps=[{"claim": s.claim, "pivot": s.pivot} for s in steps]), text
