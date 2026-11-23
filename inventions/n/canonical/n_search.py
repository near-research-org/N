"""Optimal multi-core parallel N auto proof searcher (pure .n, zero sidecars)."""

from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess

from .compiler import ROOT, CompileError, check_pure_n_path, compile_file
from .lean import LeanEmitError, check_lean, emit_source


ENGINE_SRC = ROOT / "inventions/n/canonical/n_search_engine.c"
ENGINE_BIN = ROOT / ".build/n-search-engine"


def ensure_engine() -> Path:
    ENGINE_BIN.parent.mkdir(parents=True, exist_ok=True)
    need_build = not ENGINE_BIN.is_file() or (
        ENGINE_SRC.stat().st_mtime > ENGINE_BIN.stat().st_mtime
    )
    if need_build:
        cc = os.environ.get("CC", "clang")
        res = subprocess.run(
            [cc, "-O3", "-pthread", "-o", str(ENGINE_BIN), str(ENGINE_SRC)],
            text=True,
            capture_output=True,
            check=False,
        )
        if res.returncode != 0:
            raise LeanEmitError(
                f"Failed to compile N proof search engine: {res.stderr.strip()}"
            )
    return ENGINE_BIN


def _encode_scope_for_engine(scope: dict) -> tuple[str, list[str], int, list[dict]]:
    """Convert a parsed canonical N scope (from Bend JSON IR) into exact N log-polynomial input.

    Under canonical N:
      - ε↑τ -> +1,  ε↓τ -> -1
      - ε↑x -> +x,  ε↓x -> -x
      - B↑τ -> +ln_B,  B↓τ -> -ln_B
      - B↑x -> +x * ln_B,  B↓x -> -x * ln_B
    """
    stmts = [s for s in scope.get("statements", []) if s.get("rhs") is not None]
    if not stmts:
        raise CompileError("Goal scope contains no comparison statements.")

    var_index: dict[str, int] = {}
    var_names: list[str] = []

    def vid(name: str) -> int:
        if name not in var_index:
            var_index[name] = len(var_names)
            var_names.append(name)
        return var_index[name]

    def side_terms(terms: list[dict], sign: int) -> dict[tuple[tuple[int, int], ...], int]:
        acc: dict[tuple[tuple[int, int], ...], int] = defaultdict(int)
        for term in terms:
            s = sign * int(term["direction"])
            base = term["base"]
            amount = term["amount"]
            factors: dict[int, int] = defaultdict(int)
            if base != "ε":
                factors[vid(f"ln_{base}")] += 1
            if amount != "τ":
                factors[vid(amount)] += 1
            key = tuple(sorted(factors.items()))
            acc[key] += s
        return {k: v for k, v in acc.items() if v != 0}

    def stmt_poly(stmt: dict) -> list[tuple[int, tuple[tuple[int, int], ...]]]:
        lhs = side_terms(stmt["lhs"], 1)
        rhs = side_terms(stmt["rhs"], -1)
        merged: dict[tuple[tuple[int, int], ...], int] = defaultdict(int)
        for k, v in lhs.items():
            merged[k] += v
        for k, v in rhs.items():
            merged[k] += v
        return [(v, k) for k, v in sorted(merged.items()) if v != 0]

    # Separate givens from goal(s) (the last comparison in the marked scope)
    givens = stmts[:-1]
    goal = stmts[-1]

    encoded_givens = [(int(g["line"]), stmt_poly(g)) for g in givens]
    encoded_goal = (int(goal["line"]), stmt_poly(goal))

    lines = [f"VARS {len(var_names)}"]
    if var_names:
        lines.append(" ".join(var_names))
    for line_no, terms in encoded_givens:
        lines.append(f"GIVEN {line_no} {len(terms)}")
        for coeff, factors in terms:
            f_str = " ".join(f"{v} {e}" for v, e in factors)
            lines.append(f"{coeff} 1 {len(factors)}" + (f" {f_str}" if f_str else ""))
    g_line, g_terms = encoded_goal
    lines.append(f"GOAL {g_line} {len(g_terms)}")
    for coeff, factors in g_terms:
        f_str = " ".join(f"{v} {e}" for v, e in factors)
        lines.append(f"{coeff} 1 {len(factors)}" + (f" {f_str}" if f_str else ""))

    return "\n".join(lines) + "\n", var_names, g_line, stmts


def _run_scope_search(
    engine: Path,
    scope_index: int,
    scope: dict,
    *,
    seconds: float,
    workers: int,
    shortest: bool,
    max_depth: int,
) -> dict:
    payload, _, goal_line, _ = _encode_scope_for_engine(scope)
    cmd = [
        str(engine),
        "--seconds",
        str(seconds),
        "--workers",
        str(workers),
        "--max-depth",
        str(max_depth),
    ]
    if shortest:
        cmd.append("--shortest")
    proc = subprocess.run(
        cmd,
        input=payload,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode not in (0, 1) or not proc.stdout.strip():
        raise LeanEmitError(
            proc.stderr.strip() or f"N proof search engine failed (exit {proc.returncode})."
        )
    data = json.loads(proc.stdout.strip())
    data["scope"] = scope_index
    data["goal_line"] = goal_line
    return data


def search_n(
    source: str | Path,
    *,
    seconds: float = 30.0,
    workers: int | None = None,
    shortest: bool = False,
    max_depth: int = 16,
    bend: str | Path | None = None,
    root: str | Path = ROOT,
    output: str | Path | None = None,
    namespace: str | None = None,
    verify_lean: bool = False,
) -> dict:
    """Run optimal multi-core N proof search directly on a pure .n file."""
    source = Path(source).resolve(strict=True)
    check_pure_n_path(source)
    raw_text = source.read_text(encoding="utf-8")
    if "≅?" not in raw_text:
        raise CompileError(
            f"No ≅? goal marker found in {source}. Mark the target comparison with ≅? inside the .n file."
        )

    ir = compile_file(source, root=root, bend=bend)
    goal_scopes = ir.get("goal_scopes", [])
    scopes = ir["scopes"]
    if goal_scopes == "all":
        target_indices = list(range(1, len(scopes) + 1))
    else:
        target_indices = [int(i) for i in goal_scopes]
    if not target_indices:
        raise CompileError("No marked goal scopes found in compiled N IR.")

    total_cpus = workers if workers and workers > 0 else (os.cpu_count() or 1)
    engine = ensure_engine()

    # Split workers cleanly across scopes if there are multiple goal scopes
    if len(target_indices) == 1:
        scope_reports = [
            _run_scope_search(
                engine,
                target_indices[0],
                scopes[target_indices[0] - 1],
                seconds=seconds,
                workers=total_cpus,
                shortest=shortest,
                max_depth=max_depth,
            )
        ]
    else:
        per_scope_workers = max(1, total_cpus // len(target_indices))
        with ThreadPoolExecutor(max_workers=min(len(target_indices), total_cpus)) as pool:
            futs = [
                pool.submit(
                    _run_scope_search,
                    engine,
                    idx,
                    scopes[idx - 1],
                    seconds=seconds,
                    workers=per_scope_workers,
                    shortest=shortest,
                    max_depth=max_depth,
                )
                for idx in target_indices
            ]
            scope_reports = [f.result() for f in futs]

    all_proved = all(r["status"] == "proved" for r in scope_reports)
    total_states = sum(int(r.get("states_explored", 0)) for r in scope_reports)
    total_ms = sum(float(r.get("elapsed_ms", 0.0)) for r in scope_reports)
    total_steps = sum(int(r.get("step_count", 0)) for r in scope_reports if r["status"] == "proved")
    sps = (total_states * 1000.0 / total_ms) if total_ms > 0 else 0.0

    report = {
        "status": "proved" if all_proved else "unresolved",
        "source": str(source),
        "workers": total_cpus,
        "goal_scopes": target_indices,
        "total_states_explored": total_states,
        "total_elapsed_ms": round(total_ms, 3),
        "states_per_sec": round(sps, 1),
        "total_steps": total_steps if all_proved else None,
        "scopes": scope_reports,
    }

    if all_proved and (output is not None or verify_lean):
        lean_code = emit_source(source, namespace=namespace, bend=bend, root=root)
        # Append trace comment of N-native optimal proof steps
        trace_lines = ["-- Proved natively by N optimal parallel proof searcher (zero sidecars)"]
        for sr in scope_reports:
            trace_lines.append(
                f"-- Scope {sr['scope']} ({sr['method']}, {sr['step_count']} steps, "
                f"{sr['states_explored']} states, {sr['elapsed_ms']} ms): {json.dumps(sr['steps'])}"
            )
        cert = "\n".join(trace_lines) + "\n" + lean_code
        if verify_lean:
            ok, messages = check_lean(cert, root=root)
            report["lean_verified"] = ok
            if not ok:
                report["lean_diagnostic"] = messages
                report["status"] = "unresolved"
        if output is not None and report["status"] == "proved":
            Path(output).write_text(cert, encoding="utf-8")
            report["certificate"] = str(Path(output).resolve())

    return report
