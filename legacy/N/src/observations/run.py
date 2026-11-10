#!/usr/bin/env python3
"""Audit N implementation compatibility and its current formal RH obligation.

This does not execute physics or economics predictions derived from N.

Exit 2: execution/validation error. Exit 1: prediction failures or unmapped
observations or the RH gap remain. Observation baselines are opt-in background;
they are not run by the default, whole-system RH audit.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
N_REPO = HERE.parent.parent
SIGNS = {"+": 1, "-": -1, "0": 0}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree_digest(path):
    """Record source/data identity, excluding caches and generated reports."""
    ignored = {".git", ".cache", ".build", "__pycache__", "checker_report"}
    h = hashlib.sha256()
    for p in sorted(path.rglob("*")):
        if not p.is_file() or ignored.intersection(p.relative_to(path).parts):
            continue
        h.update(str(p.relative_to(path)).encode() + b"\0")
        h.update(p.read_bytes())
    return h.hexdigest()


def execute(name, command, cwd, out, env=None, timeout=900):
    start = time.monotonic()
    log = out / f"{name}.log"
    with log.open("w") as stream:
        try:
            p = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                               stderr=subprocess.STDOUT, timeout=timeout)
            code = p.returncode
        except (OSError, subprocess.TimeoutExpired) as error:
            stream.write(f"\nEXECUTION ERROR: {error}\n")
            code = 2
    result = {"command": [str(x) for x in command], "cwd": str(cwd),
              "exit_code": code, "seconds": round(time.monotonic() - start, 3),
              "log": str(log)}
    print(f"{name}: exit {code}, {result['seconds']}s", flush=True)
    return result


def parse_native(text):
    records = []
    for line in text.splitlines():
        if not re.fullmatch(r"\d+\|[+\-0]\|-?\d+\|[+\-0]+", line):
            continue
        tick, spin, force, arrows = line.split("|")
        records.append({"tick": int(tick), "spin": SIGNS[spin], "force": int(force),
                        "arrows": [SIGNS[x] for x in arrows]})
    if [r["tick"] for r in records] != list(range(1, 257)):
        raise ValueError("Native exporter did not emit exactly ticks 1..256")
    return records


def check_native(records):
    force = 0
    diagonal = feedback = 0
    first_reinforcement = first_clock_budget_failure = None
    for r in records:
        term = force * r["spin"]
        if term > 0 and first_reinforcement is None:
            first_reinforcement = {"tick": r["tick"], "previous_force": force,
                                   "spin": r["spin"], "feedback": term}
        feedback += term
        diagonal += r["spin"] ** 2
        force += r["spin"]
        if r["force"] != force or math.prod(r["arrows"]) != r["spin"]:
            raise ValueError(f"Kernel readout violates its own ledger at tick {r['tick']}")
        if force * force != diagonal + 2 * feedback:
            raise ValueError(f"Whole-run square ledger fails at tick {r['tick']}")
        clocks = len(r["arrows"])
        if force * force > clocks and first_clock_budget_failure is None:
            first_clock_budget_failure = {"tick": r["tick"], "force_square": force * force,
                "unit_clock_count": clocks,
                "scope": "Refutes only the proposed bound F^2 <= number of unit clocks, not RH."}
    return {"ticks": len(records), "force_and_arrow_ledgers": "pass",
            "last_full_force": records[-1]["force"],
            "whole_run_square_ledger": "pass",
            "first_positive_feedback": first_reinforcement,
            "first_unit_clock_budget_failure": first_clock_budget_failure,
            "subsystem_checks": "none",
            "scope": "Exact finite readout checks, not a universal theorem or empirical prediction."}


def lean_environment(grh, out):
    receipt = grh / ".build/pos093/EXTERNAL"
    if not receipt.exists():
        raise FileNotFoundError(f"Missing dependency receipt {receipt}")
    target = out / "lean"
    target.mkdir(exist_ok=True)
    roots = [target, *[grh / p for p in (
        ".build/pos093", ".build/time093", ".build/checks/c048b/lean/main",
        ".build/checks/chain3/lean/main", ".build/checks/chain3/lean/historical-overlays")]]
    env = dict(os.environ, LEAN_PATH=":".join(map(str, roots)) + ":" + receipt.read_text().strip())
    return target, env


def compare_grh(grh, lean, out, records):
    target, env = lean_environment(grh, out)
    source = grh / "src/iterations/093-ftm/N.lean"
    build = execute("grh-N", [lean, "-o", str(target / "N.olean"), str(source)], grh, out, env)
    if build["exit_code"]:
        return {"status": "error", "build": build}
    readout = target / "Readout.lean"
    readout.write_text('import N\nopen Finset\n#eval for i in List.range 256 do\n'
        '  IO.println s!"{i + 1}|{N.classArrow (N.bornBy (i + 1)) (i + 1)}"\n')
    evaluation = execute("grh-readout", [lean, str(readout)], target, out, env)
    if evaluation["exit_code"]:
        return {"status": "error", "build": build, "evaluation": evaluation}
    pairs = [(int(a), int(b)) for a, b in re.findall(r"^(\d+)\|(-?\d+)$",
             Path(evaluation["log"]).read_text(), re.MULTILINE)]
    if len(pairs) != 256:
        raise ValueError(f"Incomplete GRH readout: expected 256 records, got {len(pairs)}")
    expected = [(r["tick"], r["spin"]) for r in records]
    if pairs != expected:
        raise ValueError("Fresh GRH readout and native N disagree")
    return {"status": "pass", "ticks": len(pairs), "source_sha256": digest(source),
            "build": build, "evaluation": evaluation,
            "scope": "Same finite arithmetic readings; no physics/economic identification is inferred."}


def audit_rh(grh, lean, out):
    target, env = lean_environment(grh, out)
    folder = grh / "src/iterations/093-ftm"
    prerequisites = []
    for name in ["Feedback", "Diagnostics"]:
        source = folder / f"{name}.lean"
        if source.exists():
            result = execute(f"grh-{name}", [lean, "-o", str(target / f"{name}.olean"), str(source)],
                             grh, out, env)
            prerequisites.append(result)
            if result["exit_code"]:
                return {"status": "error", "prerequisites": prerequisites}
    result = execute("grh-RH", [lean, str(folder / "RH.lean")], grh, out, env)
    log = Path(result["log"]).read_text()
    error_lines = [line for line in log.splitlines() if "error:" in line]
    gap = "CrossStep ∨ WalkLaw ∨ SpinLaw"
    if result["exit_code"] == 1 and len(error_lines) == 1 and f"⊢ {gap}" in log:
        status = "open"
    elif result["exit_code"] == 0 and "sorryAx" not in log:
        status = "closed"
    else:
        status = "error"
    return {"status": status, "execution": result, "prerequisites": prerequisites,
            "compiler_errors": error_lines, "remaining_goal": gap if status == "open" else None,
            "final_declaration_uses_sorryAx": "'riemann_hypothesis' depends on axioms: [propext, sorryAx" in log,
            "scope": "Whole-system RH obligation; no subsystem or fluid-dynamics claim."}


def snapshot(source, target):
    shutil.copytree(source, target, ignore=shutil.ignore_patterns(
        ".git", ".cache", ".build", "__pycache__", "checker_report"))


def safely(function, *args):
    try:
        return function(*args)
    except Exception as error:
        return {"status": "error", "error": f"{type(error).__name__}: {error}"}


def physics(toe, uv, out):
    copied = out / "ToE"
    snapshot(toe, copied)
    # N_REPO locates the scorer, not a physics evolution backend.
    env = dict(os.environ, N_REPO=str(N_REPO), TOE_REPO=str(copied))
    result = execute("physics-full", [uv, "run", "--offline", "--no-project",
        "--with", "numpy", "--with", "scipy", "python", "-B", "run.py"],
        copied / "src/suite", out, env)
    if result["exit_code"]:
        return {"execution": result, "status": "error"}
    scorer = copied / "src/suite/checker_report/report.json"
    report = json.loads(scorer.read_text())
    legacy = json.loads((copied / "src/suite/results.json").read_text())
    derived = report["theory"]
    return {"status": "baseline completed", "execution": result,
            "legacy_verdicts": dict(Counter(x["verdict"] for x in legacy)),
            "catalogue_verdicts": derived["summary"]["verdicts"],
            "catalogue_entries": derived["summary"]["entries"],
            "report": str(scorer), "html": str(scorer.with_name("index.html")),
            "failed_ids": [x["id"] for x in derived["rows"] if x["verdict"] == "fail"],
            "native_predictions": 0,
            "binding": "unmapped: standalone model formulas and named imports",
            "cached_input": {"path": "src/numerics/all_primes.txt",
                             "sha256": digest(copied / "src/numerics/all_primes.txt"),
                             "note": "The suite reads this stored experiment; it is not a fresh N result."}}


def economics(fte, out):
    copied = out / "FTE"
    snapshot(fte, copied)
    result = execute("economics-full", [sys.executable, "-I",
        "src/fundamental-theorem-of-economics/suite/run.py", "-v"], copied, out)
    rows = [line[4:].split(" | ") for line in Path(result["log"]).read_text().splitlines()
            if line.startswith("ROW ")]
    if result["exit_code"] or len(rows) != 16:
        return {"execution": result, "status": "error"}
    return {"status": "baseline completed", "execution": result,
            "rows": rows, "verdicts": dict(Counter(r[1] for r in rows)),
            "subgroup_checks": "included: firm age/size, wealth groups, capital pooling and cycles",
            "native_predictions": 0,
            "binding": "unmapped: frozen-data tests of an older toy-market interpretation"}


def binding_probe(out, uv):
    """A failing N kernel must not be mistaken for a passing native theory.

    Deliberately invalidate the kernel in an isolated fixture, retaining the
    catalogue. The legacy exporter still produces the same predictions. This
    checks the exporter, not every possible dependency of every model script.
    """
    fake = out / "invalid-N"
    (fake / "src/kernel").mkdir(parents=True)
    (fake / "src/kernel/N.bend").write_text("INTENTIONALLY INVALID N FOR BINDING TEST\n")
    (fake / "research/physics").mkdir(parents=True)
    (fake / "research/physics/scorer").symlink_to(N_REPO / "research/physics/scorer", target_is_directory=True)
    copied = out / "ToE"
    predictions = copied / "src/predictions.json"
    before = digest(predictions)
    env = dict(os.environ, N_REPO=str(fake), TOE_REPO=str(copied))
    result = execute("binding-invalid-N", [uv, "run", "--offline", "--no-project",
        "--with", "numpy", "--with", "scipy", "python", "-B", "to_checker.py"],
        copied / "src/suite", out, env)
    after = digest(predictions)
    return {"execution": result, "predictions_identical": before == after,
            "before_sha256": before, "after_sha256": after,
            "finding": "Exported physics predictions do not execute the selected N kernel."
                if result["exit_code"] == 0 and before == after else "Inspect binding probe log."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="New output directory")
    parser.add_argument("--grh", type=Path, default=N_REPO.parent / "GRH")
    parser.add_argument("--toe", type=Path, default=N_REPO.parent / "ToE")
    parser.add_argument("--fte", type=Path, default=N_REPO.parent / "FTE")
    parser.add_argument("--bend", default=shutil.which("bend") or str(Path.home() / ".bend/bin/bend"))
    parser.add_argument("--lean", default=shutil.which("lean") or "lean")
    parser.add_argument("--uv", default=shutil.which("uv") or "uv")
    parser.add_argument("--include-observation-baselines", action="store_true",
                        help="Opt in to the legacy physics/economics suites; excluded by default")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    provenance = {}
    for name, repo in [("N", N_REPO), ("GRH", args.grh), ("ToE", args.toe), ("FTE", args.fte)]:
        provenance[name] = {"path": str(repo), "head": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip(),
            "status": subprocess.check_output(["git", "status", "--short"], cwd=repo, text=True)}
        if name in ("ToE", "FTE"):
            provenance[name]["source_tree_sha256"] = tree_digest(repo / "src")
    for name, path in [("N.bend", N_REPO / "src/kernel/N.bend"),
                       ("GRH-N.lean", args.grh / "src/iterations/093-ftm/N.lean"),
                       ("Readout.bend", HERE / "Readout.bend"), ("runner", Path(__file__))]:
        provenance[name] = {"path": str(path), "sha256": digest(path)}
    report = {"started_utc": datetime.now(timezone.utc).isoformat(), "provenance": provenance,
              "scope": {"mode": "implementation and RH proof audit",
                        "subsystem_checks": "none",
                        "observation_baselines": "requested" if args.include_observation_baselines else "excluded"}}
    (out / "started.json").write_text(json.dumps(report, indent=2) + "\n")
    with ThreadPoolExecutor(max_workers=2) as pool:
        if args.include_observation_baselines:
            p = pool.submit(safely, physics, args.toe, args.uv, out)
            e = pool.submit(safely, economics, args.fte, out)
        gate = execute("kernel-gate", ["sh", "src/kernel/check.sh"], N_REPO, out,
                       dict(os.environ, BEND=args.bend))
        native = execute("native-readout", [args.bend, str(HERE / "Readout.bend")], HERE, out)
        report["kernel_gate"] = gate
        report["native_execution"] = native
        if gate["exit_code"] == 0 and native["exit_code"] == 0:
            try:
                records = parse_native(Path(native["log"]).read_text())
                (out / "native-records.json").write_text(json.dumps(records, indent=2) + "\n")
                report["native"] = check_native(records)
                report["grh_comparison"] = safely(compare_grh, args.grh, args.lean, out, records)
                if report["grh_comparison"].get("status") == "pass":
                    report["rh"] = safely(audit_rh, args.grh, args.lean, out)
            except ValueError as error:
                report["native"] = {"status": "error", "error": str(error)}
        else:
            report["native"] = {"status": "error"}
        if args.include_observation_baselines:
            report["physics"], report["economics"] = p.result(), e.result()
        else:
            report["physics"] = report["economics"] = {"status": "excluded from this RH-only run"}
    if args.include_observation_baselines and report["physics"]["status"] != "error":
        report["binding_probe"] = safely(binding_probe, out, args.uv)
    errors = (report["native"].get("status") == "error" or
              report.get("grh_comparison", {}).get("status") != "pass" or
              report.get("rh", {}).get("status") not in ("open", "closed") or
              any(report[k]["status"] == "error" for k in ["physics", "economics"]))
    report["overall"] = "execution error" if errors else "implementation audit completed; RH gap remains open; observation mappings unavailable"
    report["exit_code"] = 2 if errors else (1 if report["rh"]["status"] == "open" or args.include_observation_baselines else 0)
    if report["exit_code"] == 0:
        report["overall"] = "RH proof audit passed; observation mappings not tested"
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"overall": report["overall"], "report": str(out / "report.json"),
        "native": report["native"], "physics": report["physics"].get("catalogue_verdicts"),
        "economics": report["economics"].get("verdicts")}, indent=2))
    return report["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
