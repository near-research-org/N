#!/usr/bin/env python3
"""Reproduce the isolated force-driven rule experiment; exit 1 is incompatibility.

The raw trace is numerical evidence. ForceObstruction is a separate exact proof
for the explicitly stated real initial dynamics, not a Float-refinement theorem.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
import check


def fingerprint(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def summarize_case(case):
    states = case["states"]
    summary = {k: v for k, v in case.items() if k != "states"}
    summary["completed_ticks"] = len(states)
    for key in ("first_home_mismatch", "first_birth_clock_home_mismatch",
                "first_birth_mismatch", "first_spin_mismatch", "first_force_mismatch"):
        summary[key] = None
    summary["max_spin_norm_error"] = 0
    for state in states:
        tick = state["tick"]
        for body in state["bodies"]:
            summary["max_spin_norm_error"] = max(summary["max_spin_norm_error"],
                                                  abs(body["spin_norm"] - 1))
            if body["home"] != body["scheduled_home"]:
                event = {"tick": tick, **body}
                if summary["first_home_mismatch"] is None:
                    summary["first_home_mismatch"] = event
                if body["label"] != 1 and summary["first_birth_clock_home_mismatch"] is None:
                    summary["first_birth_clock_home_mismatch"] = event
        for actual, expected, key in (
            ("births", "reference_births", "first_birth_mismatch"),
            ("spin", "reference_spin", "first_spin_mismatch"),
            ("accumulated", "reference_accumulated", "first_force_mismatch"),
        ):
            if state[actual] != state[expected] and summary[key] is None:
                summary[key] = {"tick": tick, "actual": state[actual], "reference": state[expected]}
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib")
    parser.add_argument("--lean")
    args = parser.parse_args()
    if args.lean:
        os.environ["FTN_LEAN"] = args.lean
    lean, version, dependencies = check.environment(args.mathlib)
    paths = [check.BUILD, HERE / ".build", ROOT / "math/GRH/.build",
             ROOT / "math/Progress/.build", *dependencies]
    output = HERE / ".build"
    output.mkdir(exist_ok=True)
    report = {
        "status": "incomplete", "lean": version, "mathlib_revision": check.PIN,
        "base_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "scope": "All born centers; force-driven experimental Isomorphism; no subsystem evolution.",
        "numerical_scope": "Finite Float trajectories, not a proof of the continuous coupled dynamics.",
        "exact_scope": "Real zero-field initial motion; no Float-to-real refinement is claimed.",
        "home_reading": "Physical return to the birth origin; canonical FTN Home is phase closure.",
        "time_reading": "External integer sampling after the initial clock fails; time is not derived from the force.",
        "source_sha256": {str(p.relative_to(ROOT)): fingerprint(p) for p in (
            ROOT / "FTN.lean", ROOT / "math/Progress/IsomorphismProjection.lean",
            HERE / "ForceObstruction.lean", HERE / "Run.lean", Path(__file__),
            ROOT / "physics/ToE/src/suite/magnet.py", ROOT / "physics/ToE/src/THEORY.md")},
        "checks": [], "cases": [],
    }
    # Arithmetic outside the experimental rule must remain the same reference.
    old = subprocess.check_output(["git", "show", "HEAD:FTN.lean"], cwd=ROOT, text=True)
    new = (ROOT / "FTN.lean").read_text()
    report["arithmetic_reference_unchanged"] = (
        old.split("/-- **The rule.**")[0] == new.split("/-! ## Experimental force-driven Isomorphism")[0]
        and old[old.index("theorem NoBankruptcy"):] == new[new.index("theorem NoBankruptcy"):])
    if not report["arithmetic_reference_unchanged"]:
        raise RuntimeError("Unexpected modification outside the experimental Isomorphism block")

    def compile_module(repo, module, declaration=None, target=False):
        result = check.compile_file(lean, paths, repo, module, target, declaration)
        report["checks"].append(result)
        print(f"{module}: {result['status']}", flush=True)
        return result

    for repo, module, declaration in (
        (ROOT, "FTN", None), (ROOT, "Checks", None),
        (HERE, "ForceObstruction", "SpinForceExperiment.Obstruction.first_clock_not_integer_return_law"),
        (HERE, "Run", "N.Isomorphism"),
    ):
        result = compile_module(repo, module, declaration)
        if result["status"] != "checked":
            report["status"] = "build_error"
            (HERE / "results.json").write_text(json.dumps(report, indent=2) + "\n")
            return 2

    bridge = compile_module(ROOT / "math/Progress", "IsomorphismProjection",
                            "Benchmarks.Projection.reachable_entry", target=True)
    # These unchanged analytic proofs concern the canonical arithmetic. They do
    # not restore its failed identification with the new physical histories.
    grh_target = next(t for t in json.loads((ROOT / "benchmarks/math.json").read_text())["targets"]
                      if t["id"] == "grh")
    for dependency in grh_target["dependencies"]:
        repo = ROOT / dependency["repo"] if isinstance(dependency, dict) else ROOT / grh_target["repo"]
        module = dependency["module"] if isinstance(dependency, dict) else dependency
        result = compile_module(repo, module)
        if result["status"] != "checked":
            report["status"] = "build_error"
            (HERE / "results.json").write_text(json.dumps(report, indent=2) + "\n")
            return 2
    grh = compile_module(ROOT / grh_target["repo"], grh_target["module"],
                         grh_target["declaration"], target=True)
    report["grh_scope"] = "Original canonical arithmetic proof remains open; not a derived bound on interacting histories."
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    process = subprocess.run([lean, "--run", str(HERE / "Run.lean")], cwd=ROOT,
                             env=env, text=True, capture_output=True)
    (output / "trace.jsonl").write_text(process.stdout)
    (output / "run.stderr").write_text(process.stderr)
    if process.returncode:
        report["status"] = "build_error"
        report["run_error"] = process.stderr or process.stdout
        (HERE / "results.json").write_text(json.dumps(report, indent=2) + "\n")
        return 2
    for line in process.stdout.splitlines():
        if not line.startswith("{"):
            continue  # Lean's explicit axiom audit is also printed by --run.
        item = json.loads(line)
        if "source_checks" in item:
            report["source_checks"] = item["source_checks"]
        else:
            report["cases"].append(summarize_case(item))
    kernel = report["source_checks"]
    report["kernel_examples_correct"] = (
        kernel["aligned_on_line"] == {"field": [0, 0, 2], "force": [0, 0, -6]}
        and kernel["parallel_side_by_side"] == {"field": [0, 0, -1], "force": [3, 0, 0]}
        and kernel["full_initial_population"] == {"field": [0, 0, 0], "force": [0, 0, 0]}
        and kernel["collision_is_rejected"] and kernel["zero_substeps_rejected"])
    report["raw_trace_sha256"] = fingerprint(output / "trace.jsonl")
    report["raw_trace"] = str((output / "trace.jsonl").relative_to(ROOT))
    report["refinement"] = []
    for mode in ("rolling", "inertial"):
        for coupling in (0, 0.25, 1, 4):
            group = [c for c in report["cases"] if c["mode"] == mode and
                     c["kappa"] == coupling and c["home_tolerance"] == 1e-8]
            report["refinement"].append({
                "mode": mode, "kappa": coupling,
                "substeps": [c["substeps"] for c in group],
                "first_birth_clock_return_distances": [c["first_birth_clock_home_mismatch"]["distance_from_home"]
                                                        if c["first_birth_clock_home_mismatch"] else None for c in group],
                "certified_error_bound": False,
            })
    report["numerical_limits"] = [
        "Refinement is an empirical check, not a certified error bound or continuous-motion theorem.",
        "Inertial kappa=1 and kappa=4 trajectories do not converge under tested refinement; no physical counterexample inferred from them.",
        "Rolling kappa=4 remains appreciably step-sensitive; use default rolling kappa=1 for the reported numerical comparison.",
        "Sampled home counts do not detect continuous crossings between samples.",
        "Unit spin does not establish energy conservation; neither integrator is asserted to conserve total energy.",
    ]
    report["status"] = ("build_error" if bridge["status"] == "build_error" or grh["status"] == "build_error" or
                        not report["kernel_examples_correct"] or len(report["cases"]) != 26 else
                        "incompatible" if any(c["first_spin_mismatch"] for c in report["cases"]) else
                        "no_numerical_mismatch_found")
    (HERE / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report['cases'])} full-system runs; {report['status']}", flush=True)
    for c in report["cases"]:
        if c["kappa"] == 1 and c["home_tolerance"] == 1e-8:
            print(json.dumps({k: c[k] for k in ("mode", "substeps", "failure",
                  "first_birth_clock_home_mismatch", "first_spin_mismatch")}), flush=True)
    return 2 if report["status"] == "build_error" else 1 if report["status"] == "incompatible" else 0


if __name__ == "__main__":
    raise SystemExit(main())
