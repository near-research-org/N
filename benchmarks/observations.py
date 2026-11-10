"""Strict observation gate for the current full-system FTN interpretation.

The archived numerical model is not an FTN derivation. Run its frozen
comparisons as context, but never promote their values to FTN predictions.
An empty FTN prediction set is missing interpretation, not 373 refutations.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def physics(root, output):
    scorer = root / "physics/scorer"
    sys.path.insert(0, str(scorer))
    try:
        from scoring import load_catalogue, read_json, score
        catalogue = load_catalogue(scorer / "catalogue")
        # No physical measurement map or prediction has yet been derived from
        # FTN.lean. Passing {} deliberately keeps every missing value visible.
        strict = score(catalogue, {})
        prior_path = root / "physics/ToE/src/predictions.json"
        prior = score(catalogue, read_json(prior_path))
    finally:
        sys.path.pop(0)
    contract = json.loads((root / "benchmarks/empirical-contract.json").read_text())
    rows = []
    for entry in catalogue["entries"]:
        rows.append({
            "id": entry["id"], "area": entry["area"], "quantity": entry["quantity"],
            "observation": {k: entry.get(k) for k in
                            ("value", "uncertainty", "units", "kind", "source", "note")},
            "status": "missing_interpretation", "ftn_prediction": None,
            "frontier": contract["physics"]["frontier_by_area"].get(
                entry["area"], contract["physics"]["default_frontier"]),
        })
    snapshot_path = root / "physics/ToE/src/suite/results.json"
    snapshot = json.loads(snapshot_path.read_text())
    # These overlap the main catalogue and include qualitative/model-internal
    # tests. Preserve them without counting them as independent observations.
    exploratory = [dict(row, status="missing_interpretation", ftn_prediction=None)
                   for row in snapshot]
    report = {
        "status": "missing_interpretation", "scope": "full-system",
        "summary": {"catalogue_rows": len(rows), "ftn_predictions": 0,
                    "missing_interpretation": len(rows), "ftn_refutations": 0,
                    "preserved_exploratory_rows": len(exploratory)},
        "rows": rows,
        "strict_scorer": strict,
        "prior_model_comparison": {
            "provenance": "Fresh scoring of frozen prior-model predictions; not a fresh model simulation or an FTN derivation",
            "predictions_sha256": digest(prior_path), "result": prior,
        },
        "exploratory_snapshot": {
            "provenance": "Preserved earlier ToE results, not rerun; overlapping/qualitative rows are not added to catalogue totals",
            "sha256": digest(snapshot_path), "rows": exploratory,
        },
        "data_hashes": {str(p.relative_to(root)): digest(p)
                        for p in sorted((scorer / "catalogue").glob("*.json"))},
    }
    write(output / "physics.json", report)
    return {"status": report["status"], "summary": report["summary"],
            "report": str(output / "physics.json")}


def economics(root, output):
    suite = root / "economics/FTE/src/fundamental-theorem-of-economics/suite"
    checks = sorted(suite.glob("*/check.py"))
    rows, failures, runs = [], [], []
    for script in checks:
        process = subprocess.run([sys.executable, "-I", str(script)], cwd=suite,
                                 capture_output=True, text=True, timeout=60)
        log = output / "economics-logs" / (script.parent.name + ".txt")
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text(process.stdout + process.stderr)
        parsed = []
        for line in process.stdout.splitlines():
            if line.startswith("ROW "):
                cells = line[4:].split(" | ", 2)
                if len(cells) != 3:
                    raise ValueError(f"Malformed observation row from {script}")
                parsed.append(cells)
        if process.returncode or not parsed:
            failures.append({"check": script.parent.name, "exit_code": process.returncode,
                             "log": str(log)})
        runs.append({"check": script.parent.name, "exit_code": process.returncode,
                     "rows": len(parsed), "log": str(log), "source_sha256": digest(script)})
        for label, old_verdict, statistic in parsed:
            rows.append({
                "id": label.split()[0], "check": script.parent.name, "quantity": label,
                "status": "missing_interpretation", "ftn_prediction": None,
                "observed_statistic_and_prior_comparison": statistic,
                "prior_model_verdict": old_verdict,
                "frontier": "Derive agents, goods, prices/wealth, the sampling clock and their observable dynamics from the full FTN state; then predict this statistic without fitted inputs.",
            })
    report = {
        "status": "build_error" if failures or not checks else "missing_interpretation",
        "scope": "full-system",
        "summary": {"datasets": len(checks), "rows": len(rows), "ftn_predictions": 0,
                    "missing_interpretation": len(rows), "ftn_refutations": 0,
                    "data_failures": len(failures)},
        "rows": rows, "runs": runs, "failures": failures,
        "prior_model_comparison": {
            "provenance": "Fresh execution of the eight preserved FTE data checks; their assumed economic model is not an FTN derivation",
            "verdicts": dict(Counter(row["prior_model_verdict"] for row in rows)),
        },
        "data_hashes": {str(p.relative_to(root)): digest(p) for p in sorted(suite.glob("*/data/*")) if p.is_file()},
    }
    write(output / "economics.json", report)
    return {"status": report["status"], "summary": report["summary"],
            "report": str(output / "economics.json")}


def evaluate(root, build):
    output = build / "observations"
    results = {}
    for name, run in (("physics", physics), ("economics", economics)):
        try:
            results[name] = run(root, output)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            results[name] = {"status": "build_error", "summary": {"error": str(exc)}}
    return results
