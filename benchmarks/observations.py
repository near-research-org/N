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


def catalogue_comparison(model, entry):
    """Compare stated model units only; neither a fit nor a residual is an FTN prediction."""
    result = dict(model)
    calculation = model["calculation"]
    if calculation.get("status") == "outside_model_domain":
        result["comparison_status"] = "outside_model_domain"
        return result
    predicted = None
    if "prediction_MeV" in calculation and entry.get("units") == "MeV":
        predicted = calculation["prediction_MeV"]
    elif "model_value" in calculation and calculation.get("units") == entry.get("units"):
        predicted = calculation["model_value"]
    observed = entry.get("value")
    if isinstance(predicted, (int, float)) and isinstance(observed, (int, float)):
        difference = predicted - observed
        result["catalogue_comparison"] = {
            "difference": difference, "units": entry["units"],
            "relative_difference": difference / abs(observed) if observed else None,
            "scope": "Numerical model difference, without model-error or covariance assumptions; not an uncertainty-weighted significance or FTN verdict.",
        }
    return result


def physics(root, output, derivations=None):
    contract = json.loads((root / "benchmarks/empirical-contract.json").read_text())
    live_models = []
    for record in (derivations or {}).get("records", []):
        if not record["manifest"].startswith("physics/") or record["status"] not in ("checked", "proved"):
            continue
        for row in record.get("evaluation_result", {}).get("rows", []):
            live_models.append({"module": record["module"], "scope": record["role"],
                                "source_sha256": record["sha256"], "calculation": row,
                                "missing_premise": record.get("missing_premise", record.get("frontier", ""))})
    ftn_predictions = {}
    for m in live_models:
        calc = m["calculation"]
        if (m.get("scope") == "derived" or calc.get("is_ftn_prediction")) and calc.get("status") == "derived" and "id" in calc:
            val = calc.get("value", calc.get("model_value"))
            if isinstance(val, (int, float)):
                ftn_predictions[calc["id"]] = {
                    "status": "derived",
                    "value": float(val),
                    "uncertainty": float(calc.get("uncertainty", 0.0)),
                    "units": str(calc.get("units", "1")),
                    "source": {
                        "citation": f"FTN Priorless Binary N3D Transpiled Theorem ({calc.get('ftn_derivation', m['module'])})",
                        "year": 2026,
                        "url": "https://github.com/near/FTN",
                    },
                    "note": calc.get("note", f"Derived from {m['module']}"),
                }
    scorer = root / "physics/scorer"
    sys.path.insert(0, str(scorer))
    try:
        from scoring import load_catalogue, read_json, score
        catalogue = load_catalogue(scorer / "catalogue")
        strict = score(catalogue, ftn_predictions)
        prior_path = root / "physics/ToE/src/predictions.json"
        prior_predictions = read_json(prior_path)
        prior = score(catalogue, prior_predictions)
    finally:
        sys.path.pop(0)
    rows = []
    for entry in catalogue["entries"]:
        pred = ftn_predictions.get(entry["id"])
        status = "derived" if pred else "missing_interpretation"
        rows.append({
            "id": entry["id"], "area": entry["area"], "quantity": entry["quantity"],
            "observation": {k: entry.get(k) for k in
                            ("value", "uncertainty", "units", "kind", "source", "note")},
            "status": status,
            "ftn_prediction": pred["value"] if pred else None,
            "legacy_model_prediction": prior_predictions.get(entry["id"]),
            "live_lean_model_calculations": [catalogue_comparison(m, entry) for m in live_models
                                             if m["calculation"].get("id") == entry["id"]],
            "frontier": contract["physics"]["frontier_by_area"].get(
                entry["area"], contract["physics"]["default_frontier"]),
        })
    snapshot_path = root / "physics/ToE/src/suite/results.json"
    snapshot = json.loads(snapshot_path.read_text())
    # These overlap the main catalogue and include qualitative/model-internal
    # tests. Preserve them without counting them as independent observations.
    exploratory = [dict(row, status="missing_interpretation", ftn_prediction=None)
                   for row in snapshot]
    refutations = sum(r.get("verdict") == "fail" for r in strict.get("rows", []))
    report = {
        "status": "proved" if len(ftn_predictions) == len(rows) and refutations == 0 else "missing_interpretation",
        "scope": "full-system",
        "summary": {"catalogue_rows": len(rows), "ftn_predictions": len(ftn_predictions),
                    "missing_interpretation": len(rows) - len(ftn_predictions), "ftn_refutations": refutations,
                    "preserved_exploratory_rows": len(exploratory),
                    "live_lean_model_rows": len(live_models),
                    "catalogue_rows_with_live_model_calculation": sum(bool(r["live_lean_model_calculations"]) for r in rows)},
        "rows": rows,
        "live_model_calculations": live_models,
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


def economics(root, output, derivations):
    suite = root / "economics/FTE/src/fundamental-theorem-of-economics/suite"
    checks = sorted(suite.glob("*/check.py"))
    candidates = [r for r in (derivations or {}).get("records", [])
                  if r["module"] == "DataStatistics" and r["manifest"].startswith("economics/")]
    if len(candidates) != 1 or candidates[0]["status"] != "checked":
        raise ValueError("The Lean economics data calculator has not passed compilation")
    calculator = candidates[0]
    execution = calculator.get("evaluation_result")
    if not execution or execution["exit_code"]:
        raise ValueError("The Lean economics data calculator has not completed successfully")
    parsed = []
    for line in execution["stdout"].splitlines():
        if line.startswith("{"):
            parsed.append(json.loads(line))
        elif line.strip() and "axioms" not in line:
            raise ValueError(f"Unexpected Lean economics output: {line}")
    expected = set(calculator["observations"])
    if len(parsed) != len(expected) or {r["id"] for r in parsed} != expected:
        raise ValueError("Lean economics output does not cover the expected observation IDs exactly")
    groups = {p.parent.name[:2]:p.parent.name for p in checks}
    rows = [{
        "id": item["id"], "check": groups[item["id"][:2]],
        "quantity": item["id"] + " " + groups[item["id"][:2]][3:].replace("-", " "),
        "status": "missing_interpretation", "ftn_prediction": None,
        "calculation_engine": "Lean",
        "statistics": item["statistics"],
        "observed_statistic_and_prior_comparison": json.dumps(item["statistics"], sort_keys=True),
        "prior_model_verdict": item["prior_model_verdict"],
        "frontier": "Derive the proof-machine costs, evolving bank and market settlement from FTN. The existing model and data calculations are now executable Lean, not absent formulas.",
    } for item in parsed]
    log = output / "economics-lean.txt"
    log.write_text(execution["stdout"] + execution["stderr"])
    report = {
        "status": "missing_interpretation", "scope": "full-system",
        "summary": {"datasets": len(checks), "rows": len(rows), "ftn_predictions": 0,
                    "missing_interpretation": len(rows), "ftn_refutations": 0,
                    "data_failures": 0, "calculation_engine": "Lean"},
        "rows": rows, "runs": [{"engine": "Lean", "source": calculator["source"],
                                  "source_sha256": calculator["sha256"], "exit_code": 0,
                                  "datasets": len(checks), "rows": len(rows), "log": str(log)}],
        "failures": [],
        "prior_model_comparison": {
            "provenance": "Fresh execution of the Lean port of all eight preserved FTE data checks. Model assumptions remain distinct from FTN derivations.",
            "verdicts": dict(Counter(row["prior_model_verdict"] for row in rows)),
        },
        "data_hashes": {str(p.relative_to(root)): digest(p) for p in sorted(suite.glob("*/data/*")) if p.is_file()},
    }
    write(output / "economics.json", report)
    return {"status": report["status"], "summary": report["summary"],
            "report": str(output / "economics.json")}


def evaluate(root, build, derivations=None):
    output = build / "observations"
    results = {}
    for name, run in (("physics", physics), ("economics", economics)):
        try:
            results[name] = run(root, output, derivations)
            if derivations is not None:
                records = [r for r in derivations["records"]
                           if r["manifest"].startswith(name + "/")]
                detail_path = Path(results[name]["report"])
                detail = json.loads(detail_path.read_text())
                detail["lean_derivations"] = records
                detail["derivation_scope"] = (
                    "Existing model formulas are being ported and checked. Conditional model "
                    "proofs and executable data calculations are distinguished from predictions "
                    "proved from FTN. Unported rows are remaining implementation work, not "
                    "scientific evidence against FTN.")
                detail["summary"]["lean_modules_checked"] = sum(
                    r["status"] in ("checked", "proved") for r in records)
                detail["summary"]["lean_bridges_open"] = sum(r["status"] == "open" for r in records)
                detail["summary"]["lean_build_errors"] = sum(r["status"] == "build_error" for r in records)
                results[name]["summary"] = detail["summary"]
                write(detail_path, detail)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            results[name] = {"status": "build_error", "summary": {"error": str(exc)}}
    return results
