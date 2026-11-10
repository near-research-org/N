"""Export the last complete run as a portable JSON/HTML report."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import html
import json
from pathlib import Path


def escape(value):
    return html.escape(str(value))


def model_calculation(item):
    calculation = item["calculation"]
    if "prediction_MeV" in calculation:
        result = f'{calculation["prediction_MeV"]:.6g} MeV'
    elif "prediction_GeV" in calculation:
        result = (f'{calculation["prediction_GeV"]:.6g} GeV; '
                  f'observed {calculation["measured_GeV"]:.6g} GeV')
    else:
        result = json.dumps(calculation.get("statistics", calculation), sort_keys=True)
    return (f'<strong>{escape(item["module"])}</strong>: {escape(result)}'
            f'<br>{escape(calculation.get("status", item["scope"]))}'
            f'<details><summary>Calculation and scope</summary><pre>{escape(json.dumps(calculation, indent=2))}</pre>'
            f'<p>{escape(item.get("missing_premise", ""))}</p></details>')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    report = json.loads((root / ".build/report.json").read_text())
    if not report.get("observations"):
        raise SystemExit("Run python3 check.py first; the last report does not include observations.")
    for domain, item in report["observations"].items():
        if "report" in item:
            item["details"] = json.loads(Path(item["report"]).read_text())
    report["exported_at_utc"] = datetime.now(timezone.utc).isoformat()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    counts = dict(Counter(t["status"] for t in report["targets"]))
    derivation_rows = []
    for record in report.get("derivations", {}).get("records", []):
        evidence = "\n".join(m.get("data", "") for m in record.get("information", []))
        evidence += "\n" + "\n".join(m.get("data", "") for m in record.get("errors", []))
        execution = record.get("evaluation_result")
        if execution:
            evidence += "\n" + execution["stdout"]
        details = f'<details><summary>Lean evidence</summary><pre>{escape(evidence.strip())}</pre></details>' if evidence.strip() else ""
        derivation_rows.append(f'<tr><td>{escape(record["module"])}</td><td>{escape(record["status"])}<br>{escape(record["role"])}</td>'
                               f'<td>{escape(record.get("description", ""))}{details}</td>'
                               f'<td>{escape(record.get("missing_premise", record.get("frontier", "")))}</td></tr>')
    math_rows = []
    for target in report["targets"]:
        errors = "\n\n".join(e["data"] for e in target.get("errors", []))
        details = f"<details><summary>Lean's remaining goal</summary><pre>{escape(errors)}</pre></details>" if errors else ""
        links = " ".join(f'<a href="{escape(s)}">Source</a>' for s in target.get("sources", []) if s.startswith("https://"))
        math_rows.append(f'<tr><td><strong>{escape(target["name"])}</strong><br>{links}</td>'
                         f'<td>{escape(target["status"])}</td><td>{escape(target["frontier"])}{details}</td>'
                         f'<td>{escape(target["ftn_connection"])}</td></tr>')
    empirical = []
    for domain, item in report["observations"].items():
        data = item.get("details", {})
        rows = []
        for row in data.get("rows", []):
            if domain == "physics":
                obs = row["observation"]
                value = f'{obs.get("value")} {obs.get("units", "")}'
                source = obs.get("source") or {}
                value += f' — {source.get("citation", "")}'
                calculations = "<hr>".join(model_calculation(m) for m in row.get("live_lean_model_calculations", []))
                if not calculations:
                    calculations = "No live Lean numerical value for this catalogue row yet."
            else:
                value = row["observed_statistic_and_prior_comparison"]
                calculations = f'Lean data calculation; prior-model verdict: {escape(row["prior_model_verdict"])}'
            rows.append(f'<tr class="observation"><td>{escape(row["quantity"])}</td><td>{escape(value)}</td>'
                        f'<td>{calculations}</td><td>{escape(row["status"])}</td><td>{escape(row["frontier"])}</td></tr>')
        empirical.append(f'<h2>{escape(domain.title())}</h2><p>{escape(item["summary"])}</p>'
                         '<table><thead><tr><th>Observation</th><th>Data</th><th>Live conditional calculation</th><th>FTN status</th><th>Missing derivation</th></tr></thead>'
                         f'<tbody>{"".join(rows)}</tbody></table>')
        unmatched = [m for m in data.get("live_model_calculations", [])
                     if m["calculation"].get("id") not in {r["id"] for r in data.get("rows", [])}]
        if unmatched:
            calculations = "".join(f'<tr class="observation"><td>{escape(m["calculation"].get("id", m["module"]))}</td>'
                                   f'<td>{model_calculation(m)}</td></tr>' for m in unmatched)
            empirical.append('<h3>Additional live conditional calculations</h3>'
                             '<p>These use the preserved model equations and stated inputs. They are not additional independent observations.</p>'
                             '<table><thead><tr><th>Calculation</th><th>Result and scope</th></tr></thead>'
                             f'<tbody>{calculations}</tbody></table>')
    document = f'''<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>FTN benchmark report</title><style>
body{{font:16px/1.5 system-ui,sans-serif;max-width:1500px;margin:32px auto;padding:0 24px;color:#162029;background:#fafafa}}
h1,h2{{line-height:1.2}} table{{border-collapse:collapse;width:100%;background:white;margin:20px 0 48px}}
th,td{{text-align:left;vertical-align:top;border-bottom:1px solid #dbe0e4;padding:12px}}th{{background:#eaf0f4}}
td:first-child{{width:22%}}pre{{white-space:pre-wrap;font-size:13px}}a{{color:#135ea8}}input{{padding:10px;min-width:300px}}
.note{{border-left:4px solid #cc913b;padding:14px 20px;background:#fff7e8}}
</style><h1>FTN benchmark report</h1><p>Exported {escape(report["exported_at_utc"])}</p>
<p><strong>Mathematical target statuses:</strong> {escape(counts)}</p>
<p class="note">Open proofs are not proofs that an inference rule must change. Missing interpretation means FTN has no derived prediction for that observation; it does not mean the observation refutes FTN. Successful compilation does not by itself certify an informal problem's formalization.</p>
<h2>Next useful questions</h2><p>For RH, control the signed correlation sum Σ F(n−1)s(n) of the actual birth-generated sequence. The unchanged rule now has a proved sublinear force estimate F(n)=o(n). The required square-root-scale estimate remains open; sublinear growth alone does not imply it.</p>
<p>The complete analytic bridge from signed phase-correlation bounds to Dirichlet GRH is proved. In physics, current FTN clocks give cos² as a two-channel energy fraction, but the observed detector counts and interaction dynamics remain unconnected. Economics exposes bank-dependent work and a concrete timeout-cache policy failure. These are distinct obligations. Any proposed change to the theory must be inside Isomorphism and preserve its arithmetic projection.</p>
<h2>Independent mathematical targets</h2><table><thead><tr><th>Target</th><th>Status</th><th>Remaining work</th><th>Connection to FTN</th></tr></thead><tbody>{"".join(math_rows)}</tbody></table>
<h2>Proof progress and live Lean calculations</h2><p>Derived entries include proved mathematical consequences and diagnostics. Conditional-model entries establish mathematics of the stated model; their physical or economic identification is not silently assumed.</p><table><thead><tr><th>Module</th><th>Status and scope</th><th>Progress</th><th>Remaining premise</th></tr></thead><tbody>{"".join(derivation_rows)}</tbody></table>
<h2>Observations</h2><p>Live Lean calculations are displayed beside the data where their catalogue identifiers match. Their model choices and fitted or unfitted inputs remain explicit. Frozen prior-model comparisons are separately preserved in JSON. The 117 exploratory ToE snapshot rows overlap the physics catalogue and are not counted as additional independent observations.</p>
<label>Filter observations <input id="filter" type="search" placeholder="quark, mass, wealth…"></label>
{"".join(empirical)}<p><a href="report.json">Complete machine-readable report</a></p>
<script>document.querySelector('#filter').addEventListener('input', e => {{ const q=e.target.value.toLowerCase(); document.querySelectorAll('.observation').forEach(r=>r.hidden=!r.textContent.toLowerCase().includes(q)); }});</script></html>'''
    (args.output / "index.html").write_text(document)
    print(args.output / "index.html")


if __name__ == "__main__":
    main()
