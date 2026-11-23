#!/usr/bin/env python3
"""Score the shared observation catalogue and write a standalone, offline report."""
import argparse
from collections import Counter
import hashlib
import html
import json
import os
from pathlib import Path
import subprocess
import sys

from scoring import ValidationError, load_catalogue, read_json, score, VERDICTS
from likelihoods import load_likelihood_result, compare_likelihoods
from input_census import build_input_census
from composition import compose_statistics, compare_compositions

HERE = Path(__file__).resolve().parent


def esc(value):
    return html.escape(str(value), quote=True)


def numeric(value):
    return '—' if value is None else f'{value:.15g}'


def statistic(value):
    return '—' if value is None else f'{value:.6f}'


def measurement(obj):
    value, error = obj.get('value'), obj.get('uncertainty')
    if value is None:
        return '—'
    prefix = {'upper_limit': '< ', 'lower_limit': '> '}.get(obj.get('kind'), '')
    result = prefix + str(obj.get('reported_value') or numeric(value))
    if isinstance(error, dict):
        result += f" +{numeric(error['plus'])}/−{numeric(error['minus'])}"
    elif error is not None:
        result += f' ± {numeric(error)}'
    elif obj.get('reported_interval'):
        interval = obj['reported_interval']
        result += f" [{numeric(interval['minimum'])}, {numeric(interval['maximum'])}] ({interval['kind']}; SD unavailable)"
    elif obj.get('reported_uncertainty'):
        quoted = obj['reported_uncertainty']
        result += f" +{numeric(quoted['plus'])}/−{numeric(quoted['minus'])} ({quoted['kind']}; SD unavailable)"
    elif obj.get('statistical') is not None:
        result += f" ± {numeric(obj['statistical'])} (statistical only)"
    elif not prefix:
        result += ' (uncertainty unknown)'
    if prefix and obj.get('confidence_level') is not None:
        result += f" ({obj['confidence_level']:.0%} confidence)"
    return result


def citation(source):
    if not source:
        return ''
    return f'<a href="{esc(source["url"])}" rel="noreferrer">{esc(source["citation"])} ({esc(source["year"])})</a>'


def prediction_cell(row):
    pred = row['prediction']
    verdict = row['verdict']
    cl = verdict.replace(' ', '-')
    pull = '' if row['pull'] is None else f'<span class="pull">pull {row["pull"]:+.3f}σ</span>'
    detail = [row['reason'], row.get('chi2_exclusion', ''), pred.get('note', ''), *row.get('warnings', [])]
    explanation = ' '.join(str(x) for x in detail if x)
    return (f'<span class="verdict {cl}">{esc(verdict)}</span><strong>{esc(measurement(pred))}</strong>{pull}'
            f'<details><summary>Basis and limitations</summary><p>{esc(explanation)}</p>{citation(pred.get("source"))}</details>')


def render(report):
    entries = report['catalogue']['entries']
    ref = {row['id']: row for row in report['reference']['rows']}
    theory = {row['id']: row for row in report['theory']['rows']} if report['theory'] else None
    cards = []
    for name, result in [('Reference', report['reference']), ('Theory', report['theory'])]:
        if result is None:
            census = report.get('theory_likelihood_input_census')
            detail = ''
            if census:
                roles = ' · '.join(f'{count} {role}' for role, count in census['category_counts'].items())
                detail = f'<p>Likelihood point inventory: {esc(roles)}. These are declared coordinates, not an independent parameter count.</p>'
            cards.append(f'<article><h2>Theory</h2><p>No predictions file supplied.</p>{detail}</article>')
            continue
        s = result['summary']
        counts = ' · '.join(f'{s["verdicts"][v]} {v}' for v in VERDICTS)
        census = result.get('input_census')
        census_html = ''
        if census:
            roles = ' · '.join(f'{count} {role}' for role, count in census['category_counts'].items())
            tally = census['source_parameter_tally']
            counted = (f"{tally['known_declared_coefficients']} source coefficients across "
                       f"{len(tally['known_count_input_ids'])} counted input labels; "
                       f"{len(tally['unknown_count_input_ids'])} labels have unknown multiplicity. "
                       'This partial tally is not an independent parameter dimension.')
            warning_text = ' '.join(item['message'] for item in census['warnings'])
            census_html = (f'<details><summary>Input inventory and dependencies</summary><p>{esc(roles)} '
                           f'(including declared likelihood coordinates).</p><p>{esc(counted)}</p><p>{esc(warning_text)}</p></details>')
        cards.append(f'<article><h2>{name}</h2><p class="big">{s["derived"]}/{s["entries"]} derived <small>({s["coverage"]:.1%})</small></p>'
                     f'<p>{s["input_count"]} declared inputs/dependencies · {s["input_entries"]} fitted rows</p>'
                     f'<p>Gaussian χ² {statistic(s["chi2"])} from {s["scored_entries"]} rows; {s["excluded_entries"]} excluded</p>'
                     f'<p>Selected-data −2 ln L: {statistic(s.get("selected_data_minus2_loglike"))}</p>'
                     f'<p class="muted">{esc(counts)}</p>{census_html}</article>')
    body = []
    area_names = set(report['reference']['areas']) | (set(report['theory']['areas']) if report['theory'] else set())
    direct = report.get('direct_observations')
    sections = [('Observations', entries)] if direct else [
        (area, [entry for entry in entries if entry['area'] == area]) for area in sorted(area_names)
    ]
    for area, section_entries in sections:
        rows = []
        for number, e in enumerate(section_entries, start=1):
            r, t = ref[e['id']], theory[e['id']] if theory else None
            metadata = ' '.join([e.get('setup', ''), e.get('note', ''), f"Correlated with: {', '.join(e['correlated_with'])}." if e['correlated_with'] else '',
                                 f"Joint likelihood: {e['likelihood_group']}." if e.get('likelihood_group') else ''])
            verdicts = r['verdict'] + ('|' + t['verdict'] if t else '')
            units_label = '' if e['units'] == '1' else ' ' + e['units']
            title = f'{number}. {e["quantity"]}' if direct else e['quantity']
            rows.append(f'<tr data-verdicts="{esc(verdicts)}"><td><strong>{esc(title)}</strong><code>{esc(e["id"])}</code><small>Part {esc(e["part"])} · {esc(e["tests"])}</small></td>'
                        f'<td><strong>{esc(measurement(e))}{esc(units_label)}</strong><details><summary>Source and assumptions</summary>{citation(e["source"])}<p>{esc(metadata)}</p></details></td>'
                        f'<td>{prediction_cell(r)}</td><td>{prediction_cell(t) if t else "<span class=open>Not supplied</span>"}</td></tr>')
        area_summaries = []
        for name, result in [('Reference', report['reference']), ('Theory', report['theory'])]:
            if result and not direct:
                a = result['areas'].get(area, {'chi2': None, 'scored_entries': 0, 'entries': 0})
                area_summaries.append(f'{name}: Gaussian χ² {statistic(a["chi2"])} from {a["scored_entries"]}/{a["entries"]} rows; selected-data −2 ln L {statistic(a.get("selected_data_minus2_loglike"))}')
        body.append(f'<section class="area"><h2>{esc(area)}</h2><p class="muted">{esc(" · ".join(area_summaries))}</p><div class="scroll"><table><thead><tr><th>Observation</th><th>Measured</th><th>Reference</th><th>Theory</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div></section>')
    parts = Counter(e['part'] for e in entries)
    parts_text = ', '.join(f'{k}: {v}' for k, v in sorted(parts.items()))
    comparison = report.get('likelihood_comparison', {})
    likelihood_html = ''
    if comparison.get('components'):
        likelihood_rows = ''.join(
            f'<tr><td>{esc(row["name"])}</td><td>{statistic(row["reference_minus2_loglike"])}</td>'
            f'<td>{statistic(row["theory_minus2_loglike"])}</td><td>{statistic(row["delta_minus2_loglike"])}</td></tr>'
            for row in comparison['components'])
        conditioning = ''.join(
            f'<p>{name}: {esc(result.get("conditioning", "Supplied evaluated point."))}</p>'
            for name, result in [('Reference', report.get('reference_likelihood_evaluation')),
                                 ('Theory', report.get('theory_likelihood_evaluation'))] if result)
        reasons = ' '.join(comparison['reasons']) or 'Data, likelihood code, runtime versions and resolved settings match.'
        likelihood_html = (f'<section class="area"><h2>Joint cosmology likelihood comparison</h2>{conditioning}'
                           f'<p>{esc(reasons)}</p><p>Joint −2 ln L: reference {statistic(comparison["reference_joint_minus2_loglike"])}, '
                           f'theory {statistic(comparison["theory_joint_minus2_loglike"])}; '
                           f'Δ (theory − reference) {statistic(comparison["delta_joint_minus2_loglike"])}.</p>'
                           f'<div class="scroll"><table><thead><tr><th>Likelihood</th><th>Reference −2 ln L</th><th>Theory −2 ln L</th><th>Δ −2 ln L</th></tr></thead><tbody>{likelihood_rows}</tbody></table></div>'
                           f'<p class="muted">{esc(" ".join(comparison["limitations"]))}</p></section>')
    composed = report.get('composed_likelihoods')
    if composed:
        rows = []
        for name in ('reference', 'theory'):
            item = composed[name]
            rows.append(f'<tr><td>{name.title()}</td><td>{statistic(item["total_minus2_loglike"])}</td>'
                        f'<td>{item.get("included_scalar_entries", 0)} scalar observations + {item.get("native_likelihood_components", 0)} native likelihoods</td>'
                        f'<td>{esc(" ".join(item["reasons"]))}</td></tr>')
        policy = report.get('composition_policy') or {}
        assumptions = ' '.join(policy.get('assumptions', []))
        delta = composed['comparison']
        likelihood_html += (f'<section class="area"><h2>Likelihood-aware areas and total</h2>'
            f'<p>Selected-data total combines the reviewed disjoint observations, including Gaussian density normalization. Overlapping scalar summaries are excluded.</p>'
            f'<div class="scroll"><table><thead><tr><th>Model</th><th>Total −2 ln L</th><th>Included scope</th><th>Unavailable reason</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>'
            f'<p>Matched total Δ (theory − reference): {statistic(delta["delta_minus2_loglike"])}. {esc(" ".join(delta["reasons"]))}</p>'
            f'<details><summary>Composition policy and assumptions</summary><p>{esc(policy.get("id", "No policy supplied"))}</p><p>{esc(assumptions)}</p>'
            f'<p>{esc(" ".join(composed["reference"]["limitations"]))}</p></details></section>')
    return '''<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>N physics checker</title><style>
:root{color-scheme:light dark;--paper:#eef2f3;--sheet:#f8fafa;--ink:#13232c;--soft:#50626c;--hair:#cfd9dc;--pass:#1d7357;--input:#2c76a8;--partial:#946300;--fail:#b8402b}
@media(prefers-color-scheme:dark){:root{--paper:#0f1b21;--sheet:#15242b;--ink:#e3ebee;--soft:#a4b6bf;--hair:#2b3d46;--pass:#45b78e;--input:#5aa6d9;--partial:#dda43f;--fail:#e2705a}}
*{box-sizing:border-box}body{background:var(--paper);color:var(--ink);font:17px/1.5 Georgia,serif;margin:0}main{max-width:1400px;margin:auto;padding:40px 24px 80px}h1{font-size:48px;line-height:1.1;margin:0 0 16px}h2{font-size:25px;margin:0 0 8px}p{margin:8px 0}.lede{max-width:85ch;color:var(--soft)}.cards{display:grid;grid-template-columns:1fr 1fr;gap:24px;margin:32px 0}article{background:var(--sheet);border:1px solid var(--hair);padding:22px}.big{font-size:28px}.big small{font-size:17px}.muted,small{color:var(--soft)}.controls{display:flex;flex-wrap:wrap;gap:16px;align-items:center;margin:28px 0}input,select{font:inherit;padding:8px;border:1px solid var(--hair);background:var(--sheet);color:var(--ink)}input{min-width:260px}.area{margin-top:40px}.scroll{overflow-x:auto}table{border-collapse:collapse;width:100%;min-width:1000px;font:14px/1.45 Arial,sans-serif}th,td{text-align:left;vertical-align:top;padding:12px 14px 12px 0;border-bottom:1px solid var(--hair);width:25%}th{color:var(--soft);border-bottom:2px solid var(--ink)}td strong,td small,td code,td .pull{display:block}code{font-size:11px;overflow-wrap:anywhere;color:var(--soft);margin:6px 0}strong{font-weight:600}details{margin-top:10px}details p{max-width:45ch}summary{cursor:pointer;color:var(--soft)}a{color:var(--input)}.verdict{display:block;font-size:12px;font-weight:700;text-transform:uppercase;margin-bottom:6px}.pass{color:var(--pass)}.pass-with-input{color:var(--input)}.partial{color:var(--partial)}.fail{color:var(--fail)}.open{color:var(--soft)}footer{margin-top:45px;color:var(--soft);font-size:14px}button{font:inherit}tr[hidden]{display:none}@media(max-width:700px){main{padding:24px 16px}.cards{grid-template-columns:1fr}h1{font-size:36px}}
</style><main><header><h1>N physics checker</h1><p class="lede">Measurements, a reference, and a theory on the same catalogue. Fitted inputs are disclosed. Missing predictions and unavailable joint likelihoods stay visible.</p></header>''' + f'''
<p>{len(entries)} observations ({parts_text}). Source snapshots and hashes are recorded in <a href="report.json">report.json</a>.</p>
<div class="cards">{''.join(cards)}</div>
<p class="lede">χ² includes only the available independent or joint Gaussian components. It is not a full-catalogue goodness of fit. Zero included rows means unavailable, not a perfect score. Coverage counts declared derived predictions, including incomplete uncertainty estimates; inputs count declared distinct dependencies, not a definitive theory parameter census.</p>
<p class="lede">Pass: |pull| ≤ 2σ. Partial: 2–5σ, missing uncertainty, or a bound without its likelihood. Fail: &gt;5σ. These are declared scoring conventions, not proof of a theory. Correlated marginal pulls are diagnostic. Published limits never become Gaussian detections.</p>
{likelihood_html}
<div class="controls"><label>Find <input id="search" type="search" placeholder="Quantity, ID, source…"></label><label>Verdict <select id="verdict"><option value="">All verdicts</option>{''.join(f'<option>{esc(v)}</option>' for v in VERDICTS)}</select></label><span id="visible" role="status"></span></div>
{''.join(body)}<footer>Reference: Standard Model + GR + flat six-parameter ΛCDM, with extensions and fitted inputs named in each row. An open reference row means that no quantitative calculation has been supplied here. It does not establish a failure of the reference theory.<br>Infrastructure and empirical comparisons; no N1 consistency proof or fresh-kernel verification is claimed.</footer></main>
<script>
const search=document.querySelector('#search'), verdict=document.querySelector('#verdict'), rows=[...document.querySelectorAll('tbody tr[data-verdicts]')];
function filter(){{let count=0;for(const row of rows){{const show=row.textContent.toLowerCase().includes(search.value.toLowerCase())&&(!verdict.value||row.dataset.verdicts.split('|').includes(verdict.value));row.hidden=!show;if(show)count++;}}document.querySelector('#visible').textContent=count+' observations shown';}}
search.addEventListener('input',filter);verdict.addEventListener('change',filter);filter();
</script></html>'''


def gaps(report):
    lines = ['# Checker gaps', '', 'Generated by `python3 n/experiments/physics/scorer/run.py`. IDs below are the prediction-file interface.', '',
             'The checker measures agreement; it does not decide which theory is right.', '']
    if report['theory'] is None:
        lines += ['No theory predictions were scored in this run. No theory scores are inferred from prose or the old suite.', '']
    else:
        s = report['theory']['summary']
        lines += [f"Theory coverage: {s['derived']}/{s['entries']} declared derived; {s['input_count']} declared distinct inputs/dependencies.", '']
    comparison = report.get('likelihood_comparison', {})
    if comparison.get('components'):
        lines += ['## Joint likelihood coverage', '',
                  'Likelihoods are separate from scalar pulls; shared observations are not counted twice.',
                  'A completed evaluation is not a fitted posterior or converged sampling result.', '',
                  '| Component | Reference | Theory |', '| --- | --- | --- |']
        for row in comparison['components']:
            name = row['name'].replace('|', '\\|').replace('\n', ' ')
            lines.append(f'| `{name}` | {row["reference_status"]} | {row["theory_status"]} |')
        lines += ['', *[reason.replace('\n', ' ') for reason in comparison['reasons']], '']
    if report.get('composed_likelihoods'):
        lines += ['## Likelihood-aware composition', '',
                  'The selected-data score includes only the explicitly reviewed disjoint data and normalized Gaussian components.', '']
        for name in ('reference', 'theory'):
            item = report['composed_likelihoods'][name]
            lines += [(f'{name.title()}: {item["status"]}. ' + ' '.join(item['reasons'])).rstrip(), '']
            lines += [f'- `{row["id"]}`: {row["reason"]}' for row in item['excluded_scalar_components']]
            lines.append('')
    entries = {e['id']: e for e in report['catalogue']['entries']}
    lines += ['## Input census', '',
              'Counts below describe declared labels, not independent parameter dimensions. See `INPUT-CENSUS.md`.', '']
    for title, result in [('Theory', report['theory']), ('Reference', report['reference'])]:
        if result and result.get('input_census'):
            census = result['input_census']
            roles = ', '.join(f'{count} {role}' for role, count in census['category_counts'].items())
            lines += [f'{title}: {roles}. Independent parameter count remains unverified.', '']
            lines += [f'- {w["message"]}' for w in census['warnings']]
            lines.append('')
    for title, result in [('Theory', report['theory']), ('Reference', report['reference'])]:
        lines += [f'## {title}', '', '| ID | Verdict | Gap |', '| --- | --- | --- |']
        for ident, e in entries.items():
            row = next((r for r in result['rows'] if r['id'] == ident), None) if result else None
            if row and row['verdict'] in ('pass', 'pass with input') and row['included_in_chi2']:
                continue
            verdict = row['verdict'] if row else 'open'
            text = (row.get('chi2_exclusion') or row['reason']) if row else 'No prediction supplied.'
            text = str(text).replace('|', '\\|').replace('\n', ' ')
            lines.append(f'| `{ident}` | {verdict} | {text} |')
        lines.append('')
    if report.get('direct_observations'):
        lines += ['Only the sourced experimental readings in the active suite enter this report.', '']
    else:
        lines += ['## Scientific coverage still open', '',
                  '- Parts A, B and C are populated; open reference calculations and incomplete theory predictions remain explicit above.',
                  '- CMB, BAO and supernova evidence uses native likelihoods and an explicit disjoint-data composition policy; no overlapping scalar summaries are silently added.',
                  '- The completed AWS run and costs are recorded under cosmology/reports. Future changes to shared N1 infrastructure require coordination; further runs must retain cost/runtime records.',
                  '', 'Status: sourced catalogue and scoring infrastructure; theory coverage and likelihood gaps are explicit.', '']
    return '\n'.join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    direct_path = HERE / 'observations.json'
    parser.add_argument('--catalogue', type=Path, default=direct_path)
    parser.add_argument('--predictions', type=Path, help='ID-keyed prediction JSON; the historical catalogue can replay the archived predictions')
    parser.add_argument('--reference-only', action='store_true')
    parser.add_argument('--likelihood-report', type=Path, help='Completed reference joint-likelihood evaluation; kept separate from catalogue totals')
    parser.add_argument('--theory-likelihood-report', type=Path, help='Completed theory joint-likelihood evaluation; delta requires a matching reference comparison contract')
    parser.add_argument('--composition-policy', type=Path, help='Reviewed policy for disjoint scalar and full-likelihood data; defaults to the built-in policy only for the built-in catalogue')
    parser.add_argument('--recompute-cosmology', action='store_true', help='Install/verify pinned data and evaluate the six joint cosmology likelihoods with uv')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--gaps', type=Path)
    args = parser.parse_args(argv)
    try:
        historical = args.catalogue.resolve() == (HERE / 'catalogue').resolve()
        direct = args.catalogue.resolve() == direct_path
        active_output = HERE.parents[3] / '.build' / 'physics-observations'
        output = args.output or (active_output if direct else HERE / 'reports')
        gap_path = args.gaps or (output / 'gaps.md' if direct else HERE / 'GAPS.md')
        catalogue = load_catalogue(args.catalogue)
        reference = score(catalogue, {e['id']: e['reference'] for e in catalogue['entries']})
        pred_path = args.predictions
        default_predictions = Path(os.environ.get('TOE_REPO') or HERE.parent / 'ToE') / 'src' / 'predictions.json'
        if pred_path is None and historical and default_predictions.exists() and not args.reference_only:
            pred_path = default_predictions
        if args.reference_only and (args.predictions or args.theory_likelihood_report):
            raise ValidationError('--reference-only cannot be combined with --predictions or --theory-likelihood-report')
        predictions = read_json(pred_path) if pred_path and not args.reference_only else None
        theory = score(catalogue, predictions) if pred_path and not args.reference_only else None
        likelihood_path = args.likelihood_report
        if args.recompute_cosmology:
            if likelihood_path is not None:
                raise ValidationError('--recompute-cosmology cannot be combined with --likelihood-report')
            likelihood_output = HERE / 'work' / 'cosmology-evaluation'
            command = ['uv', 'run', '--project', str(HERE / 'cosmology'), '--locked',
                       'python', str(HERE / 'cosmology' / 'run.py'), '--install',
                       '--output', str(likelihood_output)]
            completed = subprocess.run(command, stdout=sys.stderr, stderr=sys.stderr)
            if completed.returncode:
                raise ValidationError(f'joint cosmology evaluation failed (exit {completed.returncode}); previous reports preserved')
            likelihood_path = likelihood_output / 'result.json'
        default_likelihood = HERE / 'cosmology' / 'reports' / 'reference.json'
        if likelihood_path is None and historical and default_likelihood.exists():
            likelihood_path = default_likelihood
        likelihood = load_likelihood_result(likelihood_path) if likelihood_path else None
        theory_likelihood = load_likelihood_result(args.theory_likelihood_report) if args.theory_likelihood_report else None
        comparison = compare_likelihoods(likelihood, theory_likelihood)
        policy_path = args.composition_policy
        if policy_path is None and historical:
            policy_path = HERE / 'cosmology' / 'composition.json'
        policy = read_json(policy_path) if policy_path else None
        reference_composed = compose_statistics(catalogue, reference, likelihood, policy)
        theory_composed = compose_statistics(catalogue, theory, theory_likelihood, policy)
        for result, composed in ((reference, reference_composed), (theory, theory_composed)):
            if result is not None:
                result['likelihood_statistics'] = composed
                result['summary']['selected_data_minus2_loglike'] = composed['total_minus2_loglike']
                result['summary']['selected_data_likelihood_status'] = composed['status']
                for area in composed['areas']:
                    result['areas'].setdefault(area, {'entries': 0, 'derived': 0, 'chi2': None,
                        'scored_entries': 0, 'verdicts': {}, 'native_likelihood_only': True})
                for area, data in result['areas'].items():
                    data['selected_data_minus2_loglike'] = composed['areas'].get(area, {}).get('minus2_loglike')
        reference['input_census'] = build_input_census(catalogue, likelihood_evaluation=likelihood)
        if theory is not None:
            theory['input_census'] = build_input_census(catalogue, predictions, theory_likelihood)
        files = sorted(args.catalogue.glob('*.json')) if args.catalogue.is_dir() else [args.catalogue]
        provenance = [{'file': p.name, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]
        if pred_path and not args.reference_only:
            provenance.append({'file': pred_path.name, 'sha256': hashlib.sha256(pred_path.read_bytes()).hexdigest()})
        if likelihood_path:
            provenance.append({'file': likelihood_path.name, 'sha256': hashlib.sha256(likelihood_path.read_bytes()).hexdigest()})
        if args.theory_likelihood_report:
            provenance.append({'file': args.theory_likelihood_report.name, 'role': 'theory_likelihood',
                               'sha256': hashlib.sha256(args.theory_likelihood_report.read_bytes()).hexdigest()})
        if policy_path:
            provenance.append({'file': policy_path.name, 'role': 'composition_policy',
                               'sha256': hashlib.sha256(policy_path.read_bytes()).hexdigest()})
        report = {'schema_version': 1, 'catalogue': catalogue, 'sources': provenance, 'direct_observations': direct,
                  'reference': reference, 'theory': theory,
                  'reference_likelihood_evaluation': likelihood,
                  'theory_likelihood_evaluation': theory_likelihood, 'likelihood_comparison': comparison,
                  'composition_policy': policy,
                  'composed_likelihoods': {'reference': reference_composed, 'theory': theory_composed,
                      'comparison': compare_compositions(reference_composed, theory_composed, comparison)},
                  'theory_likelihood_input_census': build_input_census(catalogue, {}, theory_likelihood) if theory_likelihood else None,
                  'method': {'pull': '(prediction - observation) / quadrature of uncertainty sides toward each other',
                             'thresholds_sigma': {'pass': 2, 'partial': 5},
                             'limitations': ['No p-value or fitted degrees of freedom is inferred.', 'Missing covariance/likelihood means excluded from aggregate chi-square.', 'Prediction and measurement errors are assumed independent unless the row is excluded.']}}
        # Render/serialize before touching existing reports; invalid inputs cannot replace them.
        encoded = json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False) + '\n'
        page, gap_text = render(report), gaps(report)
        output.mkdir(parents=True, exist_ok=True)
        gap_path.parent.mkdir(parents=True, exist_ok=True)
        (output / 'report.json').write_text(encoded, encoding='utf-8')
        (output / 'index.html').write_text(page, encoding='utf-8')
        gap_path.write_text(gap_text, encoding='utf-8')
        print(json.dumps({'catalogue_entries': len(catalogue['entries']), 'reference': reference['summary'],
                          'theory': theory['summary'] if theory else None, 'report': str(output / 'index.html')}, indent=2))
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f'checker: {error}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
