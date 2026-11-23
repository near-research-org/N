"""Round 024 summary: condition table, qreel capture, variance vs 023 planned birth order, sequencing test."""
import json, glob, os, statistics as st, re
N = '/Users/pedroantoniovillanuevajuarez/Developer/Near/N'
R = os.path.join(N, 'loop/rounds/024-market')
runs = {}
for f in glob.glob(os.path.join(R, 'run024_*.json')):
    for x in json.load(open(f))['results']: runs[x['cond']] = x
logs = {os.path.basename(f)[:-5]: json.load(open(f)) for f in glob.glob(os.path.join(R, 'logs', '*.json')) if not f.endswith('_spec.json')}
def row(c):
    d, x = logs[c], runs[c]
    L = d['log']
    real = sum(1 for l in L if not l['ok'] and l['dt'] >= 1.9)          # search-timer failures (~2 s)
    cens = sum(1 for l in L if not l['ok'] and l['dt'] < 1.9)            # attempts cut by the prover's dying budget
    deep = d['by_family']['qreel'] + d['by_family']['times']
    return {'cond': c, 'wealth': d['wealth'], 'by_family': d['by_family'], 'qreel_of_19': d['by_family']['qreel'],
            'deep_qreel_plus_times_of_44': deep, 'fails': d['fails'], 'fails_search': real, 'fails_budget_cut': cens,
            'attempts': d['attempts'], 'spent_s': d['spent_total'], 'stranded_s': round(sum(l.get('stranded', 0) for l in d['lives']), 2),
            'wall_s': d['wall_s'], 'bank_reload': x['bank_reload']}
def group(prefix, tag):
    cs = sorted(c for c in logs if re.fullmatch(prefix + r'_s\d+' + tag, c))
    ws = [logs[c]['wealth'] for c in cs]
    return {'conds': cs, 'wealth': ws, 'mean': round(st.mean(ws), 2), 'sd': round(st.stdev(ws), 2) if len(ws) > 1 else 0,
            'range': max(ws) - min(ws), 'qreel': [logs[c]['by_family']['qreel'] for c in cs]}
out = {'B_s': 90, 'cap_s': 8, 'population': 92,
       'r023_reference': {'mono_length': 70, 'het8_shared_planned_birth_order': {'wealth': [72, 57, 75], 'mean': 68, 'sd': round(st.stdev([72, 57, 75]), 2), 'range': 18}},
       'table': {c: row(c) for c in sorted(logs)}}
for tag, name in (('', 'v1_offbyone_oracle'), ('_v2', 'v2_fixed_oracle')):
    out[name] = {g: group(g, tag) for g in ('mono_learned', 'market_het8', 'marketpool_het8')}
json.dump(out, open(os.path.join(R, 'round024_summary.json'), 'w'), indent=1)
for c, r in out['table'].items():
    print(f"{c:28s} W={r['wealth']:3d} q={r['qreel_of_19']:2d} deep={r['deep_qreel_plus_times_of_44']:2d} fails={r['fails']:2d} "
          f"(search {r['fails_search']}, cut {r['fails_budget_cut']}) spent={r['spent_s']} strand={r['stranded_s']} reload={r['bank_reload']['theorems']}")
for k in ('v1_offbyone_oracle', 'v2_fixed_oracle'): print(k, json.dumps(out[k]))
