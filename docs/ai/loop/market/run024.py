"""Round 024: the market round. Orchestrates market024.py lives, writes scratch banks, reloads them through the kernel."""
import os, sys, json, subprocess, time
from concurrent.futures import ThreadPoolExecutor
SP = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, SP)
from gen023 import pop, write
N = '/Users/pedroantoniovillanuevajuarez/Developer/Near/N'
R = os.path.join(N, 'loop/rounds/024-market'); LIB = os.path.join(R, 'banks')
B = 90.0
POP = pop(tick=(3, 30), qreel=(2, 20), plus=(1, 20), times=(2, 6))
CD = os.path.join(R, 'candidates', 'pop'); os.makedirs(CD, exist_ok=True); os.makedirs(os.path.join(R, 'logs'), exist_ok=True)
write(os.path.join(CD, 'pop024.n'), 'pop024', 'near nat_thm', POP, f'Round 024 population ({len(POP)} targets): tick 3-30, qreel q2-q20, plus 1-20, times 2..6x2..6')
SHALLOW = [f'times.{a}x{b}' for a in (2, 3) for b in (2, 3)]
DEEP = ['qreel', 'times']
def het8(b):
    return [dict(name='spec.tick', families=['tick'], budget=b), dict(name='spec.qreel', families=['qreel'], budget=b),
            dict(name='spec.plus', families=['plus'], budget=b), dict(name='spec.times', families=['times'], budget=b),
            dict(name='rand.plus', families=['plus'], budget=b, style='random'),
            dict(name='rand.times', families=['times'], budget=b, style='random'),
            dict(name='gen.frontier', families='all', budget=b, handicap=1.2),
            dict(name='gen.random', families='all', budget=b, handicap=1.2, style='random')]
def jobs():
    J = [dict(cond='mono_length', seed=0, mode='sequential', provers=[dict(name='mono', families='all', budget=B, policy='length')])]
    for s in (1, 2, 3):
        J.append(dict(cond=f'mono_learned_s{s}', seed=s, mode='sequential', provers=[dict(name='mono', families='all', budget=B, policy='learned')]))
    for s in (1, 2, 3, 4, 5):
        J.append(dict(cond=f'market_het8_s{s}', seed=s, mode='market', provers=het8(B / 8)))
    for s in (1, 2, 3):
        J.append(dict(cond=f'marketpool_het8_s{s}', seed=s, mode='market', pool=True, provers=het8(B / 8)))
    for p2 in ('length', 'learned'):
        # ANCESTOR: life 1 banks the upstream ladder (ticks), then leaves (plus) if budget remains; life 2 the deep family.
        J.append(dict(cond=f'seq_ancestor_p2{p2}', seed=0, mode='sequential', provers=[
            dict(name='anc.first', families=['tick', 'plus'], budget=B / 2, policy='length', order='tick_first'),
            dict(name='anc.deep', families=DEEP, budget=B / 2, policy=p2)]))
        # LEAF: life 1 takes immediately-provable leaves with no descendants (plus + shallow times); life 2 the deep family cold.
        J.append(dict(cond=f'seq_leaf_p2{p2}', seed=0, mode='sequential', provers=[
            dict(name='leaf.first', families=['plus', 'times'], only_times=SHALLOW, budget=B / 2, policy='length'),
            dict(name='leaf.deep', families=DEEP, budget=B / 2, policy=p2)]))
    V = os.environ.get('TAG024', '')
    for j in J: j['cond'] += V
    return J
def run(spec):
    cond = spec['cond']; specf = os.path.join(R, 'logs', cond + '_spec.json'); out = os.path.join(R, 'logs', cond + '.json')
    json.dump(spec, open(specf, 'w'), indent=1)
    r = subprocess.run([sys.executable, '-B', os.path.join(SP, 'market024.py'), CD, 'pop024', specf, out],
                       capture_output=True, text=True, cwd=SP)
    if r.returncode: raise RuntimeError(cond + r.stderr[-2000:])
    print(r.stdout.strip(), flush=True)
    d = json.load(open(out))
    bankmod = f'bank024_{cond}'
    with open(os.path.join(LIB, bankmod + '.n'), 'w') as f:
        f.write(f'-- Scratch bank for round 024 condition {cond}. Not part of the curated library; delete freely.\n'
                f'-- Kernel-checked proofs in settlement order (each cites only earlier receipts).\nmodule {bankmod}\nuses near nat_thm\n')
        for n in d['proved_order']: f.write('\n'.join(d['proved'][n]) + '\n')
    return d
def verify(cond):
    """Reload the bank in a fresh World: every theorem goes through kernel.check_theorem again."""
    code = ("import sys; sys.path.insert(0, %r); sys.path.insert(0, %r)\n"
            "from n import World\nw = World(quiet=True, roots=[%r]); m = %r; w.load(m)\n"
            "print(sum(1 for r in w.rules.values() if r.layer == 'theorem' and r.source == m))") % (
        os.path.join(N, 'n/lang'), os.path.join(N, 'n/lang/tactics'), LIB, f'bank024_{cond}')
    t0 = time.time(); r = subprocess.run([sys.executable, '-B', '-c', code], capture_output=True, text=True)
    return {'ok': r.returncode == 0, 'theorems': int(r.stdout.strip()) if r.returncode == 0 else None,
            'err': r.stderr[-500:] if r.returncode else '', 'reload_s': round(time.time() - t0, 2)}
if __name__ == '__main__':
    only = sys.argv[1:]
    J = [j for j in jobs() if not only or any(j['cond'].startswith(o) for o in only)]
    t0 = time.time()
    with ThreadPoolExecutor(3) as ex: res = list(ex.map(run, J))
    for d in res: d['bank_reload'] = verify(d['cond'])
    summary = [{k: v for k, v in d.items() if k not in ('log', 'proved', 'proved_order')} for d in res]
    tag = '_'.join(only) if only else 'all'
    json.dump({'B': B, 'population': len(POP), 'wall_s': round(time.time() - t0, 1), 'results': summary},
              open(os.path.join(R, f'run024_{tag}.json'), 'w'), indent=1)
    for s in summary: print(s['cond'], s['wealth'], s['by_family'], 'fails', s['fails'], 'reload', s['bank_reload'], flush=True)
