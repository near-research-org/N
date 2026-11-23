"""Round 024 engine: one World, one shared bank (w.rules, keep=True), several prover lives scheduled by
(a) a planned order (length price), (b) a learned bank-conditioned cost model, or (c) a lowest-quote market.
Proofs count only via harness.attempt -> Prover -> kernel.check_theorem (and the final bank reload).
argv: cand module cond_json out"""
import sys, json, random, time, os, re, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness import world, targets, attempt
from kernel import show
cand, module, specf, out = sys.argv[1:5]
spec = json.load(open(specf))
CAP, FAILCOST, PRIOR = 8.0, 8.0, 1.0
rng = random.Random(spec['seed'])
t_load = time.time(); w = world(cand, module); t_load = time.time() - t_load
T = dict(targets(w, module))
fam = lambda n: n.split('.')[1]
def level(n):
    f, x = fam(n), n.split('.')[2]
    if f == 'qreel': return int(x[1:])
    if f == 'times': a, b = map(int, x.split('x')); return a * b
    return int(x)
# Upstream families (the oracle's structural knowledge): qreel qn rests on tick n-1; others on their own ladder.
UP = {'tick': ('tick', 1), 'qreel': ('tick', 1), 'plus': ('plus', 0), 'times': ('times', 1)}
proved, log, failed = {}, [], set()   # failed: (target, bank-conditioned key) pairs already settled as failures
def depth(n):
    uf, base = UP[fam(n)]
    # v2 fix: qreel qn rests on tick n itself (proof: tick n-1, tick.next, qreel.one), so ancestors include level == n.
    # v1 (FIX=0) used level < n for every family, which strands q3 (tick 2 is not in the population).
    strict = not (os.environ.get('FIX024', '1') == '1' and fam(n) == 'qreel')
    anc = max([level(m) for m in proved if fam(m) == uf and (level(m) < level(n) if strict else level(m) <= level(n))] + [base])
    return min(level(n) - anc, 8)
obs = {}                                   # (family, depth) -> list of settled costs (public receipts)
jit = {n: rng.uniform(0.8, 1.25) for n in T}   # seeded tie-break on the uniform prior
def pred(n):
    f, d = fam(n), depth(n)
    if (f, d) in obs: return sum(obs[f, d]) / len(obs[f, d])
    lower = [dd for (ff, dd) in obs if ff == f and dd < d]
    if lower: return sum(obs[f, max(lower)]) / len(obs[f, max(lower)])   # deeper is no cheaper: optimistic backoff
    return PRIOR * jit[n]
def settle(p, n, quote):
    rem = p['budget'] - p['spent']
    cap = min(CAP, rem)
    key = (fam(n), depth(n))
    texts, dt = attempt(w, n, T[n], cap, keep=True)
    p['spent'] += dt; ok = texts is not None
    if ok: proved[n] = texts
    else: failed.add((n, key))
    if ok: obs.setdefault(key, []).append(dt)
    elif cap >= CAP - 1e-9 or dt < cap - 0.05: obs.setdefault(key, []).append(FAILCOST)  # censored by budget: not learned
    log.append({'p': p['name'], 't': n, 'ok': ok, 'dt': round(dt, 4), 'quote': None if quote is None else round(quote, 4),
                'key': list(key), 'spent': round(p['spent'], 3)})
    return ok
provers = spec['provers']                  # list of dicts: name, families ('all' or list), budget, style, order_policy
for p in provers:
    p['spent'] = 0.0
    p['noise'] = {n: math.exp(rng.gauss(0, 0.5)) for n in T} if p.get('style') == 'random' else {}
def competent(p, n):
    if p.get('only_times') and fam(n) == 'times' and n[2:] not in p['only_times']: return False
    return p['families'] == 'all' or fam(n) in p['families']
def alive(p): return p['budget'] - p['spent'] > 0.05
t0 = time.time()
if spec['mode'] == 'sequential':           # lives one after another; each life has its own policy and target set
    for p in provers:
        if p['policy'] == 'length':
            order = sorted([n for n in T if competent(p, n)], key=lambda n: ((fam(n) != 'tick') if p.get('order') == 'tick_first' else 0, len(show(T[n])), n))
            for n in order:
                if n in proved: continue
                if not alive(p): break
                settle(p, n, None)
        else:                              # learned: always attempt the cheapest predicted open target
            while alive(p):
                open_ = [n for n in T if n not in proved and competent(p, n)
                         and (n, (fam(n), depth(n))) not in failed]
                if not open_: break
                n = min(open_, key=lambda n: (pred(n), jit[n]))
                settle(p, n, pred(n))
else:                                      # market: lowest quote among living provers wins the next attempt
    while True:
        live = [p for p in provers if alive(p)]
        rng.shuffle(live)                  # no planned birth order: seeded tie-break among equal quotes
        bids = []
        for p in live:
            rem = p['budget'] - p['spent']
            for n in T:
                if n in proved or not competent(p, n): continue
                # a failed (target, bank-state) is not re-quoted until the bank moves under it
                if (n, (fam(n), depth(n))) in failed: continue
                c = pred(n)
                q = c * p.get('handicap', 1.0) * p['noise'].get(n, 1.0)
                bids.append((0 if c <= rem else 1, q, jit[n], live.index(p), n, p))
        if not bids: break
        if spec.get('pool'):               # a living prover with nothing left to bid on returns its budget to the commune
            bidders = {id(b[5]) for b in bids}
            idle = [p for p in live if id(p) not in bidders]
            busy = [p for p in live if id(p) in bidders]
            for p in idle:
                rem = p['budget'] - p['spent']; p['budget'] -= rem; p['returned'] = p.get('returned', 0) + rem
                for b in busy: b['budget'] += rem / len(busy)
            if idle: continue
        bids.sort(key=lambda b: b[:5])
        _, q, _, _, n, p = bids[0]
        settle(p, n, q)
wall = time.time() - t0
by = {f: sum(1 for n in proved if fam(n) == f) for f in ('tick', 'qreel', 'plus', 'times')}
lives = [{'name': p['name'], 'families': p['families'], 'budget': p['budget'], 'spent': round(p['spent'], 2),
          'attempts': sum(1 for l in log if l['p'] == p['name']), 'wealth': sum(1 for l in log if l['p'] == p['name'] and l['ok']),
          'fails': sum(1 for l in log if l['p'] == p['name'] and not l['ok']), 'returned': round(p.get('returned', 0), 2),
          'stranded': round(max(0, p['budget'] - p['spent']), 2)} for p in provers]
json.dump({'cond': spec['cond'], 'seed': spec['seed'], 'wealth': len(proved), 'by_family': by,
           'fails': sum(1 for l in log if not l['ok']), 'attempts': len(log), 'wall_s': round(wall, 2), 'load_s': round(t_load, 2),
           'spent_total': round(sum(p['spent'] for p in provers), 2), 'lives': lives, 'log': log,
           'proved_order': [l['t'] for l in log if l['ok']], 'proved': proved}, open(out, 'w'), indent=1)
print(spec['cond'], len(proved), by, 'fails', sum(1 for l in log if not l['ok']), 'wall', round(wall, 1), flush=True)
