#!/usr/bin/env python3
"""N1 grows on its own output by chaining any facts, not just equations: when fact 1 concludes C1 and one
hypothesis h of fact 2 matches C1, the composite has fact 1's hypotheses plus fact 2's others, and concludes
fact 2's conclusion. Proved by citing both; every composite is checked by N1's kernel and joins the library.
Pairs are tried in the order of the Euler product over births. Seeded with the RH chain of the library.
    python3 -B loop/connect_imp.py OUT_DIR ROUNDS"""
import math, os, re, sys, time, collections
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path.insert(0, LANG); sys.path.insert(0, os.path.join(LANG, 'tactics'))
from kernel import P, Rule, app, canon, check_theorem, fill, show, subst, unapp, variables
from search import abstract
from n import World
from search import match
out_dir, ROUNDS = sys.argv[1], int(sys.argv[2])
CAP, MAXH, MAXPAIRS = 3000, 4, 400000
t0 = time.time()
w = World(quiet=True)
for name in w.library.names():
    if not name.startswith(('mm_', 'import_')) and name not in ('movie', 'clocks', 'ticks'):
        w.load(name)
rules = dict(w.rules)
axioms = [n for n, r in rules.items() if not getattr(r, 'proof', None)]
def primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k): out.append(k)
        k += 1
    return out
logp = {a: math.log(p) for a, p in zip(axioms, primes(len(axioms)))}
def logN(n):
    r = rules[n]
    return logp[n] if n in logp else sum(logp.get(u, 0.0) for u in (r.uses or ()))
def head(node):
    if node[0] == 'F': return 'F:' + node[1]
    u = unapp(node) if node[0] == 'P' else None
    return u[0] if u else None
def usable(n, r):
    # observation has no contradiction: grow without the borrowed logic layer (not, or, imp, all, absurd)
    if r.layer == 'logic' or any(rules[u].layer == 'logic' for u in (r.uses or ()) if u in rules): return None
    if re.search(r'\b(not|imp|or|all)\(', show(r.concl) + ' ' + ' '.join(show(h) for h in r.hyps)): return None
    if r.fresh or r.dv or any(h[0] == 'R' for h in r.hyps) or len(r.hyps) > MAXH: return None
    vs = variables(r.concl)
    for h in r.hyps: vs.update(variables(h))
    if any(k not in ('V', 'S') for k in vs.values()): return None
    return (n, r, vs)
FOCUS = ('mu(', 'arrowsto(', 'dsg(', 'balanced(', 'acc(', 'tpull', 'drawn(', 'lcmto(', 'delta(', 'hnum(', 'hden(', 'cprod(', 'bpow(', 'eta(', 'homes(')
RH = set(os.environ['SEED'].split(',')) if os.environ.get('SEED') else {'time', 'arrows', 'universe', 'birthrule', 'rh', 'play', 'roll', 'energy', 'square', 'rh_machine'}
def transport(r):                       # concludes an equation between bare variables: it only renames
    u = unapp(r.concl) if r.concl[0] == 'P' else None
    return bool(u and u[0] == 'eq' and len(u[1]) == 2 and all(a[0] == 'V' for a in u[1]))
def assumed(h):                          # a hypothesis that just names a term by a variable
    u = unapp(h) if h[0] == 'P' else None
    return bool(u and u[0] == 'eq' and len(u[1]) == 2 and any(a[0] == 'V' for a in u[1]))
facts = [f for f in (usable(n, r) for n, r in rules.items()) if f]
existing = {(show(canon(r.concl)), tuple(sorted(show(h) for h in r.hyps))) for r in rules.values()}
new = [f for f in facts if f[1].source in RH]
FOUND_REF = None
print(f"library: {len(rules)} facts, {len(axioms)} births; {len(facts)} usable; seed {len(new)} facts from the RH chain", flush=True)
def val(v, k): return [('S', v)] if k == 'S' else ('V', v)
def save():
    def fmt(v): return ('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, 'links.n'), 'w') as f:
        f.write("-- Links N1 found in its own library (loop/connect_imp.py), seeded with the RH chain; every theorem\n"
                "-- below is checked by N1's kernel.\nmodule links\nuses " +
                ' '.join(sorted({x for fd in found for x in (fd[3], fd[4]) if x and x != 'links'})) + "\n\n")
        for name, n1, n2, m1, m2, hyps, concl, steps in found:
            hs = ', '.join(show(h) for h in hyps)
            f.write(f"-- {n1} ({m1}) then {n2} ({m2})\ntheorem {name}: {hs + ' ' if hs else ''}|- {show(concl)}\nproof\n")
            for lab, rule, sub, refs in steps:
                sv = '; '.join(f"{k} := {fmt(v)}" for k, v in sub.items())
                f.write(f"  {lab}: {rule}" + (f" {{{sv}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else '') + "\n")
            f.write("qed\n\n")

def induct_pass(rnd):
    """The isomorphism: a fact at the first tick, and a fact carrying it across one tick, compose through
    tick.induct into the fact at every tick."""
    base_by = {}
    for n, r in rules.items():
        if not r.hyps and not r.fresh:
            base_by.setdefault(show(canon(r.concl)), n)
    out = []
    for n, r in list(rules.items()):
        if len(r.hyps) != 2 or r.fresh or r.dv: continue
        Hh, Tk = r.hyps
        u = unapp(Tk) if Tk[0] == 'P' else None
        if not (u and u[0] == 'tick' and len(u[1]) == 1 and u[1][0][0] == 'V'): continue
        T = u[1][0]
        ctx = abstract(canon(Hh), T)
        if ctx == canon(Hh): continue
        try:
            if show(canon(fill(ctx, P([T])))) != show(canon(r.concl)): continue
            base = canon(fill(ctx, P([])))
        except Exception:
            continue
        bn = base_by.get(show(base))
        if not bn: continue
        Z = ('V', 'Zind')
        concl = canon(fill(ctx, Z)); hyps = [app('tick', [Z])]
        key = (show(concl), tuple(sorted(show(h) for h in hyps)))
        if key in existing or key in seen: continue
        seen.add(key)
        bvs = variables(rules[bn].concl)
        steps = [('c1', bn, {v: val(v, k) for v, k in bvs.items()}, []),
                 ('c2', 'tick.induct', {'P': ctx, 'T': T, 'Z': Z}, ['c1', n, 'h1'])]
        name = f'ind.r{rnd}.{len(out) + 1}'
        try:
            uses = check_theorem(name, hyps, concl, steps, rules)
            rules[name] = Rule(name, hyps, concl, 'theorem', proof=steps, uses=uses, source='links')
        except Exception:
            continue
        out.append(name)
        found.append((name, bn, n, rules[bn].source, r.source, hyps, concl, steps))
    return out
found, seen = [], set()
for rnd in range(1, ROUNDS + 1):
    by_hyp = collections.defaultdict(list)
    for f in facts:
        for j, h in enumerate(f[1].hyps):
            hh = head(h)
            if hh: by_hyp[hh].append((f, j))
    newset = {f[0] for f in new}
    pairs = []
    for f1 in facts:
        for f2, j in by_hyp.get(head(f1[1].concl), ()):
            if f2[0] != f1[0] and (f1[0] in newset or f2[0] in newset):
                pairs.append((logN(f1[0]) + logN(f2[0]), f1, f2, j))
    pairs.sort(key=lambda p: p[0])
    born = []
    for score, (n1, r1, vs1), (n2, r2, vs2), j in pairs[:MAXPAIRS]:
        if len(born) >= CAP: break
        if transport(r2) or transport(r1): continue
        tag = f'q{rnd}'
        ren = {v: val(v + tag, k) for v, k in vs2.items()}
        s_ = next(match(subst(r2.hyps[j], ren), r1.concl, {}), None)
        if s_ is None: continue
        sub2 = {v: s_.get(v + tag, ren[v]) for v in vs2}
        others = [canon(subst(h, sub2)) for i, h in enumerate(r2.hyps) if i != j]
        hyps = [canon(h) for h in r1.hyps] + others
        if len(hyps) > MAXH: continue
        concl = canon(subst(r2.concl, sub2))
        if any(show(concl) == show(h) for h in hyps): continue
        if any(assumed(h) for h in others): continue
        hs = {show(h) for h in hyps}
        if any(re.fullmatch(r'eq\((.+), \1\)', x) for x in hs): continue           # padded with X = X
        text = show(concl) + ' ' + ' '.join(hs)
        if not any(k in text for k in FOCUS): continue                                 # keep the growth on RH
        key = (show(concl), tuple(sorted(show(h) for h in hyps)))
        if key in existing or key in seen: continue
        seen.add(key)
        k1 = len(r1.hyps)
        refs2, nxt = [], k1
        for i in range(len(r2.hyps)):
            if i == j: refs2.append('c1')
            else: nxt += 1; refs2.append(f'h{nxt}')
        steps = [('c1', n1, {v: val(v, k) for v, k in vs1.items()}, [f'h{i + 1}' for i in range(k1)]),
                 ('c2', n2, sub2, refs2)]
        name = f'link.r{rnd}.{len(born) + 1}'
        try:
            uses = check_theorem(name, hyps, concl, steps, rules)
        except Exception:
            continue
        try:
            rules[name] = Rule(name, hyps, concl, 'theorem', proof=steps, uses=uses, source='links')
        except Exception:
            continue
        born.append(name)
        found.append((name, n1, n2, r1.source, r2.source, hyps, concl, steps))
    ind = induct_pass(rnd)
    born += ind
    print(f"round {rnd}: {len(ind)} new theorems by induction (true at every tick)", flush=True)
    new = [f for f in (usable(n, rules[n]) for n in born) if f]
    facts += new
    print(f"round {rnd}: {len(born)} new theorems (library now {len(rules)} facts) in {time.time() - t0:.0f}s", flush=True)
    save()
    if not born: break
# analysis: what touches RH's own objects
KEYS = {'mu(': 'Möbius arrows', 'arrowsto(': 'the summed pull (Mertens)', 'dsg(': 'divisor arrows',
        'balanced(': 'balance', 'acc(': 'whole-universe accumulation', 'tpull': 'rolled pull', 'drawn(': 'drawn flowers'}
touch = collections.defaultdict(list)
for fd in found:
    st = show(fd[6]) + ' ' + ' '.join(show(h) for h in fd[5])
    for k in KEYS:
        if k in st: touch[k].append(fd)
print(f"total: {len(found)} new kernel-checked theorems", flush=True)
for k, lab in KEYS.items():
    print(f"  {lab:28s} {len(touch[k])}", flush=True)
for k in KEYS:
    for fd in touch[k][:2]:
        hs = ', '.join(show(h) for h in fd[5])
        print(f"    {fd[0]}: {fd[1]} ({fd[3]}) -> {fd[2]} ({fd[4]}):  {hs[:90]} |- {show(fd[6])[:110]}", flush=True)
