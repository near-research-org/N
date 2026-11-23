#!/usr/bin/env python3
"""N1 connects its own library: chain facts eq(L1, R1) and eq(L2, R2) when R1 is an instance of L2, giving
eq(L1, R2'), proved by eq.trans and checked by N1's kernel. The decoder orders the pairs by the Euler product
over births (N1's axioms numbered in birth order; a fact's number is the product of its births), smallest first.
    python3 -B loop/connect.py OUT_DIR [MAX_PAIRS]"""
import math, os, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path.insert(0, LANG); sys.path.insert(0, os.path.join(LANG, 'tactics'))
from kernel import Rejected, Rule, app, canon, check_theorem, show, subst, unapp, variables
from n import World
from search import match

out_dir = sys.argv[1]; MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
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
    if n in logp: return logp[n]
    return sum(logp.get(u, 0.0) for u in (r.uses or ()))
def eq_parts(node):
    u = unapp(node) if node[0] == 'P' else None
    return u[1] if u and u[0] == 'eq' and len(u[1]) == 2 else None
def head(node):
    if node[0] == 'F':
        return 'F:' + node[1]
    u = unapp(node) if node[0] == 'P' else None
    return u[0] if u else None
RH = {'time', 'arrows', 'universe', 'birthrule', 'rh', 'play', 'roll', 'energy', 'square', 'parseval', 'signal', 'sieve', 'twin', 'twisted', 'turns'}
ROUNDS = int(sys.argv[3]) if len(sys.argv) > 3 else 12
CAP = 3000
def eqfact(n, r):
    if r.fresh or r.dv or any(h[0] == 'R' for h in r.hyps): return None
    e = eq_parts(r.concl)
    if not e: return None
    vs = variables(r.concl)
    for h in r.hyps: vs.update(variables(h))
    if any(k not in ('V', 'S') for k in vs.values()): return None
    return (n, r, e, vs)
facts = [f for f in (eqfact(n, r) for n, r in rules.items()) if f]
existing = {(show(canon(r.concl)), tuple(show(h) for h in r.hyps)) for r in rules.values()}
def val(v, kind):
    return [('S', v)] if kind == 'S' else ('V', v)
found, seen, tried = [], set(), 0
new = [f for f in facts if (f[1].source in RH)]          # the seed: the RH chain of the library
print(f"library: {len(rules)} facts, {len(axioms)} births; {len(facts)} equations; seed {len(new)} equations from the RH modules", flush=True)
for rnd in range(1, ROUNDS + 1):
    by_head = {}
    for f in facts:
        h = head(f[2][0])
        if h: by_head.setdefault(h, []).append(f)
    newset = {f[0] for f in new}
    pairs = []
    for f1 in facts:
        for f2 in by_head.get(head(f1[2][1]), ()):
            if f2[0] != f1[0] and (f1[0] in newset or f2[0] in newset):
                pairs.append((logN(f1[0]) + logN(f2[0]), f1, f2))
    pairs.sort(key=lambda p: p[0])
    born = []
    for score, (n1, r1, (L1, R1), vs1), (n2, r2, (L2, R2), vs2) in pairs[:MAX]:
        if len(born) >= CAP: break
        tried += 1
        ren = {v: val(v + 'r', k) for v, k in vs2.items()}
        s_ = next(match(subst(L2, ren), R1, {}), None)
        if s_ is None: continue
        sub2 = {v: s_.get(v + 'r', ren[v]) for v in vs2}
        R2s = canon(subst(R2, sub2)); L1c = canon(L1)
        if L1c == R2s: continue
        concl = app('eq', [L1c, R2s])
        hyps = [canon(h) for h in r1.hyps] + [canon(subst(h, sub2)) for h in r2.hyps]
        key = (show(canon(concl)), tuple(show(h) for h in hyps))
        if key in existing or key in seen: continue
        seen.add(key)
        k1 = len(r1.hyps)
        steps = [('c1', n1, {v: val(v, k) for v, k in vs1.items()}, [f'h{i + 1}' for i in range(k1)]),
                 ('c2', n2, sub2, [f'h{k1 + i + 1}' for i in range(len(r2.hyps))]),
                 ('c3', 'eq.trans', {'A': L1c, 'B': canon(R1), 'C': R2s}, ['c1', 'c2'])]
        name = f'connect.r{rnd}.{len(born) + 1}'
        try:
            uses = check_theorem(name, hyps, concl, steps, rules)
        except Exception:
            continue
        r = Rule(name, hyps, concl, 'theorem', proof=steps, uses=uses, source='connections')
        rules[name] = r
        born.append(name)
        found.append((name, n1, n2, r1.source, r2.source, hyps, concl, steps, score))
    new = [f for f in (eqfact(n, rules[n]) for n in born) if f]
    facts += new
    depth_rh = sum(1 for n in born if any(m in RH for m in ())) 
    print(f"round {rnd}: {len(born)} new theorems (library now {len(rules)} facts) in {time.time() - t0:.0f}s", flush=True)
    if not born: break
cross = [f for f in found if f[3] != f[4]]
print(f"tried {tried} pairs in {time.time() - t0:.0f}s: {len(found)} new theorems checked by N1's kernel; "
      f"{len(cross)} connect two different modules", flush=True)
def fmt(v):
    return ('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)
os.makedirs(out_dir, exist_ok=True)
with open(os.path.join(out_dir, 'connections.n'), 'w') as f:
    f.write("-- Connections N1 found in its own library (loop/connect.py): chains of two equations by eq.trans,\n"
            "-- pairs tried in the order of the Euler product over births. Every theorem below is checked by N1's kernel.\n"
            "module connections\nuses " + ' '.join(sorted({x for fd in found for x in (fd[3], fd[4]) if x and x != 'connections'})) + "\n\n")
    for name, n1, n2, m1, m2, hyps, concl, steps, score in found:
        f.write(f"-- {n1} ({m1}) then {n2} ({m2})\n")
        hs = ', '.join(show(h) for h in hyps)
        f.write(f"theorem {name}: {hs + ' ' if hs else ''}|- {show(concl)}\nproof\n")
        for lab, rule, sub, refs in steps:
            sv = '; '.join(f"{k} := {fmt(v)}" for k, v in sub.items())
            f.write(f"  {lab}: {rule}" + (f" {{{sv}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else '') + "\n")
        f.write("qed\n\n")
for fd in cross[:12]:
    print(f"  {fd[0]}: {fd[1]} ({fd[3]}) + {fd[2]} ({fd[4]})  =>  {show(fd[6])[:150]}", flush=True)
