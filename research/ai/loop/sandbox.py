#!/usr/bin/env python3
"""N1 learns in the Metamath sandbox from its own moves, in parallel.

    python3 -B loop/sandbox.py OUT K I        worker I of K (start K of them; they meet after every round)

N1 starts knowing nothing. It walks set.mm in order: at each theorem it tries to prove it with N1's set.mm search
(tactics/mm_search.py) from the statements before it, trying first the moves that worked for it before. A proof
counts only when N1's kernel accepts it; then every step of that proof becomes experience: (shape of the goal,
rule that closed it). Nothing is read from set.mm's own proofs: the only teacher is the kernel's yes or no.

Parallel: each round, the K workers take turns over the next ROUND theorems, write what they learned, wait for
each other, and all continue from the sum (counts add, so the merge loses nothing). Every EVAL rounds they
re-prove a fixed held-out sample of theorems (never trained on) with what they know: the score that says
whether learning works. Same search budget throughout. Results: OUT/SCORES.txt.
"""
import collections, json, os, pickle, random, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(50000)
SETMM = os.path.join(FTN, 'n', '.build', 'mm', 'set.mm')
N_TEST, DEPTH, TICKS, SEED = 400, 3, 2000, 0                 # the same held-out sample and budget as round 013
ROUND, EVAL = int(os.environ.get('ROUND', 480)), int(os.environ.get('EVAL', 10))
out, K, I = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
os.makedirs(out, exist_ok=True)

import mm_search as ms                                      # noqa: E402
from kernel import Rejected, check_theorem, subst, unapp    # noqa: E402
db, rules = ms.im.statements(SETMM)
checked = set(open(os.path.join(LANG, 'mm', 'checked.txt')).read().split())
lib = ms.Library(db, rules)
order = {lab: k for k, lab in enumerate(db.order)}
theorems = [l for l in db.order if l in checked and db.labels[l]['typ'] == '|-' and db.labels[l]['kind'] == 'p']
pool = [l for l in theorems if order[l] >= len(db.order) // 2]
random.seed(SEED)
test = sorted(random.sample(pool, N_TEST), key=lambda l: order[l])
held = set(test)
curriculum = [l for l in theorems if l not in held]


def heads(t, depth):
    if t[0] == 'V' or depth == 0:
        return '*' if t[0] == 'V' else t[0]
    return (t[0],) + tuple(heads(a, depth - 1) for a in t[1])


def shapes(goal):
    return heads(goal, 0), heads(goal, 1), heads(goal, 2)


C = [collections.Counter() for _ in range(3)]               # experience: (goal shape, rule) -> times it closed one
base_cand = ms.Library.candidates


def cand(self, goal):
    lst = base_cand(self, goal)
    if not C[0]:
        return lst
    s0, s1, s2 = shapes(goal)
    def score(it):
        nm = it['name']
        return -(C[2].get((s2, nm), 0) * 1e6 + C[1].get((s1, nm), 0) * 1e3 + C[0].get((s0, nm), 0))
    return sorted(lst, key=lambda it: (score(it), ms.rank(it)))
ms.Library.candidates = cand
_init, _prove = ms.Search.__init__, ms.Search.prove


def init(self, *a, **k):
    _init(self, *a, **k); self.ticks = 0; self.deadline = float('inf')


def prove(self, goal, depth):
    self.ticks += 1
    if self.ticks > TICKS:
        raise TimeoutError
    return _prove(self, goal, depth)
ms.Search.__init__, ms.Search.prove = init, prove


def attempt(lab):
    """N1's own proof of lab, checked by the kernel, or None."""
    st = db.labels[lab]; nm = db.rule_name(lab); r = rules[nm]
    srch = ms.Search(lib, r.hyps, order[lab], db.dv_all(st), DEPTH, 1)
    got = None
    try:
        for d in range(1, DEPTH + 1):
            srch.failed = {}
            got = srch.prove(lib.T.dec(r.concl), d)
            if got:
                break
    except TimeoutError:
        return None
    if got is None:
        return None
    steps = srch.steps
    if steps[-1][0] != got:
        steps = steps + [('last', 'mm.restate', {'X': r.concl}, [got])]
    try:
        check_theorem(nm, r.hyps, r.concl, steps, rules, db.dv_all(st))
    except Rejected:
        return None
    return steps


def experience(steps):
    D = [collections.Counter() for _ in range(3)]
    for _, rule, sub, _ in steps:
        if rule not in rules or rule.endswith('restate') or '.dummy.' in rule:
            continue
        hd = unapp(rules[rule].concl) if rules[rule].concl[0] == 'P' else None
        if hd and hd[0] in ('wff', 'class', 'setvar'):
            continue
        g = lib.T.dec(subst(rules[rule].concl, sub))
        for k, s in enumerate(shapes(g)):
            D[k][(s, rule)] += 1
    return D


def wait_for(paths):
    while not all(os.path.exists(p) for p in paths):
        time.sleep(1)


def log(msg):
    with open(os.path.join(out, f'worker.{I}.log'), 'a') as f:
        f.write(msg + '\n')


def evaluate(rnd):
    mine = test[I::K]
    ok = sum(1 for lab in mine if attempt(lab) is not None)
    json.dump({'ok': ok, 'n': len(mine)}, open(os.path.join(out, f'eval.r{rnd}.{I}.json'), 'w'))
    paths = [os.path.join(out, f'eval.r{rnd}.{j}.json') for j in range(K)]
    wait_for(paths)
    if I == 0:
        tot = [json.load(open(p)) for p in paths]
        s, n = sum(t['ok'] for t in tot), sum(t['n'] for t in tot)
        tried = rnd * ROUND
        with open(os.path.join(out, 'SCORES.txt'), 'a') as f:
            f.write(f"after {tried:6d} sandbox theorems ({sum(C[0].values())} learned steps): "
                    f"held-out {s}/{n} re-proved, kernel-checked\n")


rnd = 0
evaluate(0)
while rnd * ROUND < len(curriculum):
    chunk = curriculum[rnd * ROUND:(rnd + 1) * ROUND]
    t0, mine_ok = time.time(), 0
    D = [collections.Counter() for _ in range(3)]
    for lab in chunk[I::K]:
        steps = attempt(lab)
        if steps:
            mine_ok += 1
            for k, c in enumerate(experience(steps)):
                D[k].update(c)
                C[k].update(c)              # learn at once from its own proofs; the others' come at the merge
    pickle.dump((D, mine_ok, len(chunk[I::K])), open(os.path.join(out, f'delta.r{rnd}.{I}.pkl'), 'wb'))
    rnd += 1
    paths = [os.path.join(out, f'delta.r{rnd - 1}.{j}.pkl') for j in range(K)]
    wait_for(paths)
    total_ok = total = 0
    for j, p in enumerate(paths):
        Dj, okj, nj = pickle.load(open(p, 'rb'))
        total_ok += okj; total += nj
        if j != I:
            for k, c in enumerate(Dj):
                C[k].update(c)
    log(f"round {rnd}: proved {mine_ok}/{len(chunk[I::K])} here, {total_ok}/{total} by all ({time.time() - t0:.0f}s); "
        f"{sum(C[0].values())} learned steps")
    if I == 0:
        with open(os.path.join(out, 'ROUNDS.txt'), 'a') as f:
            f.write(f"round {rnd}: set.mm {curriculum[(rnd - 1) * ROUND]}..: {total_ok}/{total} proved by N1 itself, "
                    f"kernel-checked; {sum(C[0].values())} learned steps\n")
    if rnd % EVAL == 0:
        evaluate(rnd)
