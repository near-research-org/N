#!/usr/bin/env python3
"""Pretraining N1's prover on Metamath, measured on held-out theorems.

    python3 -B loop/pretrain.py count  OUT K I      worker I of K: count (goal shape, rule) over its share of proofs
    python3 -B loop/pretrain.py merge  OUT K        add the K workers' counts (exact: counts add)
    python3 -B loop/pretrain.py eval   OUT ARM K I  worker I of K: re-prove its share of the held-out theorems
    python3 -B loop/pretrain.py report OUT

Data: every step of every set.mm proof N1's kernel checked (src/lang/mm/checked.txt) that proves a |- line
(syntax steps are mechanical and left out). One example per step: the shape of the line it proves, and the
rule it used. Held out: a fixed random sample of theorems from the second half of set.mm, whose own proofs
are never counted. Each is re-proved by N1's set.mm search (tactics/mm_search.py) from the statements
before it, with the same budget in both arms:
    naive    the search's built-in order
    learned  candidates ordered by the counts: P(rule | goal shape), backed off from fine shape to coarse
Every proof found is checked by N1's kernel before it counts. The learning is a search order only: it
cannot make anything true.
"""
import collections, json, math, os, pickle, random, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(50000)
SETMM = os.path.join(FTN, 'n', '.build', 'mm', 'set.mm')
N_TEST, DEPTH, TICKS, SEED = int(os.environ.get('N_TEST', 400)), 3, int(os.environ.get('TICKS', 2000)), 0


def load():
    import mm_search as ms
    db, rules = ms.im.statements(SETMM)
    checked = set(open(os.path.join(LANG, 'mm', 'checked.txt')).read().split())
    lib = ms.Library(db, rules)
    order = {lab: k for k, lab in enumerate(db.order)}
    pool = [l for l in db.order if l in checked and db.labels[l]['typ'] == '|-' and db.labels[l]['kind'] == 'p'
            and order[l] >= len(db.order) // 2]
    random.seed(SEED)
    test = sorted(random.sample(pool, N_TEST), key=lambda l: order[l])
    return ms, db, rules, checked, lib, order, test


def heads(t, depth):
    if t[0] == 'V' or depth == 0:
        return '*' if t[0] == 'V' else t[0]
    return (t[0],) + tuple(heads(a, depth - 1) for a in t[1])


def shapes(goal):
    return heads(goal, 0), heads(goal, 1), heads(goal, 2)


def label_of(rule):
    return rule.split('.', 1)[1]                 # the database's own label: the same label is the same move everywhere


def count(out, K, I, path=None, tag='set'):
    """Every proof step of one Metamath library (set.mm: worker I of K, the held-out theorems left out)."""
    if tag == 'set':
        ms, db, rules, checked, lib, order, test = load()
        held = set(test)
        T = lib.T
    else:
        os.environ['N1_MM_PREFIX'] = tag
        import mm_search as ms
        db, rules = ms.im.statements(path)
        checked = set(json.load(open(os.path.join(os.path.dirname(path), f'mm_{tag}.receipt.json')))['checked'])
        held, T = set(), ms.Terms()
    proof_labels = [l for l in db.order if l in checked and db.labels[l]['kind'] == 'p' and l not in held]
    mine = proof_labels[I::K]
    C = [collections.Counter() for _ in range(3)]
    n = 0
    t0 = time.time()
    for lab in mine:
        try:
            _, _, steps = db.steps(lab)
        except Exception:
            continue
        for _, rule, sub, _ in steps:
            if rule not in rules or rule.endswith('restate') or '.dummy.' in rule:
                continue
            r = rules[rule]
            u = r.concl
            if u[0] == 'P':
                from kernel import unapp
                hd = unapp(u)
                if hd and hd[0] in ('wff', 'class', 'setvar'):
                    continue
            from kernel import subst
            g = T.dec(subst(r.concl, sub))
            for k, s in enumerate(shapes(g)):
                C[k][(s, label_of(rule))] += 1
            n += 1
    pickle.dump(C, open(os.path.join(out, f'counts.{tag}.{I}.pkl'), 'wb'))
    print(f"{tag} worker {I}/{K}: {len(mine)} proofs, {n} steps counted ({time.time() - t0:.0f}s)", flush=True)


def merge(out, K):
    C = [collections.Counter() for _ in range(3)]
    for f in sorted(os.listdir(out)):
        if f.startswith('counts.') and f.count('.') == 3:
            for k, c in enumerate(pickle.load(open(os.path.join(out, f), 'rb'))):
                C[k].update(c)
    pickle.dump(C, open(os.path.join(out, 'counts.pkl'), 'wb'))
    print(f"merged {K} workers: {sum(C[0].values())} steps; {len(C[2])} fine (shape, rule) pairs", flush=True)


def evaluate(out, arm, K, I):
    ms, db, rules, checked, lib, order, test = load()
    from kernel import Rejected, check_theorem
    if arm == 'learned':
        C = pickle.load(open(os.path.join(out, 'counts.pkl'), 'rb'))
        base = ms.Library.candidates

        def cand(self, goal):
            lst = base(self, goal)
            s0, s1, s2 = shapes(goal)
            def score(it):
                nm = label_of(it['name'])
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
    mine = test[I::K]
    res = {}
    t0 = time.time()
    for lab in mine:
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
            got = None
        ok = False
        if got is not None:
            steps = srch.steps
            if steps[-1][0] != got:
                steps = steps + [('last', 'mm.restate', {'X': r.concl}, [got])]
            try:
                check_theorem(nm, r.hyps, r.concl, steps, rules, db.dv_all(st)); ok = True
            except Rejected:
                ok = False
        res[lab] = ok
        with open(os.path.join(out, f'eval.{arm}.{I}.json'), 'w') as f:
            json.dump(res, f)
    print(f"{arm} worker {I}/{K}: {sum(res.values())}/{len(res)} re-proved, kernel-checked ({time.time() - t0:.0f}s)", flush=True)


def report(out):
    for arm in ('naive', 'learned'):
        res = {}
        for f in os.listdir(out):
            if f.startswith(f'eval.{arm}.'):
                res.update(json.load(open(os.path.join(out, f))))
        print(f"{arm:8s} {sum(res.values())}/{len(res)} held-out set.mm theorems re-proved, kernel-checked, {TICKS} ticks each")


if __name__ == '__main__':
    cmd, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    if cmd == 'count':
        count(out, int(sys.argv[3]), int(sys.argv[4]))
    elif cmd == 'countdb':
        count(out, 1, 0, sys.argv[3], sys.argv[4])
    elif cmd == 'merge':
        merge(out, int(sys.argv[3]))
    elif cmd == 'eval':
        evaluate(out, sys.argv[3], int(sys.argv[4]), int(sys.argv[5]))
    else:
        report(out)
