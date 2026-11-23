"""Proof search over set.mm inside N1 (untrusted): backward chaining by matching; the kernel checks results.

(Unification for open variables, binding an open hypothesis by unifying it with a library conclusion,
is implemented but off by default: at 1 s per theorem it cost more than it found, 161 against 167 of
200 propositional theorems and 63 against 69 of 400 across the library.)

The library is every `|-` assertion of the imported database (axioms, definitions, theorems) that comes
before a cut-off. To prove a goal, the search tries the assertions whose conclusion matches it (one-sided
matching: the assertion's variables are flexible, the goal's are fixed), binds any variable the
conclusion leaves open from the lines already known, and proves the instantiated hypotheses in turn,
to a depth bound. Syntax lines (wff(T), class(T), setvar(T)) are not searched: they are built from the
term itself by the syntax axioms. What it finds is a list of N1 steps; kernel.check_theorem decides.

Usage: python3 -B tactics/mm_search.py SET.MM --bench N [--depth D] [--seconds S] [--upto LABEL]
  --bench N   re-prove N theorems of the database from their hypotheses, each with only the assertions
              before it, and report how many the kernel accepts
"""
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import Rejected, app, check_theorem, subst, unapp   # noqa: E402
import import_mm as im                                         # noqa: E402


class Terms:
    """Set.mm trees decoded to (mark, args) for matching, and encoded back to placements."""

    def __init__(self):
        self.d, self.e = {}, {}

    def dec(self, t):
        hit = self.d.get(id(t))
        if hit is not None and hit[0] is t:
            return hit[1]
        if t[0] == 'V':
            out = t
        else:
            lab, args = unapp(t)
            out = (lab, tuple(self.dec(a) for a in args))
        self.d[id(t)] = (t, out)
        return out

    def enc(self, x):
        out = self.e.get(x)
        if out is None:
            out = x if x[0] == 'V' else app(x[0], [self.enc(a) for a in x[1]])
            self.e[x] = out
        return out


def structure(p):
    """How much of a pattern is fixed: the number of its non-variable nodes."""
    return 0 if p[0] == 'V' else 1 + sum(structure(a) for a in p[1])


def rank(it):
    """Try the most specific conclusions first; among equally general ones, fewer hypotheses, then the
    foundational (earlier) theorems before the later, more special ones."""
    return (-it['spec'], len(it['ess']), it['order'])


def key(concl):
    if concl[0] == 'V':
        return (None, None, None)
    ks = [a[0] if a[0] != 'V' else '*' for a in concl[1][:2]]
    ks += [None] * (2 - len(ks))
    return (concl[0], ks[0], ks[1])


def match(p, t, s):
    """Extend s so that p (flexible variables) becomes t (fixed); None if impossible."""
    if p[0] == 'V':
        v = s.get(p[1])
        if v is None:
            s = dict(s)
            s[p[1]] = t
            return s
        return s if v == t else None
    if t[0] == 'V' or p[0] != t[0] or len(p[1]) != len(t[1]):
        return None
    for a, b in zip(p[1], t[1]):
        s = match(a, b, s)
        if s is None:
            return None
    return s


def unify(a, b, s, flex):
    """Unify a and b (both may hold flexible variables, the names in flex); other variables are fixed.
    Returns the extended substitution or None."""
    a, b = walk(a, s, flex), walk(b, s, flex)
    if a == b:
        return s
    if a[0] == 'V' and a[1] in flex:
        return None if occurs_in(a[1], b, s, flex) else {**s, a[1]: b}
    if b[0] == 'V' and b[1] in flex:
        return None if occurs_in(b[1], a, s, flex) else {**s, b[1]: a}
    if a[0] == 'V' or b[0] == 'V' or a[0] != b[0] or len(a[1]) != len(b[1]):
        return None
    for x, y in zip(a[1], b[1]):
        s = unify(x, y, s, flex)
        if s is None:
            return None
    return s


def walk(t, s, flex):
    while t[0] == 'V' and t[1] in flex and t[1] in s:
        t = s[t[1]]
    return t


def occurs_in(v, t, s, flex):
    t = walk(t, s, flex)
    if t[0] == 'V':
        return t[1] == v
    return any(occurs_in(v, a, s, flex) for a in t[1])


def resolve(t, s, flex):
    t = walk(t, s, flex)
    if t[0] == 'V':
        return t
    return (t[0], tuple(resolve(a, s, flex) for a in t[1]))


def rename(p, tag):
    if p[0] == 'V':
        return ('V', p[1] + tag)
    return (p[0], tuple(rename(a, tag) for a in p[1]))


def inst(p, s):
    if p[0] == 'V':
        return s[p[1]]
    return (p[0], tuple(inst(a, s) for a in p[1]))


class Library:
    def __init__(self, db, rules):
        self.db, self.T = db, Terms()
        self.items, self.by_head, self.syn = [], {}, {}
        self.by_label, self.consequent = {}, {}
        self.vtype = {nm: typ for (tok, typ), nm in db.varname.items()}
        for k, label in enumerate(db.order):
            st = db.labels[label]
            name = db.rule_name(label)
            if name not in rules:
                continue
            r = rules[name]
            floats = [(db.varname[(db.labels[h]['var'], db.labels[h]['typ'])], db.labels[h]['typ'])
                      for h in st['hyps'] if db.labels[h]['kind'] == 'f']
            kinds = [db.labels[h]['kind'] for h in st['hyps']]
            if st['typ'] != '|-':
                if st['kind'] == 'a':
                    self.syn[db.mark(label)] = (name, floats, kinds, st['typ'])
                continue
            ess = [self.T.dec(h) for h, kd in zip(r.hyps, kinds) if kd == 'e']
            concl = self.T.dec(r.concl)
            item = dict(label=label, name=name, order=k, floats=floats, kinds=kinds, ess=ess, concl=concl,
                        dv=r.dv, spec=structure(concl))
            self.items.append(item)
            self.by_head.setdefault(key(concl), []).append(item)
            self.by_label[label] = item
            if concl[0] == 'wi' and concl[1][1][0] != 'V' and not ess:
                self.consequent.setdefault(key(concl[1][1]), []).append(item)
        for lst in self.by_head.values():
            lst.sort(key=rank)

    def lifts(self, goal):
        """Closed theorems ( Ant -> G' ) with no hypotheses whose consequent G' can match goal."""
        if goal[0] == 'V':
            return []
        g = [a[0] if a[0] != 'V' else '?' for a in goal[1][:2]]
        out = []
        for c1 in ({g[0], '*'} if len(g) > 0 else {None}):
            for c2 in ({g[1], '*'} if len(g) > 1 else {None}):
                out += self.consequent.get((goal[0], c1, c2), [])
        out.sort(key=lambda it: (-structure(it['concl'][1][1]), it['order']))
        return out

    def candidates_loose(self, pat, cap=40):
        """Assertions whose conclusion might unify with a pattern holding flexible variables (names ending
        in '?'): the same head, and the arguments' heads agree where both are known."""
        if pat[0] == 'V':
            return []
        g = [a[0] if a[0] != 'V' else '*' for a in pat[1][:2]]
        out = []
        c1s = ({g[0], '*'} if g and g[0] != '*' else None) if g else {None}
        c2s = ({g[1], '*'} if len(g) > 1 and g[1] != '*' else None) if len(g) > 1 else {None}
        for (h, k1, k2), lst in self.by_head.items():
            if h != pat[0]:
                continue
            if c1s is not None and k1 not in c1s:
                continue
            if c2s is not None and k2 not in c2s:
                continue
            out += lst
        out.sort(key=rank)
        return out[:cap]

    def candidates(self, goal):
        """Assertions whose conclusion can match goal: same head, and the first two arguments' heads agree
        unless the assertion has a variable there."""
        if goal[0] == 'V':
            return []
        g = [a[0] if a[0] != 'V' else '?' for a in goal[1][:2]]
        out = []
        for c1 in ({g[0], '*'} if len(g) > 0 else {None}):
            for c2 in ({g[1], '*'} if len(g) > 1 else {None}):
                out += self.by_head.get((goal[0], c1, c2), [])
        out.sort(key=rank)
        return out


class Search:
    def __init__(self, lib, hyps, before, dv=(), depth=3, seconds=2.0, fanout=60, unification=False):
        self.L, self.T = lib, lib.T
        self.unification = unification
        self.before, self.depth, self.fanout = before, depth, fanout
        self.deadline = time.time() + seconds
        self.steps, self.lines, self.syn_lines = [], {}, {}
        self.dv = {frozenset(p) for p in dv}
        self.stated = set()
        for i, h in enumerate(hyps):
            u = unapp(h)
            if u and u[0] in im.TYPES:
                self.syn_lines[(u[0], self.T.dec(u[1][0]))] = f"h{i + 1}"
                self.stated |= {u[1][0][1]} if u[1][0][0] == 'V' else set()
            else:
                self.lines[self.T.dec(h)] = f"h{i + 1}"
        self.failed = {}

    def emit(self, rule, sub, refs):
        lab = f"s{len(self.steps) + 1}"
        self.steps.append((lab, rule, {k: self.T.enc(v) for k, v in sub.items()}, refs))
        return lab

    def syntax(self, typ, term):
        key = (typ, term)
        lab = self.syn_lines.get(key)
        if lab:
            return lab
        if term[0] == 'V':
            if self.L.vtype.get(term[1]) != typ or term[1] in self.stated:
                raise Rejected(f"no syntax line {typ}({term[1]})")
            lab = self.emit(f"mm.dummy.{typ}", {'X': term}, [])
        else:
            got = self.L.syn.get(term[0])
            if got is None:
                raise Rejected(f"no syntax axiom for {term[0]}")
            name, floats, kinds, ftyp = got
            if len(floats) != len(term[1]):
                raise Rejected("arity")
            refs = [self.syntax(t, a) for (v, t), a in zip(floats, term[1])]
            if ftyp != typ:
                raise Rejected(f"{term[0]} makes a {ftyp}, not a {typ}")
            lab = self.emit(name, {v: a for (v, t), a in zip(floats, term[1])}, refs)
        self.syn_lines[key] = lab
        return lab

    def prove(self, goal, depth):
        lab = self.lines.get(goal)
        if lab:
            return lab
        if depth <= 0 or self.failed.get(goal, -1) >= depth:
            return None
        if time.time() > self.deadline:
            raise TimeoutError
        tried = 0
        for it in self.L.candidates(goal):
            if it['order'] >= self.before:
                continue
            s = match(it['concl'], goal, {})
            if s is None:
                continue
            tried += 1
            if tried > self.fanout:
                break
            got = self.apply(it, s, depth)
            if got:
                return got
        if goal[0] == 'wi':
            got = self.lift(goal[1][0], goal[1][1], depth)
            if got:
                return got
        got = self.lift_closed(goal, depth)
        if got:
            return got
        self.failed[goal] = max(self.failed.get(goal, -1), depth)
        return None

    def lift_closed(self, g, depth):
        """Prove g from a closed theorem ( Ant -> g ) by proving Ant's conjuncts outright:
        ax-mp, mp2an or mp3an (the inference form of a closed theorem)."""
        L = self.L
        tried = 0
        for it in L.lifts(g):
            if it['order'] >= self.before:
                continue
            ant_p, cq_p = it['concl'][1]
            s = match(cq_p, g, {})
            if s is None or any(v not in s for v in names(ant_p)):
                continue
            tried += 1
            if tried > self.fanout // 2:
                break
            ant = inst(ant_p, s)
            if ant[0] == 'wa' and 'mp2an' in L.by_label:
                comb, sc = L.by_label['mp2an'], {'Ph': ant[1][0], 'Ps': ant[1][1], 'Ch': g}
            elif ant[0] == 'w3a' and 'mp3an' in L.by_label:
                comb, sc = L.by_label['mp3an'], {'Ph': ant[1][0], 'Ps': ant[1][1], 'Ch': ant[1][2], 'Th': g}
            else:
                comb, sc = L.by_label.get('ax-mp'), {'Ph': ant, 'Ps': g}
            if comb is None or comb['order'] >= self.before:
                continue
            mark = len(self.steps)
            if self.apply(it, s, depth) is None:
                continue
            got = self.apply(comb, sc, depth)
            if got:
                return got
            self.rollback(mark)
        return None

    def lift(self, ctx, g, depth):
        """Prove ( ctx -> g ) from a closed theorem ( Ant -> g ): prove ctx -> each conjunct of Ant, then
        syl, syl2anc or syl3anc; or prove g outright and use a1i."""
        L = self.L
        a1i = L.by_label.get('a1i')
        if a1i and a1i['order'] < self.before:
            got = self.apply(a1i, {'Ph': g, 'Ps': ctx}, depth)
            if got:
                return got
        tried = 0
        for it in L.lifts(g):
            if it['order'] >= self.before:
                continue
            ant_p, cq_p = it['concl'][1]
            s = match(cq_p, g, {})
            if s is None or any(v not in s for v in names(ant_p)):
                continue
            tried += 1
            if tried > self.fanout:
                break
            ant = inst(ant_p, s)
            if ant[0] == 'wa' and 'syl2anc' in L.by_label:
                comb, sc = L.by_label['syl2anc'], {'Ph': ctx, 'Ps': ant[1][0], 'Ch': ant[1][1], 'Th': g}
            elif ant[0] == 'w3a' and 'syl3anc' in L.by_label:
                comb, sc = L.by_label['syl3anc'], {'Ph': ctx, 'Ps': ant[1][0], 'Ch': ant[1][1], 'Th': ant[1][2], 'Ta': g}
            else:
                comb, sc = L.by_label.get('syl'), {'Ph': ctx, 'Ps': ant, 'Ch': g}
            if comb is None or comb['order'] >= self.before:
                continue
            mark = len(self.steps)
            if self.apply(it, s, depth) is None:
                continue
            got = self.apply(comb, sc, depth)
            if got:
                return got
            self.rollback(mark)
        return None

    def rollback(self, mark):
        del self.steps[mark:]
        self.syn_lines = {k: v for k, v in self.syn_lines.items() if v[0] == 'h' or int(v[1:]) <= mark}
        self.lines = {k: v for k, v in self.lines.items() if v[0] == 'h' or int(v[1:]) <= mark}

    def bind_open(self, it, s):
        """Bind variables the conclusion left open: first by matching hypotheses against known lines,
        then by unifying an open hypothesis with the conclusion of an assertion of the library."""
        open_vars = [v for v, t in it['floats'] if v not in s]
        if not open_vars:
            yield s
            return
        got = False
        for t in self.bind_from_lines(it, s):
            got = True
            yield t
        if not got and self.unification and len(open_vars) == 1:
            yield from self.bind_by_unification(it, s, open_vars, limit=3)

    def bind_by_unification(self, it, s, open_vars, limit=6):
        flex0 = {v + '?' for v in open_vars}
        part = dict(s)
        for v in open_vars:
            part[v] = ('V', v + '?')
        found = 0
        for h in it['ess']:
            hp = inst(h, part)
            if hp[0] == 'V' or not (names(hp) & flex0):
                continue
            for cand in self.L.candidates_loose(hp, cap=12):
                if cand['order'] >= self.before:
                    continue
                tag = '!' + cand['label']
                flex = flex0 | {v + tag for v, _ in cand['floats']}
                u = unify(hp, rename(cand['concl'], tag), {}, flex)
                if u is None:
                    continue
                vals = {}
                for v in open_vars:
                    t = resolve(('V', v + '?'), u, flex)
                    if any(n in flex for n in names(t)):
                        vals = None
                        break
                    vals[v] = t
                if not vals:
                    continue
                yield {**s, **vals}
                found += 1
                if found >= limit:
                    return

    def bind_from_lines(self, it, s):
        found = 0
        for h in it['ess']:
            for line in list(self.lines):
                t = match(h, line, s)
                if t is not None and all(v in t for v, _ in it['floats']):
                    yield t
                    found += 1
                    if found >= 8:
                        return

    def apply(self, it, s0, depth):
        for s in self.bind_open(it, s0):
            if not self.dv_ok(it, s):
                continue
            mark = len(self.steps)
            try:
                ess_labs = []
                for h in it['ess']:
                    lab = self.prove(inst(h, s), depth - 1)
                    if lab is None:
                        raise LookupError
                    ess_labs.append(lab)
                refs, ei = [], 0
                syn = {}
                for (v, t) in it['floats']:
                    syn[v] = self.syntax(t, s[v])
                for kd in it['kinds']:
                    pass
                fi = 0
                for kd in it['kinds']:
                    if kd == 'f':
                        refs.append(syn[it['floats'][fi][0]])
                        fi += 1
                    else:
                        refs.append(ess_labs[ei])
                        ei += 1
                lab = self.emit(it['name'], {v: s[v] for v, _ in it['floats']}, refs)
                self.lines[inst(it['concl'], s)] = lab
                return lab
            except (LookupError, Rejected):
                self.rollback(mark)
        return None

    def dv_ok(self, it, s):
        for pair in it['dv']:
            a, b = sorted(pair)
            va, vb = names(s[a]), names(s[b])
            for u in va:
                for w in vb:
                    if u == w or frozenset((u, w)) not in self.dv:
                        return False
        return True


def names(x, acc=None):
    acc = set() if acc is None else acc
    if x[0] == 'V':
        acc.add(x[1])
    else:
        for a in x[1]:
            names(a, acc)
    return acc


def bench(path, n, depth, seconds, upto=None, seed=0):
    db, rules, checked, failed = im.run(path, upto)
    lib = Library(db, rules)
    pool = [lab for lab in checked if lab in db.labels and db.labels[lab]['typ'] == '|-']
    random.seed(seed)
    sample = random.sample(pool, min(n, len(pool)))
    ok, t0 = [], time.time()
    for lab in sample:
        st = db.labels[lab]
        name = db.rule_name(lab)
        r = rules[name]
        srch = Search(lib, r.hyps, db.order.index(lab), db.dv_all(st), depth, seconds)
        got = None
        try:
            for d in range(1, depth + 1):          # iterative deepening: shortest proofs first
                srch.failed = {}
                got = srch.prove(lib.T.dec(r.concl), d)
                if got:
                    break
        except TimeoutError:
            got = None
        if got is None:
            continue
        steps = srch.steps
        if steps[-1][0] != got:
            steps = steps + [('last', 'mm.restate', {'X': r.concl}, [got])]
        try:
            check_theorem(name, r.hyps, r.concl, steps, rules, db.dv_all(st))
            ok.append((lab, len(steps)))
        except Rejected as e:
            print(f"  kernel rejected the search's proof of {lab}: {str(e)[:200]}")
    print(f"search re-proved {len(ok)}/{len(sample)} sampled theorems (depth {depth}, {seconds}s each, "
          f"{time.time() - t0:.0f}s); every proof checked by the kernel")
    return ok, sample


def library(path, upto=None):
    """The database's statements and the search library, cached next to the database (keyed by its
    sha256) so that playing starts in seconds. The cache holds statements, never verdicts: the kernel
    checks every proof the search returns."""
    import hashlib
    import pickle
    digest = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    cache = f"{path}.{upto or 'all'}.n1cache"
    sys.setrecursionlimit(100000)
    if os.path.exists(cache):
        try:
            with open(cache, 'rb') as f:
                d, db, rules, lib = pickle.load(f)
            if d == digest:
                lib.T.d = {}
                return db, rules, lib
        except Exception:
            pass
    db, rules = im.statements(path, upto)
    lib = Library(db, rules)
    lib.T.d = {}
    try:
        with open(cache, 'wb') as f:
            pickle.dump((digest, db, rules, lib), f, protocol=pickle.HIGHEST_PROTOCOL)
    except OSError:
        pass
    return db, rules, lib


def prove_text(path, text, hyps=(), depth=4, seconds=20.0, upto=None):
    """Prove a Metamath statement ('|- ...', with optional '|- ...' hypotheses) from the library."""
    from kernel import show, variables
    db, rules, lib = library(path, upto)
    vtyp = {x['var']: x['typ'] for x in db.labels.values() if x['kind'] == 'f'}
    goal = db.line(text.split()[0], text.split()[1:], vtyp)
    ess = [db.line(h.split()[0], h.split()[1:], vtyp) for h in hyps]
    vs = set(variables(goal))
    for h in ess:
        vs |= set(variables(h))
    rev = {nm: typ for (tok, typ), nm in db.varname.items()}
    syn = [app(rev[v], [('V', v)]) for v in sorted(vs)]
    allh = syn + ess
    pairs = [(a, b) for a in sorted(vs) for b in sorted(vs) if a < b and rev[a] == 'setvar']
    srch = Search(lib, allh, len(db.order), pairs, depth, seconds, fanout=80)
    t0 = time.time()
    try:
        got = None
        for d in range(1, depth + 1):              # iterative deepening: the shortest proofs first
            srch.failed = {}
            got = srch.prove(lib.T.dec(goal), d)
            if got:
                break
    except TimeoutError:
        got = None
    if got is None:
        print(f"no proof found within depth {depth} and {seconds:.0f}s")
        return None
    steps = srch.steps if srch.steps[-1][0] == got else srch.steps + [('last', 'mm.restate', {'X': goal}, [got])]
    check_theorem('goal', allh, goal, steps, rules, pairs)
    used = sorted({s[1] for s in steps if not s[1].startswith('mm.dummy') and db.labels.get(s[1][3:], {}).get('typ') == '|-'})
    print(f"proof found in {time.time() - t0:.1f}s and checked by N1's kernel: {len(steps)} steps "
          f"(syntax lines included); it cites {', '.join(used)}")
    print(f"  goal: {show(goal)}")
    hl = {f"h{i + 1}": h for i, h in enumerate(allh)}
    lines = dict(hl)
    print("  the proof's provable lines (syntax lines left out):")
    for lab, rn, sub, refs in steps:
        lines[lab] = subst(rules[rn].concl, sub)
        if im.is_syntax(lines[lab]):
            continue
        cited = ', '.join(r for r in refs if not im.is_syntax(lines.get(r, ('A', ''))) and r in lines)
        print(f"    {lab:5s} {rn[3:]:14s} |- {db.unparse(lines[lab])}" + (f"   [from {cited}]" if cited else ''))
    return steps


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('database')
    ap.add_argument('--bench', type=int, default=100)
    ap.add_argument('--depth', type=int, default=3)
    ap.add_argument('--seconds', type=float, default=1.0)
    ap.add_argument('--upto')
    ap.add_argument('--prove', help="a Metamath statement '|- ...' to prove from the library")
    ap.add_argument('--hyp', action='append', default=[])
    a = ap.parse_args()
    if a.prove:
        prove_text(a.database, a.prove, a.hyp, a.depth, a.seconds, a.upto)
        sys.exit(0)
    ok, sample = bench(a.database, a.bench, a.depth, a.seconds, a.upto)
    for lab, k in ok[:40]:
        print(f"  {lab}: {k} steps")
