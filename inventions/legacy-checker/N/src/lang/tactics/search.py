"""Proof search in N1 (untrusted): backward chaining over the rules, then the kernel checks the result.

Goals are canonical patterns whose variables are rigid (the theorem's own). A rule applies when its conclusion
matches the goal (one-sided matching on unordered placements, with spread variables). Hypotheses whose
variables the conclusion does not fix are matched against known lines first. Equations are used by
rewriting: to prove G, pick a subterm B of G and an equation eq(A, B) (a rule, theorem or line), then prove
the goal with B replaced by A (Leibniz, placement's eq.subst). Found proofs are emitted as .n steps and
checked by the kernel; nothing here is trusted.
"""
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from kernel import P, Rejected, canon, check_theorem, fill, show, subst, walk     # noqa: E402


# ---------------- matching ----------------
def match(pat, tgt, s):
    """Yield substitutions extending s with pat(s) == tgt. Pattern variables are flexible; tgt's are rigid."""
    k = pat[0]
    if k == 'V' or k == 'B':
        name = pat[1]
        if name in s:
            if s[name] == tgt:
                yield s
            return
        if tgt[0] in 'HS':                       # a term variable never stands for a hole or a spread
            return
        t = dict(s)
        t[name] = tgt
        yield t
        return
    if k in 'AH':
        if pat == tgt:
            yield s
        return
    if k == 'F':
        if tgt[0] != 'F' or tgt[1] != pat[1] or len(tgt[2]) != len(pat[2]):
            return
        yield from match_seq(list(pat[2]), list(tgt[2]), s)
        return
    if k == 'U':
        if tgt[0] == 'U':
            yield from match(pat[1], tgt[1], s)
        return
    if k == 'C':
        name = pat[1]
        if name in s:
            for t in match_closed(pat[2], s):
                try:
                    from kernel import apply_ctx
                    val = apply_ctx(s[name], subst(pat[2], t))
                except Rejected:
                    continue
                if val == tgt:
                    yield t
        return
    if k == 'P':
        if tgt[0] != 'P':
            return
        yield from match_children(list(pat[1]), list(tgt[1]), s)


def match_closed(pat, s):
    """Substitutions that make pat fully determined (all its variables bound in s): only s itself if so."""
    from kernel import variables
    if all(v in s for v in variables(pat)):
        yield s


def match_seq(ps, ts, s):
    if not ps:
        yield s
        return
    for t in match(ps[0], ts[0], s):
        yield from match_seq(ps[1:], ts[1:], t)


def match_children(ps, ts, s):
    spreads = [p for p in ps if p[0] == 'S']
    fixed = [p for p in ps if p[0] != 'S']
    # bound spreads remove their elements first
    ts = list(ts)
    free_spreads = []
    for sp in spreads:
        if sp[1] in s:
            for x in s[sp[1]]:
                if x in ts:
                    ts.remove(x)
                else:
                    return
        else:
            free_spreads.append(sp)
    if len(free_spreads) > 1:
        return                                     # ambiguous split: not searched
    yield from assign(fixed, ts, s, free_spreads)


def assign(fixed, ts, s, free_spreads):
    if not fixed:
        if free_spreads:
            t = dict(s)
            t[free_spreads[0][1]] = sorted(ts)
            yield t
        elif not ts:
            yield s
        return
    p, rest = fixed[0], fixed[1:]
    tried = set()
    for i, x in enumerate(ts):
        if x in tried:
            continue
        tried.add(x)
        for t in match(p, x, s):
            yield from assign(rest, ts[:i] + ts[i + 1:], t, free_spreads)


# ---------------- search ----------------
class Search:
    def __init__(self, rules, hyps, depth=6, budget=20000, seconds=15):
        self.rules = {n: r for n, r in rules.items() if not r.fresh and all(h[0] != 'R' for h in r.hyps)}
        self.lines = {}                        # statement -> label
        self.steps = []
        for i, h in enumerate(hyps):
            self.lines[canon(h)] = f"h{i+1}"
        self.depth, self.budget, self.n = depth, budget, 0
        self.deadline = time.time() + seconds
        self.eqs = [(n, r) for n, r in self.rules.items() if r.concl[0] == 'P' and is_eq(r.concl)]

    def emit(self, rule, sub, refs, out):
        if out in self.lines:
            return self.lines[out]
        label = f"s{len(self.steps) + 1}"
        self.steps.append((label, rule, sub, refs))
        self.lines[out] = label
        return label

    def prove(self, goal, depth=None, seen=frozenset()):
        depth = self.depth if depth is None else depth
        goal = canon(goal)
        if goal in self.lines:
            return self.lines[goal]
        if depth <= 0 or goal in seen:
            return None
        self.n += 1
        if self.n > self.budget or time.time() > self.deadline:
            raise TimeoutError
        seen = seen | {goal}
        for name, r in self.rules.items():
            if r.concl[0] in 'CB':
                continue
            for s in match(r.concl, goal, {}):
                lab = self.apply(name, r, s, depth, seen)
                if lab:
                    return lab
        return self.rewrite(goal, depth, seen)

    def apply(self, name, r, s, depth, seen):
        refs = []
        for h in r.hyps:
            hs = self.fill_from_lines(h, s)
            if hs is None:
                return None
            s, inst = hs
            lab = self.prove(inst, depth - 1, seen)
            if lab is None:
                return None
            refs.append(lab)
        from kernel import variables
        if any(v not in s for v in r.vars):
            return None
        sub = {v: s[v] for v in r.vars}
        out = subst(r.concl, sub)
        return self.emit(name, sub, refs, out)

    def fill_from_lines(self, h, s):
        from kernel import variables
        if all(v in s for v in variables(h)):
            return s, subst(h, {k: v for k, v in s.items()})
        for line in list(self.lines):
            for t in match(h, line, s):
                return t, line
        return None

    def rewrite(self, goal, depth, seen):
        """goal = P[B]; find eq(A, B) and prove P[A]; then eq.subst gives P[B]."""
        if 'eq.subst' not in RULES_FULL:
            return None
        for b in subterms(goal):
            for name, r in self.eqs:
                eq_l, eq_r = eq_sides(r.concl)
                for flipped, (src, dst) in ((False, (eq_l, eq_r)), (True, (eq_r, eq_l))):
                    for s in match(dst, b, {}):
                        for t in self.complete(r, s):
                            a = subst(src, t)
                            if a == b:
                                continue
                            ctx = abstract(goal, b)
                            try:
                                pa = canon(fill(ctx, a))
                            except Rejected:
                                continue
                            if pa in seen:
                                continue
                            lab_eq = self.apply(name, r, t, depth, seen)
                            if lab_eq is None:
                                continue
                            if flipped:                     # the rule gave eq(b, a): turn it round
                                if 'eq.symm' not in RULES_FULL:
                                    continue
                                from kernel import app
                                lab_eq = self.emit('eq.symm', {'A': b, 'B': a}, [lab_eq], canon(app('eq', [a, b])))
                            lab_pa = self.prove(pa, depth - 1, seen)
                            if lab_pa is None:
                                continue
                            sub = {'A': a, 'B': b, 'P': ctx}
                            return self.emit('eq.subst', sub, [lab_eq, lab_pa], goal)
        return None

    def complete(self, r, s):
        from kernel import variables
        missing = [v for v in r.vars if v not in s]
        if not missing:
            yield s
            return
        # bind the rest from hypotheses that match known lines
        for h in r.hyps:
            for line in list(self.lines):
                for t in match(h, line, s):
                    if all(v in t for v in r.vars):
                        yield t


RULES_FULL = {}


def is_eq(node):
    from kernel import unapp
    u = unapp(node)
    return u is not None and u[0] == 'eq' and len(u[1]) == 2


def eq_sides(node):
    from kernel import unapp
    return unapp(node)[1]


def subterms(node, acc=None):
    """Rewrite targets: defined-function terms first, then data placements (no marks among their petals)."""
    acc = [] if acc is None else acc
    _subterms(node, acc)
    return sorted(acc, key=lambda x: (x[0] != 'F', len(str(x))))


def _subterms(node, acc):
    if node[0] == 'F' and node not in acc:
        acc.append(node)
    if node[0] == 'P' and node not in acc and not any(c[0] == 'A' for c in node[1]):
        acc.append(node)
    if node[0] == 'P':
        for c in node[1]:
            _subterms(c, acc)
    elif node[0] == 'F':
        for a in node[2]:
            _subterms(a, acc)
    elif node[0] == 'U':
        _subterms(node[1], acc)
    return acc


def _unused(node, acc=None):
    acc = [] if acc is None else acc
    if node[0] in 'FP' and node not in acc:
        acc.append(node)
    if node[0] == 'P':
        for c in node[1]:
            subterms(c, acc)
    elif node[0] == 'F':
        for a in node[2]:
            subterms(a, acc)
    elif node[0] == 'U':
        subterms(node[1], acc)
    return acc


def abstract(node, b):
    """node with every occurrence of the subterm b replaced by the hole _0."""
    if node == b:
        return ('H', 0)
    k = node[0]
    if k == 'P':
        return P(abstract(c, b) for c in node[1])
    if k == 'F':
        return ('F', node[1], tuple(abstract(a, b) for a in node[2]))
    if k == 'U':
        return ('U', abstract(node[1], b))
    return node


def prove_theorem(world, name, hyps, concl, depth=6, budget=20000, seconds=15):
    """Search; on success check with the kernel and return the steps."""
    RULES_FULL.clear()
    RULES_FULL.update(world.rules)
    srch = Search(world.rules, hyps, depth, budget, seconds)
    try:
        lab = srch.prove(concl)
    except TimeoutError:
        return None, srch.n
    if lab is None:
        return None, srch.n
    steps = srch.steps
    if not steps or steps[-1][0] != lab:
        steps = steps + []
    check_theorem(name, hyps, concl, steps, world.rules)
    return steps, srch.n


def fmt_steps(steps):
    out = []
    for l, rule, sub, refs in steps:
        vals = '; '.join(f"{k} := {('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)}" for k, v in sub.items())
        out.append(f"  {l}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
    return '\n'.join(out)


if __name__ == '__main__':
    from n import World
    from serial import numeral
    from syntax import parse_pattern
    import argparse
    ap = argparse.ArgumentParser(description="search for an N1 proof; the kernel checks what is found")
    ap.add_argument('module')
    ap.add_argument('goal')
    ap.add_argument('--hyp', action='append', default=[])
    ap.add_argument('--depth', type=int, default=6)
    a = ap.parse_args()
    w = World(quiet=True)
    w.load(a.module)
    hyps = [parse_pattern(h, numeral) for h in a.hyp]
    goal = parse_pattern(a.goal, numeral)
    steps, n = prove_theorem(w, 'goal', hyps, goal, a.depth)
    if steps is None:
        print(f"no proof found ({n} goals tried)")
        sys.exit(1)
    print(f"proof found ({n} goals tried), checked by the kernel:")
    print(fmt_steps(steps))
