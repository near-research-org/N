"""Automatic prover (untrusted): search, normalization and induction; the kernel re-checks every theorem.

prove(world, name, hyps, goal) tries, in order:
  1. backward search over the rules (tactics/search.py);
  2. for an equation, normalizing both sides with the definitional equations (tactics/normalize.py);
  3. induction on a variable: tick induction when a hypothesis says tick(v), otherwise petal induction.
     Base and step become their own theorems and are proved recursively.
It returns .n text for the theorems it proved (auxiliaries first). Each is checked by the kernel and loaded
into the world before the next is attempted, so later steps can cite earlier ones.
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import P, Rejected, Rule, app, canon, check_theorem, fill, show, unapp, variables   # noqa: E402
import normalize as nz                                                                         # noqa: E402
import search as sr                                                                            # noqa: E402


def eq_rules(world):
    """Definitional equations to rewrite with: unconditional or conditional eq rules that shrink or recurse."""
    out = []
    for name, r in world.rules.items():
        u = unapp(r.concl) if r.concl[0] == 'P' else None
        if not u or u[0] != 'eq' or len(u[1]) != 2 or r.fresh or any(h[0] == 'R' for h in r.hyps):
            continue
        l, rr = u[1]
        if l == rr or l[0] != 'F':
            continue                                   # rewrite only from a defined-function term
        if r.layer == "theorem" and size(rr) > size(l):
            continue                                   # theorems only when they shrink
        out.append(name)
    return out


def size(x):
    return len(str(x))


class Prover:
    def __init__(self, world, budget_depth=3):
        self.w, self.texts, self.depth = world, [], budget_depth

    def add(self, name, hyps, concl, steps):
        uses = check_theorem(name, hyps, concl, steps, self.w.rules)
        self.w.rules[name] = Rule(name, hyps, concl, 'theorem', proof=steps, uses=uses, source='prove')
        self.texts.append(theorem_text(name, hyps, concl, steps))
        return name

    def prove(self, name, hyps, goal, depth=None):
        depth = self.depth if depth is None else depth
        hyps = [canon(h) for h in hyps]
        goal = canon(goal)
        # 1. search
        try:
            steps, _ = sr.prove_theorem(self.w, name, hyps, goal, depth=3, budget=1500, seconds=2)
        except Rejected:
            steps = None
        if steps:
            return self.add(name, hyps, goal, steps)
        # 2. normalize an equation
        u = unapp(goal) if goal[0] == 'P' else None
        if u and u[0] == 'eq' and len(u[1]) == 2:
            pr = nz.Prover(self.w, eq_rules(self.w), hyps, 'n')
            try:
                pr.prove_eq(*u[1])
                return self.add(name, hyps, goal, pr.steps)
            except (RuntimeError, Rejected):
                pass
        if depth <= 0:
            return None
        # 3. induction on a variable
        for v, kind in sorted(variables(goal).items()):
            if kind != 'V':
                continue
            ctx = abstract_var(goal, v)
            if any(h == app('tick', [('V', v)]) for h in hyps) and 'tick.induct' in self.w.rules:
                got = self.tick_induct(name, hyps, goal, v, ctx, depth)
            elif not any(v in variables(h) for h in hyps) and 'petal.induct' in self.w.rules:
                got = self.petal_induct(name, hyps, goal, v, ctx, depth)
            else:
                got = None
            if got:
                return got
        return None

    def petal_induct(self, name, hyps, goal, v, ctx, depth):
        base = canon(fill(ctx, P([])))
        Y, Xs = ('V', 'Yi'), ('S', 'Xsi')
        ih_y, ih_x = canon(fill(ctx, Y)), canon(fill(ctx, P([Xs])))
        step_goal = canon(fill(ctx, P([Xs, Y])))
        if self.prove(name + '.base', hyps, base, depth - 1) is None:
            return None
        if self.prove(name + '.step', [ih_y, ih_x] + hyps, step_goal, depth - 1) is None:
            return None
        extras = [f"h{i+1}" for i in range(len(hyps))]
        steps = [('1', name + '.base', {x: ('V', x) if k == 'V' else ([('S', x)] if k == 'S' else ('B', x))
                                        for x, k in self.w.rules[name + '.base'].vars.items()}, extras),
                 ('2', 'petal.induct', {'P': ctx, 'Y': Y, 'Xs': [Xs], 'Z': ('V', v)},
                  ['1', (name + '.step', extras) if extras else name + '.step'])]
        return self.add(name, hyps, goal, steps)

    def tick_induct(self, name, hyps, goal, v, ctx, depth):
        T = ('V', 'Ti')
        others = [h for h in hyps if h != app('tick', [('V', v)])]
        base = canon(fill(ctx, P([])))
        step_goal = canon(fill(ctx, P([T])))
        if self.prove(name + '.base', others, base, depth - 1) is None:
            return None
        if self.prove(name + '.step', [canon(fill(ctx, T)), app('tick', [T])] + others, step_goal, depth - 1) is None:
            return None
        idx = {canon(h): f"h{i+1}" for i, h in enumerate(hyps)}
        extras = [idx[canon(h)] for h in others]
        steps = [('1', name + '.base', {x: ('V', x) if k == 'V' else ([('S', x)] if k == 'S' else ('B', x))
                                        for x, k in self.w.rules[name + '.base'].vars.items()}, extras),
                 ('2', 'tick.induct', {'P': ctx, 'T': T, 'Z': ('V', v)},
                  ['1', (name + '.step', extras) if extras else name + '.step', idx[app('tick', [('V', v)])]])]
        return self.add(name, hyps, goal, steps)


def abstract_var(node, var):
    k = node[0]
    if k == 'V' and node[1] == var:
        return ('H', 0)
    if k == 'P':
        return P(abstract_var(c, var) for c in node[1])
    if k == 'F':
        return ('F', node[1], tuple(abstract_var(a, var) for a in node[2]))
    if k == 'U':
        return ('U', abstract_var(node[1], var))
    return node


def theorem_text(name, hyps, concl, steps):
    head = f"theorem {name}: {', '.join(show(h) for h in hyps)} |- {show(concl)}" if hyps else f"theorem {name}: |- {show(concl)}"
    body = []
    for l, rule, sub, refs in steps:
        vals = '; '.join(f"{k} := {('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)}"
                         for k, v in sub.items())
        rs = [(f"{r[0]}[{', '.join(r[1])}]" if isinstance(r, tuple) else r) for r in refs]
        body.append(f"  {l}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(rs)})" if rs else ''))
    return head + "\nproof\n" + '\n'.join(body) + "\nqed"
