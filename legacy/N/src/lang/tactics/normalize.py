"""Equational normalizer (untrusted): rewrite with oriented equations, emit N1 steps the kernel checks.

normalize(t) proves eq(t, nf) by eq.refl and a chain of Leibniz steps (eq.subst with the context eq(t, _)).
prove_eq(L, R) normalizes both sides and joins them with eq.symm and eq.trans.
Rewrite rules: rules or theorems whose conclusion is eq(l, r), used left to right; their hypotheses must be
lines already present (conditions such as tick(Z)). Hypothesis lines eq(l, r) can be used too (an
induction hypothesis). Rewriting is innermost first.
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import app, canon, fill, show, subst, unapp          # noqa: E402
from search import abstract, match                               # noqa: E402


def eq_parts(node):
    u = unapp(node)
    if u and u[0] == 'eq' and len(u[1]) == 2:
        return u[1]
    return None


class Prover:
    def __init__(self, world, rule_names, hyps, prefix='n'):
        self.w, self.prefix = world, prefix
        self.rules = [(n, world.rules[n]) for n in rule_names]
        self.lines = {canon(h): f"h{i+1}" for i, h in enumerate(hyps)}
        self.steps = []
        self.line_eqs = []                    # (label, l, r) from hypothesis lines eq(l, r)
        for h, lab in self.lines.items():
            p = eq_parts(h)
            if p:
                self.line_eqs.append((lab, p[0], p[1]))

    def emit(self, rule, sub, refs, out, force=False):
        out = canon(out)
        if out in self.lines and not force:
            return self.lines[out]
        lab = f"{self.prefix}{len(self.steps) + 1}"
        self.steps.append((lab, rule, sub, list(refs)))
        self.lines[out] = lab
        return lab

    def find(self, term):
        """Innermost subterm with a rewrite: (eq_line_label, l, r)."""
        for sub in inner_first(term):
            for lab, l, r in self.line_eqs:
                if sub == l:
                    return lab, l, r
            for name, rule in self.rules:
                p = eq_parts(rule.concl)
                if not p:
                    continue
                for s in match(p[0], sub, {}):
                    if any(v not in s for v in rule.vars):
                        continue
                    refs, ok = [], True
                    for h in rule.hyps:
                        hi = canon(subst(h, s))
                        if hi not in self.lines:
                            ok = False
                            break
                        refs.append(self.lines[hi])
                    if not ok:
                        continue
                    sub_vals = {v: s[v] for v in rule.vars}
                    l, r = canon(subst(p[0], sub_vals)), canon(subst(p[1], sub_vals))
                    if l == r:
                        continue
                    lab = self.emit(name, sub_vals, refs, app('eq', [l, r]))
                    return lab, l, r
        return None

    def normalize(self, t0, limit=200):
        t0 = canon(t0)
        cur_line = self.emit('eq.refl', {'A': t0}, [], app('eq', [t0, t0]))
        cur = t0
        for _ in range(limit):
            f = self.find(cur)
            if f is None:
                return cur, cur_line
            lab, l, r = f
            ctx = abstract(cur, l)
            new = canon(fill(ctx, r))
            cur_line = self.emit('eq.subst', {'A': l, 'B': r, 'P': app('eq', [t0, ctx])}, [lab, cur_line],
                                 app('eq', [t0, new]))
            cur = new
        raise RuntimeError("normalization did not stop")

    def prove_eq(self, L, R):
        L, R = canon(L), canon(R)
        nl, ll = self.normalize(L)
        nr, lr = self.normalize(R)
        if nl != nr:
            raise RuntimeError(f"normal forms differ:\n  {show(nl)}\n  {show(nr)}")
        sym = self.emit('eq.symm', {'A': R, 'B': nr}, [lr], app('eq', [nr, R]))
        return self.emit('eq.trans', {'A': L, 'B': nl, 'C': R}, [ll, sym], app('eq', [L, R]), force=True)


def inner_first(term):
    out = []

    def go(x):
        if x[0] == 'F':
            for a in x[2]:
                go(a)
        elif x[0] == 'P':
            for c in x[1]:
                go(c)
        elif x[0] == 'U':
            go(x[1])
        if x[0] in 'FP':
            out.append(x)
    go(term)
    return out


def fmt(steps):
    lines = []
    for l, rule, sub, refs in steps:
        vals = '; '.join(f"{k} := {('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)}"
                         for k, v in sub.items())
        lines.append(f"  {l}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
    return '\n'.join(lines)
