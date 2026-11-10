"""Write equational N1 proofs (untrusted helper; the kernel checks the result).

    pf = Proof(world, hyps)            hyps: pattern texts; lines h1, h2, ...
    l = pf.step(rule, {var: text}, refs)          a rule step; returns its label (its statement is computed)
    c = pf.chain('term')                          start a chain eq(term, term)
    c.rw(label)                                   rewrite with the line eq(a, b): every a in the current term -> b
    c.rw(label, back=True)                        rewrite b -> a
    pf.join(c1, c2)                               from eq(L, X) and eq(R, X) conclude eq(L, R)
    pf.text(name, concl)                          the theorem as .n text
"""
import os
import sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import app, canon, fill, show, subst, unapp          # noqa: E402
from search import abstract                                      # noqa: E402
from serial import numeral                                       # noqa: E402
from syntax import parse_pattern                                 # noqa: E402


def T(text):
    return parse_pattern(text, numeral)


class Proof:
    def __init__(self, world, hyps):
        self.w, self.steps, self.n = world, [], 0
        self.hyps = [T(h) if isinstance(h, str) else canon(h) for h in hyps]
        self.lines = {f"h{i + 1}": h for i, h in enumerate(self.hyps)}

    def step(self, rule, sub, refs=()):
        sub = {k: ([y for x in v for y in (T(f'({x})')[1] if isinstance(x, str) else [x])] if isinstance(v, list)
                   else (T(v) if isinstance(v, str) else v)) for k, v in sub.items()}
        r = self.w.rules[rule]
        self.n += 1
        lab = f"c{self.n}"
        self.steps.append((lab, rule, sub, list(refs)))
        self.lines[lab] = canon(subst(r.concl, sub))
        return lab

    def eq_parts(self, lab):
        u = unapp(self.lines[lab])
        assert u and u[0] == 'eq', show(self.lines[lab])
        return u[1]

    def chain(self, start):
        return Chain(self, T(start) if isinstance(start, str) else canon(start))

    def symm(self, lab):
        a, b = self.eq_parts(lab)
        return self.step('eq.symm', {'A': a, 'B': b}, [lab])

    def join(self, c1, c2):
        s = self.symm(c2.line)
        return self.step('eq.trans', {'A': c1.start, 'B': c1.cur, 'C': c2.start}, [c1.line, s])

    def text(self, name, concl):
        hs = ', '.join(show(h) for h in self.hyps)
        head = f"theorem {name}: {hs} |- {concl}" if hs else f"theorem {name}: |- {concl}"
        body = []
        for lab, rule, sub, refs in self.steps:
            vals = '; '.join(f"{k} := {('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)}"
                             for k, v in sub.items())
            rs = [(f"{r[0]}[{', '.join(r[1])}]" if isinstance(r, tuple) else r) for r in refs]
            body.append(f"  {lab}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(rs)})" if rs else ''))
        return head + "\nproof\n" + '\n'.join(body) + "\nqed\n"


class Chain:
    def __init__(self, pf, start):
        self.pf, self.start, self.cur = pf, start, start
        self.line = pf.step('eq.refl', {'A': start})

    def rw(self, lab, back=False):
        a, b = self.pf.eq_parts(lab)
        if back:
            lab = self.pf.symm(lab)
            a, b = b, a
        ctx = abstract(self.cur, a)
        assert ctx != self.cur, f"{show(a)} not in {show(self.cur)}"
        new = canon(fill(ctx, b))
        self.line = self.pf.step('eq.subst', {'A': a, 'B': b, 'P': app('eq', [self.start, ctx])}, [lab, self.line])
        self.cur = new
        return self
