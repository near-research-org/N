#!/usr/bin/env python3
"""The exact bridge between N1's ticks and set.mm's natural numbers. Writes src/lang/lib/bridge_nat.n.

    python3 -B loop/bridge_nat.py

img sends a tick to a set.mm class: img(()) is 1 and img((T)) is img(T) + 1. Everything is proved by N1's kernel
from N1's own rules and set.mm's checked theorems (lib/mm_nat.n), except one rule:
    bridge.eq: wceq(img(X), img(Y)) |- eq(X, Y)
"set.mm never proves two different ticks equal": that set.mm is consistent and img is one to one. A rule
of this kind cannot be proved inside N1, since it says what another system's proofs mean (Godel), so it is
the one assumption, recorded as layer import. The other direction (equal ticks have equal images) is proved.
With it, every set.mm theorem about natural numbers applies to ticks, and an equation set.mm proves
between images comes back as a native equation. The demonstrations at the end pull times.comm,
times.assoc and the distributive laws back from set.mm: N1's native library did not have them.
"""
import os, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(20000)
from kernel import app, canon, show, subst, unapp       # noqa: E402
from n import World                                    # noqa: E402
from search import match                                # noqa: E402

w = World(quiet=True)
w.load('nat_thm')
w.load('mm_nat')
R = w.rules
HOLE = ('H', 0)
E = ('P', ())
def S(t): return ('P', (t,))
def V(n): return ('V', n)
def F(f, *a): return ('F', f, tuple(a))
def img(t): return F('img', t)
def c(name): return app(name, [])
ONE, PLUS, MUL, CN, CC = c('c1'), c('caddc'), c('cmul'), c('cn'), c('cc')
def co(a, b, f): return app('co', [a, b, f])
def wceq(a, b): return app('wceq', [a, b])
def wcel(a, b): return app('wcel', [a, b])
def eq(a, b): return app('eq', [a, b])
def tick(a): return app('tick', [a])
def plus(a, b): return F('plus', a, b)
def times(a, b): return F('times', a, b)


class Pf:
    """One theorem's proof: lines are kept by statement, so a line already proved is reused."""
    def __init__(self, name, hyps, concl):
        name = name if name.startswith('bridge.') else 'bridge.' + name
        self.name, self.hyps, self.concl = name, [canon(h) for h in hyps], canon(concl)
        self.lines = {h: f'h{i + 1}' for i, h in enumerate(self.hyps)}
        self.steps = []

    def emit(self, rule, sub, refs, out):
        out = canon(out)
        if out in self.lines:
            return self.lines[out]
        lab = f's{len(self.steps) + 1}'
        self.steps.append((lab, rule, sub, refs))
        self.lines[out] = lab
        return lab

    def use(self, rule, sub, essential=()):
        """Cite a rule or theorem: syntax hypotheses (class, wff) are proved here, the rest come in order."""
        r = R[rule] if rule in R else THM[rule]
        refs, ess = [], list(essential)
        for h in r.hyps:
            hi = canon(subst(h, sub))
            u = unapp(hi) if hi[0] == 'P' else None
            if u and u[0] in ('class', 'wff') and len(u[1]) == 1:
                refs.append(self.syn(hi))
            else:
                lab = ess.pop(0)
                refs.append(lab)
        return self.emit(rule, sub, refs, subst(r.concl, sub))

    def syn(self, j):
        if j in self.lines:
            return self.lines[j]
        kind, (t,) = unapp(j)
        if t[0] == 'F' and t[1] == 'img':
            return self.emit('img.class', {'X': t[2][0]}, [], j)
        for name in SYNTAX.get((kind, head(t)), ()):
            r = R[name]
            for s in match(r.concl, j, {}):
                if all(v in s for v in r.vars):
                    refs = [self.syn(canon(subst(h, s))) for h in r.hyps]
                    return self.emit(name, {v: s[v] for v in r.vars}, refs, j)
        raise RuntimeError(f"no syntax proof of {show(j)}")

    def rw(self, line, stmt_ctx, l, r, eqline):
        """From line P[l] and eqline eq(l, r), the line P[r]; stmt_ctx is P with the hole."""
        from kernel import fill
        return self.emit('eq.subst', {'A': l, 'B': r, 'P': stmt_ctx}, [eqline, line], fill(stmt_ctx, r))

    def symm(self, eqline, a, b):
        return self.emit('eq.symm', {'A': a, 'B': b}, [eqline], eq(b, a))

    def text(self):
        def val(v):
            return ('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)
        out = [f"theorem {self.name}: {', '.join(show(h) for h in self.hyps)}{' ' if self.hyps else ''}|- {show(self.concl)}",
               "proof"]
        for lab, rule, sub, refs in self.steps:
            sv = '; '.join(f"{k} := {val(v)}" for k, v in sub.items())
            out.append(f"  {lab}: {rule}" + (f" {{{sv}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
        assert self.concl in self.lines, f"{self.name}: conclusion not reached"
        if self.lines[self.concl] != (self.steps[-1][0] if self.steps else None):
            out.append(f"  z: mm.restate {{X := {show(self.concl)}}} ({self.lines[self.concl]})")
        return out + ["qed", ""]


def head(t):
    u = unapp(t) if t[0] == 'P' else None
    return u[0] if u else None


SYNTAX = {}
for n, r in R.items():
    if r.layer == 'metamath' and not r.fresh:
        u = unapp(r.concl) if r.concl[0] == 'P' else None
        if u and u[0] in ('class', 'wff') and len(u[1]) == 1 and head(u[1][0]):
            SYNTAX.setdefault((u[0], head(u[1][0])), []).append(n)


class Thm:                                   # a theorem of this module, citable by later ones
    def __init__(self, hyps, concl, vars_):
        self.hyps, self.concl, self.vars = hyps, concl, vars_
THM, OUT = {}, []
def add(pf, vars_):
    OUT.extend(pf.text())
    THM[pf.name] = Thm(pf.hyps, pf.concl, vars_)
    return pf.name

A, B, T, Z = V('A'), V('B'), V('T'), V('Z')
head_lines = [
    "-- Generated by loop/bridge_nat.py: the exact bridge between N1's ticks and set.mm's natural numbers.",
    "-- img sends a tick to a set.mm class (img(()) = 1, img((T)) = img(T) + 1). Every theorem below is checked",
    "-- by N1's kernel from N1's rules and set.mm's checked theorems (lib/mm_nat.n). One rule is assumed:",
    "-- bridge.eq, that set.mm never proves two different ticks equal (set.mm is consistent and img is one to",
    "-- one). It says what another system's proofs mean, so it cannot be proved inside N1; it is layer import.",
    "module bridge_nat", "uses nat_thm mm_nat", "function img", "",
    "rule img.one (library): |- eq(img(()), c1())",
    "rule img.next (library): |- eq(img((T)), co(img(T), c1(), caddc()))",
    "rule img.class (library): |- class(img(X))",
    "rule bridge.eq (import): wceq(img(X), img(Y)) |- eq(X, Y)", ""]
R['img.one'] = type('r', (), {'hyps': [], 'concl': canon(eq(img(E), ONE)), 'vars': {}})
R['img.next'] = type('r', (), {'hyps': [], 'concl': canon(eq(img(S(T)), co(img(T), ONE, PLUS))), 'vars': {'T': 'V'}})
R['img.class'] = type('r', (), {'hyps': [], 'concl': canon(app('class', [img(V('X'))])), 'vars': {'X': 'V'}})
R['bridge.eq'] = type('r', (), {'hyps': [canon(wceq(img(V('X')), img(V('Y'))))], 'concl': canon(eq(V('X'), V('Y'))), 'vars': {'X': 'V', 'Y': 'V'}})


def induct(name, P, base_pf, step_pf, extra, vars_):
    """tick.induct over Z: base_pf proves P[()], step_pf proves P[T], tick(T), extra |- P[(T)]."""
    from kernel import fill
    add(base_pf, vars_); add(step_pf, vars_ | {'T'})
    hyps = [tick(Z)] + extra
    pf = Pf(name, hyps, fill(P, Z))
    name = pf.name
    ex = [f'h{i + 2}' for i in range(len(extra))]
    b = pf.emit(base_pf.name, {v: V(v) for v in sorted(vars_)}, ex, fill(P, E))
    st = step_pf.name + (f"[{', '.join(ex)}]" if ex else '')
    pf.emit('tick.induct', {'P': P, 'T': T, 'Z': Z}, [b, st, 'h1'], fill(P, Z))
    return add(pf, vars_ | {'Z'})


def subZ(t, z):
    return canon(subst(t, {'Z': z}))


# ---- closure: sums and products of ticks are ticks ----
P = tick(plus(A, HOLE))
b = Pf('tick.plus.base', [tick(A)], tick(plus(A, E)))
x = b.emit('tick.next', {'T': A}, ['h1'], tick(S(A)))
e = b.emit('plus.one', {'A': A}, [], eq(plus(A, E), S(A)))
e2 = b.symm(e, plus(A, E), S(A))
b.rw(x, tick(HOLE), S(A), plus(A, E), e2)
s = Pf('tick.plus.step', [tick(plus(A, T)), tick(T), tick(A)], tick(plus(A, S(T))))
x = s.emit('tick.next', {'T': plus(A, T)}, ['h1'], tick(S(plus(A, T))))
e = s.emit('plus.next', {'A': A, 'B': T}, [], eq(plus(A, S(T)), S(plus(A, T))))
e2 = s.symm(e, plus(A, S(T)), S(plus(A, T)))
s.rw(x, tick(HOLE), S(plus(A, T)), plus(A, S(T)), e2)
induct('tick.plus', P, b, s, [tick(A)], {'A'})

P = tick(times(A, HOLE))
b = Pf('tick.times.base', [tick(A)], tick(times(A, E)))
e = b.emit('times.one', {'A': A}, [], eq(times(A, E), A))
e2 = b.symm(e, times(A, E), A)
b.rw('h1', tick(HOLE), A, times(A, E), e2)
s = Pf('tick.times.step', [tick(times(A, T)), tick(T), tick(A)], tick(times(A, S(T))))
x = s.emit('bridge.tick.plus', {'A': times(A, T), 'Z': A}, ['h3', 'h1'], tick(plus(times(A, T), A)))
e = s.emit('times.next', {'A': A, 'B': T}, [], eq(times(A, S(T)), plus(times(A, T), A)))
e2 = s.symm(e, times(A, S(T)), plus(times(A, T), A))
s.rw(x, tick(HOLE), plus(times(A, T), A), times(A, S(T)), e2)
induct('tick.times', P, b, s, [tick(A)], {'A'})

# ---- every image is a natural number, and so a complex number ----
P = wcel(img(HOLE), CN)
b = Pf('img.nn.base', [], wcel(img(E), CN))
x = b.emit('mm.1nn', {}, [], wcel(ONE, CN))
e = b.emit('img.one', {}, [], eq(img(E), ONE))
e2 = b.symm(e, img(E), ONE)
b.rw(x, wcel(HOLE, CN), ONE, img(E), e2)
s = Pf('img.nn.step', [wcel(img(T), CN), tick(T)], wcel(img(S(T)), CN))
imp = s.use('mm.peano2nn', {'A': img(T)})
x = s.use('mm.ax_mp', {'Ph': wcel(img(T), CN), 'Ps': wcel(co(img(T), ONE, PLUS), CN)}, ['h1', imp])
e = s.emit('img.next', {'T': T}, [], eq(img(S(T)), co(img(T), ONE, PLUS)))
e2 = s.symm(e, img(S(T)), co(img(T), ONE, PLUS))
s.rw(x, wcel(HOLE, CN), co(img(T), ONE, PLUS), img(S(T)), e2)
induct('img.nn', P, b, s, [], set())

pf = Pf('img.cn', [tick(A)], wcel(img(A), CC))
n = pf.emit('bridge.img.nn', {'Z': A}, ['h1'], wcel(img(A), CN))
imp = pf.use('mm.nncn', {'A': img(A)})
pf.use('mm.ax_mp', {'Ph': wcel(img(A), CN), 'Ps': wcel(img(A), CC)}, [n, imp])
add(pf, {'A'})

# ---- equal ticks have equal images (proved: this direction needs no assumption) ----
pf = Pf('img.eq', [eq(A, B)], wceq(img(A), img(B)))
x = pf.use('mm.eqid', {'A': img(A)})
pf.rw(x, wceq(img(A), img(HOLE)), A, B, 'h1')
add(pf, {'A', 'B'})

def cn(pf, t):          # wcel(img(t), cc) for a tick term t built from variables, plus and times
    return pf.emit('bridge.img.cn', {'A': t}, [tk(pf, t)], wcel(img(t), CC))
def tk(pf, t):
    if t in pf.lines.values():
        pass
    j = canon(tick(t))
    if j in pf.lines:
        return pf.lines[j]
    if t[0] == 'F' and t[1] in ('plus', 'times'):
        a, b_ = t[2]
        return pf.emit('bridge.tick.' + t[1], {'A': a, 'Z': b_}, [tk(pf, b_), tk(pf, a)], j)
    raise RuntimeError(f"no tick proof of {show(t)}")

# ---- the image of a sum is the sum of the images ----
P = wceq(img(plus(A, HOLE)), co(img(A), img(HOLE), PLUS))
b = Pf('img.plus.base', [tick(A)], wceq(img(plus(A, E)), co(img(A), img(E), PLUS)))
X = co(img(A), ONE, PLUS)
x = b.use('mm.eqid', {'A': X})
e = b.emit('img.next', {'T': A}, [], eq(img(S(A)), X))
x = b.rw(x, wceq(HOLE, X), X, img(S(A)), b.symm(e, img(S(A)), X))
e = b.emit('plus.one', {'A': A}, [], eq(plus(A, E), S(A)))
x = b.rw(x, wceq(img(HOLE), X), S(A), plus(A, E), b.symm(e, plus(A, E), S(A)))
e = b.emit('img.one', {}, [], eq(img(E), ONE))
b.rw(x, wceq(img(plus(A, E)), co(img(A), HOLE, PLUS)), ONE, img(E), b.symm(e, img(E), ONE))
s = Pf('img.plus.step', [wceq(img(plus(A, T)), co(img(A), img(T), PLUS)), tick(T), tick(A)],
       wceq(img(plus(A, S(T))), co(img(A), img(S(T)), PLUS)))
L, M = img(plus(A, T)), co(img(A), img(T), PLUS)
a1 = s.use('mm.oveq1i', {'A': L, 'B': M, 'C': ONE, 'F': PLUS}, ['h1'])          # L + 1 = (A' + T') + 1
ca, ct = cn(s, A), cn(s, T)
c1 = s.emit('mm.ax_1cn', {}, [], wcel(ONE, CC))
a2 = s.use('mm.addassi', {'A': img(A), 'B': img(T), 'C': ONE}, [ca, ct, c1])   # (A' + T') + 1 = A' + (T' + 1)
x = s.use('mm.eqtri', {'A': co(L, ONE, PLUS), 'B': co(M, ONE, PLUS), 'C': co(img(A), co(img(T), ONE, PLUS), PLUS)}, [a1, a2])
RHS = co(img(A), co(img(T), ONE, PLUS), PLUS)
e = s.emit('img.next', {'T': plus(A, T)}, [], eq(img(S(plus(A, T))), co(L, ONE, PLUS)))
x = s.rw(x, wceq(HOLE, RHS), co(L, ONE, PLUS), img(S(plus(A, T))), s.symm(e, img(S(plus(A, T))), co(L, ONE, PLUS)))
e = s.emit('plus.next', {'A': A, 'B': T}, [], eq(plus(A, S(T)), S(plus(A, T))))
x = s.rw(x, wceq(img(HOLE), RHS), S(plus(A, T)), plus(A, S(T)), s.symm(e, plus(A, S(T)), S(plus(A, T))))
e = s.emit('img.next', {'T': T}, [], eq(img(S(T)), co(img(T), ONE, PLUS)))
s.rw(x, wceq(img(plus(A, S(T))), co(img(A), HOLE, PLUS)), co(img(T), ONE, PLUS), img(S(T)), s.symm(e, img(S(T)), co(img(T), ONE, PLUS)))
induct('img.plus', P, b, s, [tick(A)], {'A'})

# ---- the image of a product is the product of the images ----
P = wceq(img(times(A, HOLE)), co(img(A), img(HOLE), MUL))
b = Pf('img.times.base', [tick(A)], wceq(img(times(A, E)), co(img(A), img(E), MUL)))
ca = cn(b, A)
x = b.use('mm.mulridi', {'A': img(A)}, [ca])                                     # A' x 1 = A'
x = b.use('mm.eqcomi', {'A': co(img(A), ONE, MUL), 'B': img(A)}, [x])          # A' = A' x 1
e = b.emit('times.one', {'A': A}, [], eq(times(A, E), A))
x = b.rw(x, wceq(img(HOLE), co(img(A), ONE, MUL)), A, times(A, E), b.symm(e, times(A, E), A))
e = b.emit('img.one', {}, [], eq(img(E), ONE))
b.rw(x, wceq(img(times(A, E)), co(img(A), HOLE, MUL)), ONE, img(E), b.symm(e, img(E), ONE))
s = Pf('img.times.step', [wceq(img(times(A, T)), co(img(A), img(T), MUL)), tick(T), tick(A)],
       wceq(img(times(A, S(T))), co(img(A), img(S(T)), MUL)))
AT = times(A, T)
p1 = s.emit('bridge.img.plus', {'A': AT, 'Z': A}, [tk(s, A), tk(s, AT)], wceq(img(plus(AT, A)), co(img(AT), img(A), PLUS)))
M = co(img(A), img(T), MUL)
a1 = s.use('mm.oveq1i', {'A': img(AT), 'B': M, 'C': img(A), 'F': PLUS}, ['h1'])   # img(AT) + A' = (A' x T') + A'
x = s.use('mm.eqtri', {'A': img(plus(AT, A)), 'B': co(img(AT), img(A), PLUS), 'C': co(M, img(A), PLUS)}, [p1, a1])
ca, ct = cn(s, A), cn(s, T)
c1 = s.emit('mm.ax_1cn', {}, [], wcel(ONE, CC))
d = s.use('mm.adddii', {'A': img(A), 'B': img(T), 'C': ONE}, [ca, ct, c1])      # A' x (T' + 1) = A' T' + A' x 1
r1 = s.use('mm.mulridi', {'A': img(A)}, [ca])
r2 = s.use('mm.oveq2i', {'A': co(img(A), ONE, MUL), 'B': img(A), 'C': M, 'F': PLUS}, [r1])
d2 = s.use('mm.eqtri', {'A': co(img(A), co(img(T), ONE, PLUS), MUL), 'B': co(M, co(img(A), ONE, MUL), PLUS), 'C': co(M, img(A), PLUS)}, [d, r2])
d3 = s.use('mm.eqcomi', {'A': co(img(A), co(img(T), ONE, PLUS), MUL), 'B': co(M, img(A), PLUS)}, [d2])
RHS = co(img(A), co(img(T), ONE, PLUS), MUL)
x = s.use('mm.eqtri', {'A': img(plus(AT, A)), 'B': co(M, img(A), PLUS), 'C': RHS}, [x, d3])
e = s.emit('times.next', {'A': A, 'B': T}, [], eq(times(A, S(T)), plus(AT, A)))
x = s.rw(x, wceq(img(HOLE), RHS), plus(AT, A), times(A, S(T)), s.symm(e, times(A, S(T)), plus(AT, A)))
e = s.emit('img.next', {'T': T}, [], eq(img(S(T)), co(img(T), ONE, PLUS)))
s.rw(x, wceq(img(times(A, S(T))), co(img(A), HOLE, MUL)), co(img(T), ONE, PLUS), img(S(T)), s.symm(e, img(S(T)), co(img(T), ONE, PLUS)))
induct('img.times', P, b, s, [tick(A)], {'A'})


# ---- pulling set.mm equations back to native ones ----
def mm_of(t):
    if t[0] == 'V':
        return img(t)
    if t[0] == 'F' and t[1] in ('plus', 'times'):
        return co(mm_of(t[2][0]), mm_of(t[2][1]), PLUS if t[1] == 'plus' else MUL)
    raise RuntimeError(show(t))

def expand(pf, t):
    """A line wceq(img(t), mm_of(t))."""
    if t[0] == 'V':
        return pf.use('mm.eqid', {'A': img(t)})
    a, b_ = t[2]
    op = PLUS if t[1] == 'plus' else MUL
    h = pf.emit('bridge.img.' + t[1], {'A': a, 'Z': b_}, [tk(pf, b_), tk(pf, a)], wceq(img(t), co(img(a), img(b_), op)))
    if a[0] == 'V' and b_[0] == 'V':
        return h
    ea, eb = expand(pf, a), expand(pf, b_)
    o = pf.use('mm.oveq12i', {'A': img(a), 'B': mm_of(a), 'C': img(b_), 'D': mm_of(b_), 'F': op}, [ea, eb])
    return pf.use('mm.eqtri', {'A': img(t), 'B': co(img(a), img(b_), op), 'C': mm_of(t)}, [h, o])

def pullback(name, lhs, rhs, vs, mm_rule, mm_sub):
    pf = Pf(name, [tick(V(v)) for v in vs], eq(lhs, rhs))
    cs = [cn(pf, V(v)) for v in vs]
    m = pf.use(mm_rule, mm_sub, cs)                                       # wceq(mm_of(lhs), mm_of(rhs))
    el, er = expand(pf, lhs), expand(pf, rhs)
    x = pf.use('mm.eqtri', {'A': img(lhs), 'B': mm_of(lhs), 'C': mm_of(rhs)}, [el, m])
    er2 = pf.use('mm.eqcomi', {'A': img(rhs), 'B': mm_of(rhs)}, [er])
    x = pf.use('mm.eqtri', {'A': img(lhs), 'B': mm_of(rhs), 'C': img(rhs)}, [x, er2])
    pf.emit('bridge.eq', {'X': lhs, 'Y': rhs}, [x], eq(lhs, rhs))
    return add(pf, set(vs))

C = V('C')
iA, iB, iC = img(A), img(B), img(C)
pullback('times.comm', times(A, B), times(B, A), ['A', 'B'], 'mm.mulcomi', {'A': iA, 'B': iB}) if 'mm.mulcomi' in R else None
pullback('times.assoc', times(times(A, B), C), times(A, times(B, C)), ['A', 'B', 'C'], 'mm.mulassi', {'A': iA, 'B': iB, 'C': iC})
pullback('times.plus.left', times(A, plus(B, C)), plus(times(A, B), times(A, C)), ['A', 'B', 'C'], 'mm.adddii', {'A': iA, 'B': iB, 'C': iC})
pullback('times.plus.right', times(plus(A, B), C), plus(times(A, C), times(B, C)), ['A', 'B', 'C'], 'mm.adddiri', {'A': iA, 'B': iB, 'C': iC})

path = os.path.join(LANG, 'lib', 'bridge_nat.n')
open(path, 'w').write('\n'.join(head_lines + OUT) + '\n')
chk = subprocess.run([sys.executable, '-B', 'n1.py', 'check', 'bridge_nat'], cwd=LANG, capture_output=True, text=True)
lines = (chk.stdout + chk.stderr).strip().splitlines()
print('\n'.join(l for l in lines if 'bridge_nat' in l or 'REJECTED' in l or 'theorem(s)' in l)[-3000:])
