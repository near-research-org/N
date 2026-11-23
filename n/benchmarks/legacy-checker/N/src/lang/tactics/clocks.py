"""Generate lib/clocks.n: arrows with q directions and Parseval on the q-clock, for q = 2..QMAX (untrusted; the
kernel checks every proof). Usage: python3 -B tactics/clocks.py 6 > lib/clocks.n   (8 also checks, in about 12 s)"""
import sys
from math import gcd
import os
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import app, P, show, canon, fill, unapp
from search import abstract
QMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
V = lambda n: ('V', n); F = lambda n, *a: ('F', n, tuple(a)); U = lambda x: ('U', x); E = P([])
mul = lambda a, b: F('mul', a, b)

def merge(xs):
    xs = [x for x in xs]
    if not xs: return E
    if len(xs) == 1: return xs[0]
    return P([U(x) for x in xs])

def parts(t):
    """The G's merged in a component (a single variable, a merge of them, or ())."""
    if t[0] == 'V': return [t]
    return [c[1] for c in t[1]]

out = []
for q in range(2, QMAX + 1):
    tup = lambda *a: app(f'tp{q}', list(a))
    G = [V(f'G{c}') for c in range(q)]
    hyps = ', '.join(f'signs(G{c})' for c in range(q))
    hl = {f'G{c}': f'h{c+1}' for c in range(q)}
    A = [V(f'A{i}') for i in range(q)]; B = [V(f'B{i}') for i in range(q)]
    out.append(f"\n-- ---- the {q}-clock: arrows with {q} directions ----")
    comp_rhs = tup(*[P([U(mul(A[i], B[(k - i) % q])) for i in range(q)]) for k in range(q)])
    out.append(f"rule cmp{q}.def (space): |- eq(cmp{q}({show(tup(*A))}, {show(tup(*B))}), {show(comp_rhs)})")
    out.append(f"rule mrr{q}.def (mirror): |- eq(mrr{q}({show(tup(*A))}), {show(tup(*[A[(-j) % q] for j in range(q)]))})")
    out.append(f"rule enq{q}.def (library): |- eq(enq{q}(Z), cmp{q}(Z, mrr{q}(Z)))")
    out.append(f"rule adq{q}.def (library): |- eq(adq{q}({show(tup(*A))}, {show(tup(*B))}), {show(tup(*[P([U(A[i]), U(B[i])]) for i in range(q)]))})")
    out.append(f"rule nl{q}.zero (space): |- nl{q}({show(tup(*[E]*q))})")
    divs = [g for g in range(1, q) if q % g == 0]
    for g in divs:
        circ = tup(*[V('X') if j % g == 0 else E for j in range(q)])
        out.append(f"rule nl{q}.c{g} (space): nl{q}(T) |- nl{q}(adq{q}(T, {show(circ)}))")
    # rhythms
    Z = []
    for a in range(q):
        comps = [merge([G[c] for c in range(q) if (a * c) % q == i]) for i in range(q)]
        Z.append(tup(*comps))
    T0 = F(f'enq{q}', Z[0])
    for a in range(1, q):
        T0 = F(f'adq{q}', T0, F(f'enq{q}', Z[a]))
    steps = []; cnt = [0]
    def emit(rule, sub, refs):
        cnt[0] += 1; lab = f"s{cnt[0]}"; steps.append((lab, rule, sub, refs)); return lab
    sg_lines = {}
    def sg(term):
        term = canon(term)
        if term in sg_lines: return sg_lines[term]
        if term[0] == 'V': return hl[term[1]]
        ps = parts(term)
        lab = None
        acc = ps[0]; labacc = sg(acc)
        for x in ps[1:]:
            new = canon(P([U(acc), U(x)]))
            lab = emit('signs.union', {'A': acc, 'B': x}, [labacc, sg(x)])
            sg_lines[new] = lab; acc, labacc = new, lab
        return labacc
    st = {'cur': T0, 'line': emit('eq.refl', {'A': T0}, [])}
    def rw(rule, sub, a, b, refs=()):
        a, b = canon(a), canon(b)
        le = emit(rule, sub, list(refs))
        ctxr = abstract(st['cur'], a)
        new = canon(fill(ctxr, b))
        assert new != st['cur'], ('no change', rule, show(a))
        st['line'] = emit('eq.subst', {'A': a, 'B': b, 'P': app('eq', [T0, ctxr])}, [le, st['line']])
        st['cur'] = new
    tp = lambda t: unapp(t)[1]
    for z in Z:
        rw(f'enq{q}.def', {'Z': z}, F(f'enq{q}', z), F(f'cmp{q}', z, F(f'mrr{q}', z)))
    mirs = []
    for z in Z:
        a = tp(z); m = tup(*[a[(-j) % q] for j in range(q)]); mirs.append(m)
        rw(f'mrr{q}.def', {f'A{i}': a[i] for i in range(q)}, F(f'mrr{q}', z), m)
    def compv(x, y):
        a, b = tp(x), tp(y)
        return tup(*[P([U(mul(a[i], b[(k - i) % q])) for i in range(q)]) for k in range(q)])
    ens = []
    for z, m in zip(Z, mirs):
        a, b = tp(z), tp(m)
        sub = {f'A{i}': a[i] for i in range(q)}; sub.update({f'B{i}': b[i] for i in range(q)})
        rw(f'cmp{q}.def', sub, F(f'cmp{q}', z, m), compv(z, m))
        ens.append(canon(compv(z, m)))
    # zeros
    def walkF(t, acc):
        if t[0] == 'F':
            acc.append(t)
            for x in t[2]: walkF(x, acc)
        elif t[0] in 'PU':
            for x in (t[1] if t[0] == 'P' else [t[1]]): walkF(x, acc)
        return acc
    while True:
        muls = [m for m in walkF(st['cur'], []) if m[1] == 'mul' and (m[2][0] == E or m[2][1] == E)]
        if not muls: break
        m = muls[0]
        if m[2][0] == E:
            rw('mul.nil', {'Y': m[2][1]}, m, E)
        else:
            rw('mul.zr', {'X': m[2][0]}, m, E, [sg(m[2][0])])
    # add the energies together
    def addv(x, y):
        a, b = tp(x), tp(y); return tup(*[P([U(a[i]), U(b[i])]) for i in range(q)])
    def find_add(t):
        if t[0] == 'F' and t[1] == f'adq{q}' and t[2][0][0] == 'P' and t[2][1][0] == 'P' and unapp(t[2][0]) and unapp(t[2][1]):
            return t
        if t[0] == 'F':
            for x in t[2]:
                r = find_add(x)
                if r: return r
        return None
    while True:
        t = find_add(st['cur'])
        if not t: break
        a, b = tp(t[2][0]), tp(t[2][1])
        sub = {f'A{i}': a[i] for i in range(q)}; sub.update({f'B{i}': b[i] for i in range(q)})
        rw(f'adq{q}.def', sub, t, addv(t[2][0], t[2][1]))
    # expand mul of merges
    while True:
        muls = [m for m in walkF(st['cur'], []) if m[1] == 'mul' and (len(parts(m[2][0])) > 1 or len(parts(m[2][1])) > 1)]
        if not muls: break
        m = muls[0]; x, y = m[2]
        if len(parts(x)) > 1:
            ps = parts(x); rest = merge(ps[:-1]); last = ps[-1]
            rw('mul.left', {'A': rest, 'B': last, 'Y': y}, m, P([U(mul(rest, y)), U(mul(last, y))]), [sg(last)])
        else:
            ps = parts(y); rest = merge(ps[:-1]); last = ps[-1]
            rw('mul.right', {'X': x, 'B': rest, 'C': last}, m, P([U(mul(x, rest)), U(mul(x, last))]), [sg(x), sg(last)])
    total = st['cur']
    # the expected shape: q x squares at turn 0, and each pair (c, c') g times on the circle of step g = gcd(c - c', q)
    comps = [[] for _ in range(q)]
    for c in range(q):
        comps[0] += [mul(G[c], G[c])] * q
    circles = []
    for c in range(q):
        for c2 in range(q):
            if c == c2: continue
            g = gcd(c - c2, q)
            for _ in range(g):
                circles.append((g, mul(G[c], G[c2])))
    for g, X in circles:
        for j in range(0, q, g):
            comps[j].append(X)
    want = canon(tup(*[P([U(x) for x in cs]) for cs in comps]))
    assert total == want, (q, show(total)[:300], show(want)[:300])
    main = tup(*([P([U(mul(G[c], G[c])) for c in range(q)] * q)] + [E] * (q - 1)))
    Nterm = tup(*[E] * q)
    for g, X in circles:
        Nterm = F(f'adq{q}', Nterm, tup(*[X if j % g == 0 else E for j in range(q)]))
    # the null part: built circle by circle
    nl = emit(f'nl{q}.zero', {}, [])
    acc = tup(*[E] * q)
    for g, X in circles:
        circ = tup(*[X if j % g == 0 else E for j in range(q)])
        nl = emit(f'nl{q}.c{g}', {'T': acc, 'X': X}, [nl])
        acc = F(f'adq{q}', acc, circ)
    # unfold add(main, Nterm) to the same shape
    R0 = F(f'adq{q}', main, Nterm)
    st2 = {'cur': R0, 'line': emit('eq.refl', {'A': R0}, [])}
    def rw2(rule, sub, a, b):
        a, b = canon(a), canon(b)
        le = emit(rule, sub, [])
        ctxr = abstract(st2['cur'], a)
        st2['line'] = emit('eq.subst', {'A': a, 'B': b, 'P': app('eq', [R0, ctxr])}, [le, st2['line']])
        st2['cur'] = canon(fill(ctxr, b))
    while True:
        t = find_add(st2['cur'])
        if not t: break
        a, b = tp(t[2][0]), tp(t[2][1])
        sub = {f'A{i}': a[i] for i in range(q)}; sub.update({f'B{i}': b[i] for i in range(q)})
        rw2(f'adq{q}.def', sub, t, addv(t[2][0], t[2][1]))
    assert st2['cur'] == want, (q, 'rhs')
    l1 = st['line']; l2 = st2['line']
    ls = emit('eq.symm', {'A': R0, 'B': want}, [l2])
    lf = emit('eq.trans', {'A': T0, 'B': want, 'C': R0}, [l1, ls])
    concl = f"eq({show(T0)}, adq{q}({show(main)}, {show(Nterm)}))"
    out.append(f"\n-- Parseval on the {q}-clock: the energies of its {q} rhythms are {q} times its readings' energies, plus a part")
    out.append(f"-- made of evenly spaced arrows (clock{q}.parseval.null)")
    out.append(f"theorem clock{q}.parseval: {hyps} |- {concl}")
    out.append("proof")
    for lab, rule, sub, refs in steps:
        if rule.startswith('nl'):
            continue
        vals = '; '.join(f"{k} := {show(v)}" for k, v in sub.items())
        out.append(f"  {lab}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
    out.append("qed")
    out.append(f"\ntheorem clock{q}.parseval.null: |- nl{q}({show(Nterm)})")
    out.append("proof")
    for lab, rule, sub, refs in steps:
        if rule.startswith('nl'):
            vals = '; '.join(f"{k} := {show(v)}" for k, v in sub.items())
            out.append(f"  {lab}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
    out.append("qed")
    print(f"q={q}: {cnt[0]} steps, {len(circles)} circles", file=sys.stderr)

marks = ' '.join(f'tp{q} nl{q}' for q in range(2, QMAX + 1))
funcs = ' '.join(f'cmp{q} mrr{q} enq{q} adq{q}' for q in range(2, QMAX + 1))
head = f"""-- Clocks of every size up to {QMAX}: arrows with q directions and Parseval on the q-clock (generated by a script;
-- the kernel checks every proof). A turned pull on the q-clock is q real pulls, tup_q(A0, ..., A_q-1): the arrows
-- at turns 0, 1/q, ..., (q-1)/q of a circle. comp_q composes (turns add mod q), mir_q mirrors (turns reverse, S6),
-- energy_q composes a pull with its mirror, add_q merges direction by direction.
-- The one law of turning, written for each clock: arrows spaced evenly round a circle cancel (null_q.c_g: equal
-- arrows on the turns 0, g, 2g, ... where g divides q; for q = 4, g = 2 is the flip). N1 has no arithmetic of turns
-- yet, so the law and Parseval are written out clock by clock, as instances of the one law.
-- parseval_q: with G_c the pull of the ticks the q-clock reads c, its rhythm a turns reading c by a c (mod q). The
-- energies of the q rhythms add up to q times the readings' energies, plus a part that is evenly spaced arrows:
-- each pair of readings c != c' lands g = gcd(c - c', q) times on the circle of step g.
module clocks
uses clock3
mark {marks}
function {funcs}
"""
print(head + '\n'.join(out))
