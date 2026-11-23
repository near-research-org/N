"""High-precision glyph forcing at the third glyph: W_2 = chain + {2, 3} (all powers).
1. S*_2: where W_2 stops being positive (bisection on S, past log 5).
2. At S = S*_2 + 0.03: which new glyph sizes q restore positivity (coarse global scan,
   then the exact window around 5).
Same u-space form as 055/hiprec.py; the base (chain + fixed glyphs) is built once per S."""
import sys, time, math
sys.path.insert(0, "../055-periodicity")
import mpmath as mp
from flint import arb, arb_mat
import hiprec
from hiprec import gauss, basis_values

class Form:
    def __init__(self, L, system, J=24):
        L = arb(L); self.L, self.J = L, J
        nu, nx = 2 * J + 24, 2 * J + 90
        xn, wn = gauss(nu); self.xn, self.wn, self.nu = xn, wn, nu
        B = basis_values(xn, J)
        self.norms = [(sum((B[j][i] ** 2) * wn[i] for i in range(nu)) * L).sqrt() for j in range(J)]
        us = [L * t for t in xn]; ws = [L * w for w in wn]
        P = self.phi_rows(us)
        Fi = [sum(P[j][i] * (-us[i] / 2).exp() * ws[i] for i in range(nu)) for j in range(J)]
        g0 = self.g_at(arb(0))
        xa, wa = gauss(nx)
        arch = [[arb(0)] * J for _ in range(J)]
        for t, w in zip(xa, wa):
            x = L * (t + 1); wx = L * w; gx = self.g_at(x)
            k1 = (-2 * x).exp() / x; k2 = 2 * (-x / 2).exp() / (1 - (-2 * x).exp())
            for j in range(J):
                for k in range(J):
                    arch[j][k] += wx * (g0[j][k] * k1 - gx[j][k] * k2)
        e1 = arb(str(mp.e1(mp.mpf(str((4 * L).mid()))))); logpi = arb.pi().log()
        base = [[2 * Fi[j] * Fi[k] - logpi * g0[j][k] + arch[j][k] + g0[j][k] * e1 for k in range(J)] for j in range(J)]
        self.base = self.minus_glyphs(base, system)
    def phi_rows(self, us):
        rows = basis_values([u / self.L for u in us], self.J)
        return [[rows[j][i] / self.norms[j] for i in range(len(us))] for j in range(self.J)]
    def g_at(self, x):
        a, b = x - self.L, self.L
        us = [(a + b) / 2 + (b - a) / 2 * t for t in self.xn]; ws = [(b - a) / 2 * w for w in self.wn]
        P1 = self.phi_rows(us); P2 = self.phi_rows([u - x for u in us])
        M1 = arb_mat([[P1[j][i] * ws[i] for i in range(self.nu)] for j in range(self.J)])
        M2 = arb_mat([[P2[k][i] for k in range(self.J)] for i in range(self.nu)])
        G = M1 * M2
        return [[(G[j, k] + G[k, j]) / 2 for k in range(self.J)] for j in range(self.J)]
    def minus_glyphs(self, Q, system):
        Q = [row[:] for row in Q]
        for size, wgt in system:
            sz = arb(mp.nstr(mp.mpf(size), mp.mp.dps)); wg = arb(mp.nstr(mp.mpf(wgt), mp.mp.dps))
            lx = sz.log()
            if lx < 2 * self.L:
                gx = self.g_at(lx); c = 2 * wg / sz.sqrt()
                for j in range(self.J):
                    for k in range(self.J):
                        Q[j][k] -= c * gx[j][k]
        return Q
    def lam(self, extra=()):
        Q = self.minus_glyphs(self.base, extra) if extra else self.base
        M = mp.matrix(self.J, self.J)
        for j in range(self.J):
            for k in range(self.J):
                M[j, k] = mp.mpf(Q[j][k].mid().str(radius=False, more=True))
        return min(mp.eigsy(M, eigvals_only=True))

PR = [2, 3, 5, 7, 11, 13]
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2
def W2(S):
    return [(n, w) for n, w in hiprec.integer_system(S + 0.01) if any(abs(float(w) - math.log(p)) < 1e-12 for p in PR[:K])]

def glyph(q, S):
    q = mp.mpf(q); out = []; j = 1
    while j * mp.log(q) < S: out.append((q ** j, mp.log(q))); j += 1
    return out

if __name__ == "__main__":
    J = int(sys.argv[2]) if len(sys.argv) > 2 else 24; t0 = time.time(); P = PR[K]; Q0 = PR[K - 1] + 0.05
    print(f'W_{K} = chain + {PR[:K]}, J = {J}', flush=True)
    lamS = lambda S: Form(mp.mpf(S) / 2, W2(S), J).lam()
    a, b = math.log(P), math.log(P) + 0.15
    fa, fb = lamS(a), lamS(b)
    print(f"W_{K} at log {P}: λ = {mp.nstr(fa, 4)};  at log {P} + 0.15: λ = {mp.nstr(fb, 4)}  ({time.time()-t0:.0f}s)", flush=True)
    if fb < 0:
        for _ in range(14):
            m = (a + b) / 2; fm = lamS(m)
            if fm > 0: a = m
            else: b = m
        Sstar = (a + b) / 2
        print(f"S*_{K} = {Sstar:.5f}  (S* − log {P} = {Sstar - math.log(P):+.5f})  ({time.time()-t0:.0f}s)", flush=True)
        St = min(Sstar + 0.03, math.log(PR[K + 1]) - 0.01)
        F = Form(mp.mpf(St) / 2, W2(St), J)
        print(f"at S = {St:.4f}: λ(W_{K}) = {mp.nstr(F.lam(), 4)}", flush=True)
        qs = [Q0 + i * (math.exp(St) - 0.01 - Q0) / 160 for i in range(161)]
        best = []
        for q in qs:
            v = F.lam(glyph(q, St)); best.append((float(v), q))
        best.sort(reverse=True)
        print("top of the coarse scan (λ, q):", [(f"{v:.2e}", round(q, 4)) for v, q in best[:6]], flush=True)
        f = lambda q: F.lam(glyph(q, St))
        v5 = f(P)
        print(f"λ with q = {P} exactly: {mp.nstr(v5, 4)}", flush=True)
        if v5 > 0:
            def edge(lo, hi):          # f(lo) < 0 < f(hi) or reverse
                flo = f(lo)
                for _ in range(45):
                    m = (lo + hi) / 2; fm = f(m)
                    if (fm > 0) == (flo > 0): lo, flo = m, fm
                    else: hi = m
                return (lo + hi) / 2
            lo = edge(mp.mpf(P) * (1 - mp.mpf("1e-3")), mp.mpf(P)); hi = edge(mp.mpf(P) * (1 + mp.mpf("1e-2")), mp.mpf(P))
            print(f"forced window: q ∈ [{mp.nstr(lo, 12)}, {mp.nstr(hi, 12)}]  relative [{mp.nstr(lo/P-1, 3)}, {mp.nstr(hi/P-1, 3)}]  ({time.time()-t0:.0f}s)", flush=True)
