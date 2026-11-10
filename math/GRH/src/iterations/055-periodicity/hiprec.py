"""Weil's form in u-space at high precision (python-flint arb, then mpmath eigsy).

For even φ_j on [−L, L] and g_jk(x) = ∫ φ_j(u) φ_k(u − x) du (even in x, supported in |x| ≤ 2L):
  Q_jk = 2 F_j(i/2) F_k(i/2) − log π · g_jk(0) + Arch(g_jk) − Σ_n 2 w(n) n^(−1/2) g_jk(log n),
  F(i/2) = ∫ φ(u) e^{−u/2} du,
  Arch(g) = (1/2π)∫ h(r) Re ψ(1/4 + ir/2) dr
          = ∫_0^{2L} [g(0) e^{−2x} − 2x g(x) e^{−x/2}/(1 − e^{−2x})]/x dx + g(0)·E1(4L).
Basis: φ_j = (1 − x²)^4 C_j^{(8.5)}(u/L), even j, orthonormalised numerically."""
import sys
import mpmath as mp
from flint import arb, arb_mat, ctx

PREC = 320
ctx.prec = PREC
mp.mp.dps = int(PREC * 0.30)

_gauss = {}
def gauss(n):
    if n not in _gauss:
        nodes, weights = [], []
        for k in range(n):
            x, w = arb.legendre_p_root(n, k, weight=True)
            nodes.append(x); weights.append(w)
        _gauss[n] = (nodes, weights)
    return _gauss[n]

LAM = arb(17) / 2
def basis_values(xs, J):
    """Rows: φ_j(x) = (1 − x²)^4 C_j^{(8.5)}(x) for even j < 2J, at the points xs (in [−1, 1])."""
    rows = [[None] * len(xs) for _ in range(J)]
    for i, x in enumerate(xs):
        w = (1 - x * x) ** 4
        c0, c1 = arb(1), 2 * LAM * x
        vals = [c0, c1]
        for n in range(2, 2 * J):
            cn = (2 * (n + LAM - 1) * x * vals[-1] - (n + 2 * LAM - 2) * vals[-2]) / n
            vals.append(cn)
        for jj in range(J):
            rows[jj][i] = w * vals[2 * jj] if abs(x) <= 1 else arb(0)
    return rows

def build(L, system, J=24, nu=None, nx=None):
    """Return Q (mpmath matrix) for the orthonormalised even basis on [−L, L]."""
    L = arb(L)
    nu = nu or (2 * J + 24)
    nx = nx or (2 * J + 90)
    # normalisation on [−L, L]
    xn, wn = gauss(nu)
    B = basis_values(xn, J)
    norms = [ (sum((B[j][i] ** 2) * wn[i] for i in range(nu)) * L).sqrt() for j in range(J)]
    def phi_rows(us):
        rows = basis_values([u / L for u in us], J)
        return [[rows[j][i] / norms[j] for i in range(len(us))] for j in range(J)]
    def g_at(x):
        """g_jk(x) by Gauss on the overlap [x − L, L] (x ≥ 0)."""
        a, b = x - L, L
        us = [(a + b) / 2 + (b - a) / 2 * t for t in xn]
        ws = [(b - a) / 2 * w for w in wn]
        P1 = phi_rows(us)
        P2 = phi_rows([u - x for u in us])
        M1 = arb_mat([[P1[j][i] * ws[i] for i in range(nu)] for j in range(J)])
        M2 = arb_mat([[P2[k][i] for k in range(J)] for i in range(nu)])
        G = M1 * M2
        return [[(G[j, k] + G[k, j]) / 2 for k in range(J)] for j in range(J)]
    # pole
    us = [L * t for t in xn]; ws = [L * w for w in wn]
    P = phi_rows(us)
    Fi = [sum(P[j][i] * (-us[i] / 2).exp() * ws[i] for i in range(nu)) for j in range(J)]
    g0 = g_at(arb(0))
    # archimedean on [0, 2L]
    xa, wa = gauss(nx)
    arch = [[arb(0)] * J for _ in range(J)]
    for t, w in zip(xa, wa):
        x = L * (t + 1)            # x ∈ [0, 2L]
        wx = L * w
        gx = g_at(x)
        k1 = (-2 * x).exp() / x
        k2 = 2 * (-x / 2).exp() / (1 - (-2 * x).exp())
        for j in range(J):
            for k in range(J):
                arch[j][k] += wx * (g0[j][k] * k1 - gx[j][k] * k2)
    e1 = arb(str(mp.e1(mp.mpf(str((4 * L).mid())))))
    logpi = arb.pi().log()
    # glyph side
    prime = [[arb(0)] * J for _ in range(J)]
    for size, wgt in system:
        sz = arb(mp.nstr(mp.mpf(size), mp.mp.dps))
        wg = arb(mp.nstr(mp.mpf(wgt), mp.mp.dps))
        lx = sz.log()
        if lx < 2 * L:
            gx = g_at(lx)
            c = 2 * wg / sz.sqrt()
            for j in range(J):
                for k in range(J):
                    prime[j][k] += c * gx[j][k]
    Q = mp.matrix(J, J)
    for j in range(J):
        for k in range(J):
            v = 2 * Fi[j] * Fi[k] - logpi * g0[j][k] + arch[j][k] + g0[j][k] * e1 - prime[j][k]
            Q[j, k] = mp.mpf(v.mid().str(radius=False, more=True)) if hasattr(v, "mid") else mp.mpf(str(v))
    return Q

def lam_min(L, system, J=24, **kw):
    Q = build(L, system, J=J, **kw)
    ev = mp.eigsy(Q, eigvals_only=True)
    return min(ev)

def integer_system(S):
    out = []
    import math
    nmax = int(math.exp(S)) + 1
    for p in range(2, nmax + 1):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)):
            q = p
            while math.log(q) < S:
                out.append((q, mp.log(p)))
                q *= p
    return out

if __name__ == "__main__":
    import time
    for S, J in [(1.0, 16), (1.6, 24)]:
        t0 = time.time()
        lm = lam_min(S / 2, integer_system(S), J=J)
        print(f"S={S} J={J}: λ_min = {mp.nstr(lm, 6)}   ({time.time()-t0:.0f}s)", flush=True)
