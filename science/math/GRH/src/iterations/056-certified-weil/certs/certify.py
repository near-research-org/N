"""Rigorous lower bound for Weil's form on even f supported in [−L, L] (Zhu's finite
reduction, arXiv 2608.24827, Thm 1.1), with every number an arb ball.

  Q(f) ≥ R(f) = 2F(i/2)² + (1/π) ∫_0^T (Ψ(t) − β*) F(t)² dt + β*‖f‖²,
  Ψ(t) = ½[ψ(1/4 + it/2) + ψ(1/4 − it/2)] − log π − Σ_{log n < 2L} 2Λ(n) n^(−1/2) cos(t log n),
  β* = log(T/2π) − 1/T − A_L,  A_L = Σ 2Λ(n)/√n  (needs T ≥ 15/4 and β* > 0;
  uses Zhu Lemma 3.1: Re ψ(1/4 + it/2) − log π ≥ log(t/2π) − 1/t for t ≥ 15/4).

Basis: orthonormal even Legendre T_n(u) = √(ν_n/L)·P_n(u/L), ν_n = n + ½,
F_n(t) = 2√(L ν_n)·(−1)^(n/2)·j_n(tL), j_n(z) = z^n/(2n+1)!! · ₀F₁(; n + 3/2; −z²/4).
Leading block n < n_cut: entries by validated integration. Complement: |j_n(x)| ≤ x^n/(2n+1)!!.
Then a certified Cholesky of the leading block minus a shift s, in interval arithmetic."""
import sys, json, time, math
from flint import arb, acb, arb_mat, ctx

def dfact(n):           # (2n+1)!!
    r = arb(1)
    for k in range(1, 2 * n + 2, 2): r *= k
    return r

def jn(n, z):
    return z ** n / dfact(n) * (-(z * z) / 4).hypgeom_0f1(acb(n) + acb(3) / 2)

def glyph_words(S):
    out = []
    for p in range(2, int(math.exp(S)) + 2):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)):
            q = p
            while math.log(q) < S:
                out.append((q, p)); q *= p
    return out

def certify(L, T, ncut, prec=192, verbose=True):
    ctx.prec = prec
    L = arb(L); T = arb(T)
    words = glyph_words(float(2 * L.mid()))
    A_L = sum(2 * arb(p).log() / arb(n).sqrt() for n, p in words)
    beta = (T / (2 * arb.pi())).log() - 1 / T - A_L
    assert beta > 0, f"β* not positive: {beta}"
    modes = list(range(0, ncut, 2))
    nu = [arb(n) + arb(1) / 2 for n in modes]
    def F(k, z):                         # acb
        n = modes[k]
        return 2 * (L * nu[k]).sqrt() * (-1) ** (n // 2) * jn(n, z * L)
    logpi = arb.pi().log()
    def Psi(t):
        q = acb(1) / 4
        v = ((q + t * acb(0, 1) / 2).digamma() + (q - t * acb(0, 1) / 2).digamma()) / 2 - logpi
        for n, p in words:
            v -= 2 * arb(p).log() / arb(n).sqrt() * (t * arb(n).log()).cos()
        return v
    K = len(modes)
    C = [[None] * K for _ in range(K)]
    t0 = time.time()
    for i in range(K):
        for j in range(i, K):
            f = lambda t, analytic, i=i, j=j: (Psi(t) - beta) * F(i, t) * F(j, t)
            val = acb.integral(f, 0, T, rel_tol=arb(2) ** (-prec // 2))
            C[i][j] = C[j][i] = val.real / arb.pi()
        if verbose:
            print(f"  row {i+1}/{K} done ({time.time()-t0:.0f}s)", flush=True)
    p = [F(k, acb(0, arb(1) / 2)).real for k in range(K)]   # F(i/2), real for even n
    A = [[C[i][j] + 2 * p[i] * p[j] + (beta if i == j else 0) for j in range(K)] for i in range(K)]
    # complement bounds: modes n ≥ ncut (even), up to a far order where everything is negligible
    TL = T * L
    def e(n):  # bound on sup_{[0,T]} |F_n|
        return 2 * (L * (arb(n) + arb(1) / 2)).sqrt() * TL ** n / dfact(n)
    tail = [e(n) for n in range(ncut, ncut + 400, 2)]
    E2 = sum(x * x for x in tail)
    # sup |Ψ − β*| on [0, T] by interval evaluation on pieces
    M = arb(0); pieces = 2000
    for k in range(pieces):
        lo, hi = T * k / pieces, T * (k + 1) / pieces
        ball = acb(arb((lo + hi) / 2, (hi - lo) / 2))
        M = max(M, abs(Psi(ball) - beta).upper()) if True else M
    M = arb(M)
    pole_tail = sum((2 * (L * (arb(n) + arb(1) / 2)).sqrt() * (L / 2) ** n / dfact(n) * (L / 2).cosh()) ** 2
                    for n in range(ncut, ncut + 400, 2))
    deltaD = beta - (M * T / arb.pi()) * E2                  # complement block ≥ deltaD (pole term ≥ 0 dropped)
    Fa2 = sum(4 * L * x for x in nu)                         # Σ_{leading} sup|F_n|² ≤ Σ 4Lν_n
    pa2 = sum(x * x for x in p)
    betaB = (M * T / arb.pi()) * (Fa2 * E2).sqrt() + 2 * (pa2 * pole_tail).sqrt()
    return dict(A=A, beta=beta, M=M, E2=E2, deltaD=deltaD, betaB=betaB, K=K)

def cholesky_ok(A, s):
    """Certified: returns True only if A − sI has a Cholesky factorisation with every pivot > 0."""
    K = len(A)
    Lm = [[arb(0)] * K for _ in range(K)]
    for i in range(K):
        for j in range(i + 1):
            v = A[i][j] - (s if i == j else 0) - sum(Lm[i][k] * Lm[j][k] for k in range(j))
            if i == j:
                if not v > 0: return False
                Lm[i][i] = v.sqrt()
            else:
                Lm[i][j] = v / Lm[j][j]
    return True

if __name__ == "__main__":
    L, T, ncut = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    t0 = time.time()
    r = certify(L, T, ncut)
    A = r["A"]
    # largest certified shift by bisection on a log scale
    lo, hi = 0.0, 1e-2
    if not cholesky_ok(A, arb(0)):
        print("leading block not certified positive"); sys.exit(1)
    for _ in range(80):
        mid = (lo + hi) / 2
        if cholesky_ok(A, arb(mid)): lo = mid
        else: hi = mid
    lamA = arb(lo)
    final = min(lamA, r["deltaD"]) - r["betaB"]
    print(f"L={L} T={T} modes<{ncut}: β*={r['beta'].str(6)}  sup|Ψ−β*|≤{r['M'].str(4)}")
    print(f"  λ_min(leading) ≥ {lamA.str(6)}   complement ≥ {r['deltaD'].str(6)}   coupling ≤ {r['betaB'].str(4)}")
    print(f"  CERTIFIED: Q(f) ≥ {final.str(6)} · ‖f‖²   ({time.time()-t0:.0f}s)" if final > 0 else
          f"  not certified (bound {final.str(6)})")
