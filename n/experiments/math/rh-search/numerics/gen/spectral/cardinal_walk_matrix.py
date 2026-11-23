"""Lens "Operators and determinants": the symmetric walk matrix on the hyperbola lattice.

For n >= 1 let S(n) = { floor(n/k) : 1 <= k <= n }  (size s ~ 2 sqrt n), and for an
arithmetic function f with summatory function F(x) = sum_{k<=x} f(k) put

    X_f(a, b) = F(floor(n / (a b)))        (a, b in S(n);  0 when a b > n).

    T  = X_delta   = [a b <= n]            (anti-triangular 0/1 matrix)
    U  = X_1       = floor(n / (a b))
    Mn = X_mu      = M(floor(n / (a b)))   (Mertens values; Mn[0,0] = M(n) = N.walk n)

Claims checked here in exact integer arithmetic (they are elementary, not new analysis):

  (H)  X_f T^{-1} X_g = X_{f*g}                      (Dirichlet convolution)
  (I)  Mn = T U^{-1} T,   M(n) = 1^T U^{-1} 1
  (B)  FTN prime births are congruences of U:
         X_{classArrow_S} = G_S^T U G_S,  G_S = prod_{p in S} (I - V_p),  V_p = T^{-1} X_{delta_p},
       and the (1,1) entry of this identity for S -> S + {p} is N.birth_update.

Floating-point part (evidence only):

  (E)  spectrum of the real symmetric matrix Mn: inertia, spectral radius rho(Mn), and the
       comparison of its largest |eigenvalues| with the explicit-formula prediction
           |lambda| ~ sqrt(n) * H(n) / |rho zeta'(rho)|,   H(n) = sum_{a in S(n)} 1/a,
       one +/- pair per low zero rho of zeta, eigenvectors ~ Re/Im of (a^{-rho})_{a in S}.
  (T2) the same matrix for the walk with the births p = 1 (mod 4) deleted: its spectral
       radius grows like n, so no argument about rho(Mn) can ignore any set of primes
       with divergent reciprocal sum.

Run:  n/experiments/math/rh-search/.venv/bin/python n/experiments/math/rh-search/numerics/gen/spectral/cardinal_walk_matrix.py
"""
import sys
import time

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402


def lattice(n):
    r = int(np.sqrt(n))
    while r * r > n:
        r -= 1
    while (r + 1) * (r + 1) <= n:
        r += 1
    small = np.arange(1, r + 1, dtype=np.int64)
    large = n // small
    return np.unique(np.concatenate((small, large)))


def X(F, S, n):
    """X_f for the summatory table F (F[0] = 0), as int64."""
    q = n // (S[:, None] * S[None, :])
    return F[q].astype(np.int64)


def T_inv(s):
    Ti = np.zeros((s, s), dtype=np.int64)
    for i in range(s):
        Ti[i, s - 1 - i] = 1
        if s - i < s:
            Ti[i, s - i] = -1
    return Ti


def dirichlet_convolve(f, g, n):
    h = np.zeros(n + 1, dtype=np.int64)
    for a in range(1, n + 1):
        if f[a] == 0:
            continue
        h[a::a] += f[a] * g[1:n // a + 1]
    return h


def exact_checks(n, mu, rng):
    S = lattice(n)
    s = len(S)
    one = np.zeros(n + 1, dtype=np.int64)
    one[1:] = 1
    delta = np.zeros(n + 1, dtype=np.int64)
    delta[1] = 1
    muv = mu[:n + 1].astype(np.int64)
    Fm = np.cumsum(muv)
    T = X(np.cumsum(delta), S, n)
    U = X(np.cumsum(one), S, n)
    Mn = X(Fm, S, n)
    Ti = T_inv(s)
    ok = {}
    ok["T*Tinv=I"] = bool(np.array_equal(T @ Ti, np.eye(s, dtype=np.int64)))
    # (I): U T^{-1} Mn = T  <=>  Mn = T U^{-1} T
    ok["U Tinv Mn = T"] = bool(np.array_equal(U @ Ti @ Mn, T))
    # M(n) = 1^T U^{-1} 1 : solve U y = 1 over the integers through y = Tinv Mn e_1
    y = Ti @ Mn[:, 0]
    ok["U y = 1 with y = Tinv Mn e1"] = bool(np.array_equal(U @ y, np.ones(s, dtype=np.int64)))
    ok["sum(y) = M(n)"] = bool(int(y.sum()) == int(Fm[n]))
    # (H) with random f, g
    f = rng.integers(-3, 4, size=n + 1).astype(np.int64)
    g = rng.integers(-3, 4, size=n + 1).astype(np.int64)
    f[0] = g[0] = 0
    h = dirichlet_convolve(f, g, n)
    ok["X_f Tinv X_g = X_{f*g}"] = bool(np.array_equal(
        X(np.cumsum(f), S, n) @ Ti @ X(np.cumsum(g), S, n), X(np.cumsum(h), S, n)))
    # (B) births as congruences, S = {2,3,5,7}
    born = [2, 3, 5, 7]
    arrow = np.ones(n + 1, dtype=np.int64)
    arrow[0] = 0
    G = np.eye(s, dtype=np.int64)
    for p in born:
        arrow[p::p] *= -1
        arrow[p * p::p * p] = 0
        dp = np.zeros(n + 1, dtype=np.int64)
        if p <= n:
            dp[p] = 1
        Vp = Ti @ X(np.cumsum(dp), S, n)
        G = G @ (np.eye(s, dtype=np.int64) - Vp)
    ok["X_classArrow = G^T U G (births = congruences)"] = bool(np.array_equal(
        G.T @ U @ G, X(np.cumsum(arrow), S, n)))
    # all births: Mn = G^T U G with G = Tinv Mn
    Gall = Ti @ Mn
    ok["Mn = G^T U G, G = Tinv Mn"] = bool(np.array_equal(Gall.T @ U @ Gall, Mn))
    return s, ok


def zero_data(count):
    import mpmath
    mpmath.mp.dps = 25
    out = []
    for j in range(1, count + 1):
        rho = mpmath.zetazero(j)
        d = mpmath.zeta(rho, derivative=1)
        out.append((float(rho.imag), float(1 / (abs(rho) * abs(d)))))
    return out


def spectrum(n, mu, M, zeros, want_vectors):
    S = lattice(n)
    s = len(S)
    Mn = X(M[:n + 1].astype(np.int64), S, n).astype(np.float64)
    t0 = time.time()
    if want_vectors:
        w, V = np.linalg.eigh(Mn)
    else:
        w = np.linalg.eigvalsh(Mn)
        V = None
    dt = time.time() - t0
    order = np.argsort(-np.abs(w))
    H = float(np.sum(1.0 / S))
    rho = float(np.abs(w[order[0]]))
    fro = float(np.sqrt((Mn * Mn).sum()))
    pos = int((w > 1e-9).sum())
    neg = int((w < -1e-9).sum())
    print(f"\nn = {n:>9,}  s = {s}  M(n) = {int(M[n])}  eigh {dt:.1f}s")
    print(f"  inertia (+,-,0) = ({pos},{neg},{s - pos - neg});  ceil(s/2), floor(s/2) = {(s + 1) // 2}, {s // 2}")
    print(f"  rho(Mn) = {rho:.3f}   rho/sqrt(n) = {rho / np.sqrt(n):.4f}   rho/(sqrt(n) H) = {rho / (np.sqrt(n) * H):.5f}"
          f"   log rho / log n = {np.log(rho) / np.log(n):.4f}")
    print(f"  ||Mn||_F = {fro:.3f}   ||Mn||_F/sqrt(n) = {fro / np.sqrt(n):.4f}   |M(n)|/sqrt(n) = {abs(int(M[n])) / np.sqrt(n):.4f}"
          f"   smallest |eig| = {float(np.abs(w).min()):.3e}")
    top = [float(w[i]) / (np.sqrt(n) * H) for i in order[:12]]
    print("  top eigenvalues / (sqrt(n) H):  " + "  ".join(f"{v:+.4f}" for v in top))
    print("  prediction 1/|rho zeta'(rho)| : " + "  ".join(f"{c:.4f}" for _, c in zeros[:6]) + "   (each as a +/- pair)")
    if V is not None:
        la = np.log(S.astype(np.float64))
        amp = S.astype(np.float64) ** -0.5
        for k in range(3):
            g = zeros[k][0]
            basis = np.stack([amp * np.cos(g * la), amp * np.sin(g * la)], axis=1)
            Qb, _ = np.linalg.qr(basis)
            caps = []
            for i in order[:2 * len(zeros)]:
                caps.append(float(np.sum((Qb.T @ V[:, i]) ** 2)))
            best = sorted(range(len(caps)), key=lambda i: -caps[i])[:2]
            print(f"  zero #{k + 1} (gamma = {g:.4f}): wave plane a^(-1/2) e^(i gamma log a) captures "
                  + ", ".join(f"{caps[i]:.3f} of eigvec rank {i + 1} (lambda/(sqrt n H) = {w[order[i]] / (np.sqrt(n) * H):+.4f})"
                              for i in best))
    return rho


def deleted_births(n, primes):
    """T2: delete the births p = 1 (mod 4)."""
    S = lattice(n)
    arrow = np.ones(n + 1, dtype=np.int64)
    arrow[0] = 0
    for p in primes:
        if p > n:
            break
        if p % 4 == 1:
            continue
        arrow[p::p] *= -1
        arrow[p * p::p * p] = 0
    W = np.cumsum(arrow)
    Xc = X(W, S, n).astype(np.float64)
    w = np.linalg.eigvalsh(Xc)
    rho = float(np.abs(w).max())
    print(f"  T2  n = {n:>9,}: walk_T(n) = {int(W[n])}, walk_T(n)/n = {W[n] / n:.4f}, rho(X_T) = {rho:.1f}, "
          f"rho/n = {rho / n:.4f}, log rho / log n = {np.log(rho) / np.log(n):.4f}")


def main():
    nmax = 10 ** 7
    mu, M, primes = tables(nmax)
    rng = np.random.default_rng(20261111)
    print("== exact integer checks ==")
    for n in (1, 2, 7, 30, 97, 360, 1000, 4096, 12345):
        s, ok = exact_checks(n, mu, rng)
        bad = [k for k, v in ok.items() if not v]
        print(f"n = {n:>6}  s = {s:>4}  {'ALL OK' if not bad else 'FAILED: ' + '; '.join(bad)}  ({len(ok)} identities)")
    zeros = zero_data(8)
    print("\n== zeros: (gamma, 1/|rho zeta'(rho)|) ==")
    print("  " + "  ".join(f"({g:.4f}, {c:.5f})" for g, c in zeros))
    print("\n== spectrum of Mn = (M(floor(n/(ab))))_{a,b in S(n)} ==")
    rhos = {}
    for n in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 4 * 10 ** 6):
        rhos[n] = spectrum(n, mu, M, zeros, want_vectors=True)
    rhos[10 ** 7] = spectrum(10 ** 7, mu, M, zeros, want_vectors=False)
    ns = sorted(rhos)
    print("\n== growth of rho(Mn) ==")
    for a, b in zip(ns, ns[1:]):
        print(f"  n {a:>9,} -> {b:>9,}: local exponent d log rho / d log n = "
              f"{(np.log(rhos[b]) - np.log(rhos[a])) / (np.log(b) - np.log(a)):.4f}")
    print("\n== T2 deleted-births control (births p = 1 mod 4 removed) ==")
    for n in (10 ** 4, 10 ** 5, 10 ** 6):
        deleted_births(n, primes)


if __name__ == "__main__":
    main()
