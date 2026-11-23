"""T6/T2-type checks of the evaluation-at-a-zero mechanism behind the Nyman-Beurling lower bound.

(A) Mellin identity:  int_0^inf E_N(x) x^{-s-1} dx = (1 - zeta(s) M_N(s))/s   (0 < Re s < 1),
    M_N(s) = sum_{n<=N} mu(n) n^{-s};  at a zero rho of zeta the value is exactly 1/rho for every N.
    Localisation of that value in x (which range carries it).
(B) Lower bound (Cauchy-Schwarz):  for a zero rho = beta + i gamma and sigma < beta,
       T_N(sigma) := int_{N+1}^inf |E_N|^2 x^{-1-2 sigma} dx
                  >= 2(beta - sigma) (N+1)^{2(beta - sigma)} | 1/rho - m(N) (N+1)^{1-rho}/(1-rho) |^2 .
    Checked for zeta with rho_1 = 1/2 + 14.1347i and sigma = 0.3 (below the critical line).
(C) Planted-zero model (refutation harness):  F(s) = zeta(s)(1 - 2^{kappa - s}) has zeros on Re s = kappa.
    Its 'Moebius' mu~ = mu * sum_j 2^{kappa j} delta_{2^j} satisfies the same exact finite-horizon
    identity  sum_{n<=x} mu~(n) S_f(x/n) = 1  (S_f(y) = floor(y) - 2^kappa floor(y/2)),
    but the overshoot energy grows like N^{2(kappa - sigma)}.  Any argument for bounded window energy
    that does not separate mu from mu~ is wrong.
"""
import sys
import math

import numpy as np
import mpmath as mp

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

X = 10 ** 7
mu, M, primes = tables(10 ** 7)
nn = np.arange(len(mu), dtype=np.float64)
nn[0] = 1.0
m_all = np.cumsum(mu / nn)
mp.mp.dps = 25


def overshoot_c(N, coeff=None):
    b = np.zeros(X, dtype=np.float64 if coeff is not None else np.int32)
    for d in range(1, N + 1):
        v = mu[d] if coeff is None else coeff[d]
        if v:
            b[d::d] += v
    B = np.cumsum(b)
    c = 1 - B
    c[0] = 0
    return c


def mellin_pieces(c, lin, s, cuts):
    """int over [0,X) of (c_k + lin*x) x^{-s-1} dx split at the given integer cuts (complex)."""
    out = []
    edges = [1] + list(cuts) + [X]
    # cell [0,1): only the linear part
    first = lin / (1 - s)
    for a, b in zip(edges[:-1], edges[1:]):
        tot = 0j
        for lo in range(a, b, 10 ** 6):
            hi = min(lo + 10 ** 6, b)
            k = np.arange(lo, hi + 1, dtype=np.float64)
            p = np.exp(-s * np.log(k))                  # k^{-s}
            d0 = (p[:-1] - p[1:]) / s
            d1 = (k[1:] * p[1:] - k[:-1] * p[:-1]) / (1 - s)
            tot += np.sum(c[lo:hi] * d0) + lin * np.sum(d1)
        out.append(tot)
    out[0] += first
    return out


print("(A) Mellin identity and localisation")
rho1 = complex(0.5, float(mp.zetazero(1).imag))
for N in (1022, 11046):
    c = overshoot_c(N)
    mN = float(m_all[N])
    for s in (complex(0.5, 10.0), complex(0.75, 3.0), rho1):
        cuts = [N + 1, 2 * N, min(N * N, X - 1)]
        cuts = sorted(set(cuts))
        pieces = mellin_pieces(c.astype(np.float64), mN, s, cuts)
        mean_tail = (1 + M[N] / 2.0) * X ** (-s) / s          # period mean of E_N beyond X
        total = sum(pieces) + mean_tail
        n = np.arange(1, N + 1, dtype=np.float64)
        MN = np.sum(mu[1:N + 1] * np.exp(-s * np.log(n)))
        exact = (1 - complex(mp.zeta(s)) * MN) / s
        print(f"  N={N:>6} s={s.real:.2f}+{s.imag:.4f}i  integral={total:.6f}  (1-zeta M_N)/s={exact:.6f}  |diff|={abs(total-exact):.1e}")
        if s == rho1:
            labels = ["[0,N+1)"] + [f"[{a},{b})" for a, b in zip(cuts, cuts[1:] + [X])]
            print("     1/rho_1 = %.6f%+.6fi ; pieces: " % ((1 / rho1).real, (1 / rho1).imag)
                  + "  ".join(f"{lab}:{abs(p):.2e}" for lab, p in zip(labels, pieces)) + f"  tail:{abs(mean_tail):.1e}")

print("\n(B) lower bound for zeta below the critical line (sigma = 0.3, rho_1)")
sigma = 0.3
for N in (305, 1022, 3095, 11046, 30254):
    c = overshoot_c(N).astype(np.float64)
    mN = float(m_all[N])
    k = np.arange(1, X, dtype=np.float64)
    l1p = np.log1p(1 / k)
    w0 = k ** (-2 * sigma) * np.expm1(-2 * sigma * l1p) / (-2 * sigma)
    w1 = k ** (1 - 2 * sigma) * np.expm1((1 - 2 * sigma) * l1p) / (1 - 2 * sigma)
    w2 = k ** (2 - 2 * sigma) * np.expm1((2 - 2 * sigma) * l1p) / (2 - 2 * sigma)
    dens = c[1:] ** 2 * w0 + 2 * mN * c[1:] * w1 + mN ** 2 * w2
    T = float(np.sum(dens[N:]))                               # cells k >= N+1 (truncated at X)
    L = abs(1 / rho1 - mN * (N + 1) ** (1 - rho1) / (1 - rho1))
    lower = 2 * (0.5 - sigma) * (N + 1) ** (2 * (0.5 - sigma)) * L ** 2
    print(f"  N={N:>6}: T_N(0.3) >= {T:.5f} (truncated at 1e7)   lower bound = {lower:.5f}   ratio = {T/lower:.2f}   T_N/N^0.4 = {T/N**0.4:.4f}")

print("\n(C) planted zero line Re s = kappa = 0.8;  energies at sigma = 0.6 (below kappa) and 0.9 (above)")
kappa = 0.8
two_k = 2.0 ** kappa
lam = 1 - two_k / 2
NMAXP = 40000
mut = np.zeros(NMAXP + 1)
for n in range(1, NMAXP + 1):
    e = 0
    mm = n
    while mm % 2 == 0:
        mm //= 2
        e += 1
    mut[n] = mu[mm] * (1.0 if e == 0 else two_k ** e - two_k ** (e - 1))
mt_all = np.cumsum(mut / np.maximum(np.arange(NMAXP + 1), 1))
for N in (100, 400, 1600, 6400, 25600):
    # B~(k) = sum_{n<=N} mu~(n) S_f(k/n),  S_f(y) = floor(y) - 2^kappa floor(y/2)
    b = np.zeros(X, dtype=np.float64)
    for d in range(1, N + 1):
        v = mut[d]
        if v:
            b[d::d] += v
            b[2 * d::2 * d] -= two_k * v
    B = np.cumsum(b)
    c = 1 - B
    c[0] = 0
    assert np.max(np.abs(c[1:N + 1])) < 1e-6 * max(1.0, np.max(np.abs(mut[:N + 1])) * N), "planted exactness failed"
    lin = lam * float(mt_all[N])
    k = np.arange(1, X, dtype=np.float64)
    l1p = np.log1p(1 / k)
    line = f"  N={N:>6}  max|c_k| on [1,N] = {np.max(np.abs(c[1:N+1])):.1e}"
    for sg in (0.6, 0.9):
        w0 = k ** (-2 * sg) * np.expm1(-2 * sg * l1p) / (-2 * sg)
        w1 = k ** (1 - 2 * sg) * np.expm1((1 - 2 * sg) * l1p) / (1 - 2 * sg)
        w2 = k ** (2 - 2 * sg) * np.expm1((2 - 2 * sg) * l1p) / (2 - 2 * sg)
        dens = c[1:] ** 2 * w0 + 2 * lin * c[1:] * w1 + lin ** 2 * w2
        T = float(np.sum(dens[N:]))
        ex = lin ** 2 * (N + 1) ** (2 - 2 * sg) / (2 - 2 * sg)
        line += f" | sigma={sg}: exact-part={ex:.3e} T={T:.3e} Q*N^(-2(kappa-sigma))={(ex+T)*N**(-2*(kappa-sg)):.4f}"
        if sg < kappa:
            L = abs(1 / kappa - lin * (N + 1) ** (1 - kappa) / (1 - kappa))
            lower = 2 * (kappa - sg) * (N + 1) ** (2 * (kappa - sg)) * L ** 2
            line += f" lowerbound(rho=kappa)={lower:.3e}"
    print(line)
