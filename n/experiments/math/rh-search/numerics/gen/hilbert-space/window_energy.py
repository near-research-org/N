"""Pre-screen of the 'calm window' (Mazur / weak-closure) Nyman-Beurling criterion.

E_N(x) = 1_{x>=1} + sum_{n<=N} mu(n){x/n};  on the cell [k,k+1):  E_N(x) = c_k + m(N) x,
c_k = [k>=1] - sum_{n<=N} mu(n) floor(k/n)   (c_k = 0 for k <= N: exactness of sum_f_shift_eq_one).

Q_N(sigma) = int_0^inf |E_N|^2 x^{-1-2 sigma} dx
           = m(N)^2 N^{2-2 sigma}/(2-2 sigma)   [exact region 0<=x<=N]
           + T_N(sigma)                         [overshoot x>=N].

Criterion (classical argument, see route text):  liminf_N Q_N(sigma) < infinity  ==>  zeta(s) != 0 for Re s > sigma.
Lower bound: a zero rho = beta+i gamma with beta > sigma forces, along sign changes of m,
T_N(sigma) >= (1-o(1)) 2(beta-sigma) N^{2(beta-sigma)} / |rho|^2.

This script evaluates T_N exactly on integer cells up to X (default 10^7) and reports
 * Q_N(sigma), its two parts, RH-type scaling Q_N * N^{2 sigma - 1},
 * what the 7/8 input alone guarantees as a scale: N^{2(7/8 - sigma)},
 * where the overshoot energy sits: [N,2N], [N, N^{1/sigma}], beyond.
Numerical agreement is evidence only.
"""
import sys
import math

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

X = 10 ** 7
mu, M, primes = tables(10 ** 7)
nn = np.arange(len(mu), dtype=np.float64)
nn[0] = 1.0
m_all = np.cumsum(mu / nn)


def cell_weights(sigma, kmax):
    """w_j(k) = int_k^{k+1} x^{j-1-2 sigma} dx for k = 1..kmax-1, j = 0,1,2 (stable forms)."""
    k = np.arange(1, kmax, dtype=np.float64)
    l1p = np.log1p(1.0 / k)
    a0 = -2.0 * sigma
    w0 = k ** a0 * np.expm1(a0 * l1p) / a0
    a1 = 1.0 - 2.0 * sigma
    if abs(a1) < 1e-14:
        w1 = l1p.copy()
    else:
        w1 = k ** a1 * np.expm1(a1 * l1p) / a1
    a2 = 2.0 - 2.0 * sigma
    w2 = k ** a2 * np.expm1(a2 * l1p) / a2
    return w0, w1, w2


def overshoot_c(N):
    """c_k for k = 0..X-1 (int64)."""
    b = np.zeros(X, dtype=np.int32)
    for d in range(1, N + 1):
        v = mu[d]
        if v:
            b[d::d] += v
    B = np.cumsum(b, dtype=np.int64)
    c = 1 - B
    c[0] = 0
    return c


def nearest_sign_change(N):
    s = np.sign(m_all[1:])
    chg = np.nonzero(s[1:] * s[:-1] < 0)[0] + 2
    i = np.searchsorted(chg, N)
    return int(chg[min(i, len(chg) - 1)])


sigmas = [0.5, 0.6, 0.7, 5.0 / 6.0, 0.875]
weights = {s: cell_weights(s, X) for s in sigmas}
Ns = []
for base in (100, 300, 1000, 3000, 10 ** 4, 3 * 10 ** 4, 10 ** 5):
    Ns.append(base)
    Ns.append(nearest_sign_change(base))

rows = {s: [] for s in sigmas}
for N in Ns:
    c = overshoot_c(N)
    assert not c[1:N + 1].any(), "exactness region violated"
    mN = float(m_all[N])
    ck = c[1:].astype(np.float64)        # cells k = 1..X-1
    half = X // 2
    ms_tail = float(np.mean((ck[half:] + mN * np.arange(half + 1, X)) ** 2))
    for s in sigmas:
        w0, w1, w2 = weights[s]
        dens = ck * ck * w0 + 2.0 * mN * ck * w1 + mN * mN * w2
        cum = np.cumsum(dens)
        total_cells = float(cum[-1])                      # int_1^X
        exact_region = mN * mN * N ** (2 - 2 * s) / (2 - 2 * s)   # int_0^N (includes [0,1))
        upto_N = float(cum[N - 1]) + mN * mN / (2 - 2 * s) if N >= 1 else 0.0
        T = total_cells - float(cum[N - 1])               # int_N^X
        k2 = min(2 * N, X - 1)
        kw = min(int(N ** (1.0 / s)) + 1, X - 1)
        T_2N = float(cum[k2 - 1] - cum[N - 1])
        T_win = float(cum[kw - 1] - cum[N - 1])
        tail_est = ms_tail * X ** (-2 * s) / (2 * s)
        rows[s].append((N, mN, exact_region, upto_N, T, T_2N, T_win, tail_est))

for s in sigmas:
    print(f"\n=== sigma = {s:.4f}   (window [N, N^(1/sigma)] = [N, N^{1/s:.3f}];  7/8-scale N^(2(7/8-sigma)) = N^{2*(0.875-s):+.3f})")
    print("       N   N^(1-s)|m(N)|   exact-part      T_N(int_N^X)   in[N,2N]  in[N,N^(1/s)]  tail-est    Q_N        Q_N*N^(2s-1)   N^(2(7/8-s))")
    for (N, mN, ex, upto, T, T2, Tw, tl) in rows[s]:
        Q = ex + T
        print(f"{N:>8} {abs(mN)*N**(1-s):>12.4e} {ex:>12.4e} {T:>14.5e} {T2/T if T>0 else 0:>9.3f} {Tw/T if T>0 else 0:>9.3f} "
              f"{tl:>12.2e} {Q:>12.5e} {Q*N**(2*s-1):>12.4f} {N**(2*(0.875-s)):>12.4f}")
    # consistency of the two evaluations of the exact region
    worst = max(abs(ex - upto) / max(ex, 1e-300) for (N, mN, ex, upto, T, T2, Tw, tl) in rows[s])
    print(f"   check: closed form of int_0^N vs cell sum, max rel. diff = {worst:.2e}")
