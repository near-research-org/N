"""Truncated unit-cancellation identity with an explicit Moebius sawtooth remainder.

Exact for real x >= 1, integer K >= 1, y = x/(K+1), psi(t) = {t} - 1/2, m(t) = sum_{n<=t} mu(n)/n:

    sum_{k=1}^{K} M(x/k) = 1 - M(y)/2 - (K+1) * int_1^y m(t) dt + E_K(x),
    E_K(x) = sum_{n<=y} mu(n) psi(x/n).

K -> infinity gives sum_{k<=x} M(x/k) = 1 (RHCore FTNDynamics.sum_f_shift_eq_one).
Mellin side:  E_K(x) = (1/2 pi i) int x^s R_N(s)/zeta(s) ds,  R_N(s) = int_N^infty psi(w) w^{-s-1} dw, N = K+1,
so a zero rho contributes x^rho R_N(rho)/zeta'(rho):  suppressed like (|gamma|/N)^2 for |gamma| << N, and
of full size y^beta N^{1/2}/(|gamma| |zeta'(rho)|) for |gamma| >~ 2 pi N.

To exclude a zero at height ~ N with real part beta one needs |E_K(x)| << y^beta N^{-1-c}; in particular
a saving of more than a full factor N over the trivial bound y.  Type I sums save ~N, Type II sums only
sqrt N (Cauchy-Schwarz + first-derivative test), so exponential-sum technology stops at
Vinogradov-Korobov strength.  This script checks the identity and prints the empirical size of E_K.

    n/experiments/math/rh-search/.venv/bin/python n/experiments/math/rh-search/numerics/gen/sieve-births/sawtooth_identity.py
"""
import sys

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

N0 = 10 ** 7
mu, M, primes = tables(N0)
n = np.arange(N0 + 1, dtype=np.float64)
n[0] = 1.0
m_cum = np.cumsum(mu / n)                       # m(k) = sum_{j<=k} mu(j)/j

print("        x      K          y   identity residual     E_K(x)   E_K/sqrt(y)   |E_K|*N/y   (N = K+1)")
for x in (10 ** 7, 9_999_991, 7_654_321):
    for K in (1, 3, 10, 31, 100, 316, 1000, 3162):
        y = x / (K + 1)
        fy = int(np.floor(y))
        lhs = int(sum(int(M[x // k]) for k in range(1, K + 1)))
        nn = np.arange(1, fy + 1, dtype=np.float64)
        frac = np.mod(x / nn, 1.0)
        E = float(np.sum(mu[1:fy + 1] * (frac - 0.5)))
        int_m = y * m_cum[fy] - M[fy]           # int_1^y m(t) dt
        rhs = 1 - M[fy] / 2 - (K + 1) * int_m + E
        print(f"  {x:>9d}  {K:>5d}  {y:>10.1f}  {lhs - rhs:>18.2e}  {E:>9.2f}  {E / np.sqrt(y):>12.4f}  "
              f"{abs(E) * (K + 1) / y:>10.4f}")
