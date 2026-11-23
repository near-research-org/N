"""T6 check for the Nyman-Beurling lens: exact overshoot identities.

Objects (N = spin-side truncation, x real >= 0):
  m(N)   = sum_{n<=N} mu(n)/n
  E_N(x) = 1_{x>=1} + sum_{n<=N} mu(n) {x/n}          (Baez-Duarte error function)
         = 1_{x>=1} - sum_{n<=N} mu(n) floor(x/n) + x m(N)
Claims checked exactly (Fractions):
  (I1) E_N(x) = x m(N)                                   for 0 <= x < N+1
  (I2) E_N(x) = x m(N) + sum_{1<=j<x/N} (M(floor(x/j)) - M(N))   for x >= N
  (I3) FTN form: 1 - sum_{n<=y} mu(n) floor(x/n)
                = sum_{m<=x/y} M(floor(x/m)) - M(y) floor(x/y)   (Dirichlet hyperbola, integer y)
       i.e. NB overshoot at spin-truncation y = FTN shift-sum S(u,U) at horizon e^U = x/y,
       recentred by f(u-U) * floor(e^U)   (S is `sum_f_shift_eq_one`'s left side).
  (I4) FTN-side overshoot: sum_{m<=K} M(floor(x/m)) = 1 - sum_{n<=x/K} mu(n) (floor(x/n) - K)
       for integer K >= 1, real x >= K   (equals 1 when x < K+1: exactness on [0,U]).
Also: sign changes of m(N) (there |m(N)| <= 1/N), counted to 10^7.
"""
import sys
from fractions import Fraction
import math
import random

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

mu, M, primes = tables(10 ** 7)


def frac_part(q: Fraction) -> Fraction:
    return q - (q.numerator // q.denominator)


def floor_fr(q: Fraction) -> int:
    return q.numerator // q.denominator


def m_exact(N):
    return sum(Fraction(int(mu[n]), n) for n in range(1, N + 1) if mu[n])


def E_def(N, x: Fraction):
    s = Fraction(1 if x >= 1 else 0)
    for n in range(1, N + 1):
        if mu[n]:
            s += int(mu[n]) * frac_part(x / n)
    return s


def E_formula(N, x: Fraction, mN: Fraction):
    s = x * mN
    j = 1
    while Fraction(x, j) > N:
        s += int(M[floor_fr(Fraction(x, j))]) - int(M[N])
        j += 1
    return s


random.seed(20261111)
bad = 0
tests = 0
for N in (1, 2, 7, 30, 97, 210, 1000):
    mN = m_exact(N)
    # (I1) below the horizon
    for _ in range(20):
        x = Fraction(random.randint(0, 13 * (N + 1) - 1), 13)
        tests += 1
        if E_def(N, x) != x * mN:
            bad += 1
            print("I1 FAIL", N, x)
    # (I2) beyond the horizon, x up to N^2.2 (but <= 10^7)
    for _ in range(25):
        top = min(int(max(N, 2) ** 2.2) + 5 * N + 50, 10 ** 7 - 1)
        x = Fraction(random.randint(13 * N, 13 * top), 13)
        tests += 1
        if E_def(N, x) != E_formula(N, x, mN):
            bad += 1
            print("I2 FAIL", N, x)
print(f"(I1),(I2): {tests} exact rational tests, failures = {bad}")

# (I3) and (I4) on integers and half-integers
bad3 = bad4 = t3 = t4 = 0
for y in (1, 3, 10, 64, 500):
    for _ in range(40):
        x = Fraction(random.randint(2 * y, 2 * 4000 * y), 2)
        lhs = 1 - sum(int(mu[n]) * floor_fr(x / n) for n in range(1, y + 1))
        K = floor_fr(x / y)
        rhs = sum(int(M[floor_fr(x / m_)]) for m_ in range(1, K + 1)) - int(M[y]) * K
        t3 += 1
        if lhs != rhs:
            bad3 += 1
            print("I3 FAIL", y, x)
for K in (1, 2, 5, 40, 300):
    for _ in range(40):
        x = Fraction(random.randint(2 * K, 2 * 3000 * K), 2)
        lhs = sum(int(M[floor_fr(x / m_)]) for m_ in range(1, K + 1))
        top = floor_fr(x / K)
        rhs = 1 - sum(int(mu[n]) * (floor_fr(x / n) - K) for n in range(1, top + 1))
        t4 += 1
        if lhs != rhs:
            bad4 += 1
            print("I4 FAIL", K, x)
print(f"(I3): {t3} tests, failures = {bad3};  (I4): {t4} tests, failures = {bad4}")

# sign changes of m(N)
n = np.arange(len(mu), dtype=np.float64)
n[0] = 1.0
m = np.cumsum(mu / n)
sgn = np.sign(m[1:])
chg = np.nonzero(sgn[1:] * sgn[:-1] < 0)[0] + 2  # index N where sign(m(N)) != sign(m(N-1))
print(f"sign changes of m(N) for N <= 1e7: {len(chg)}")
print("first 25:", chg[:25].tolist())
for lo in (10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
    c = chg[(chg >= lo) & (chg < 10 * lo)]
    print(f"  in [{lo},{10*lo}): {len(c)} sign changes; first {c[:3].tolist()} last {c[-3:].tolist()}")
viol = int(np.sum(np.abs(m[chg]) > 1.0 / chg + 1e-12))
print(f"|m(N)| <= 1/N at every sign change: violations = {viol}")
print(f"max over sign changes of N*|m(N)| = {float(np.max(chg * np.abs(m[chg]))):.6f}")
# size of the exact-region NB term N^{2-2 sigma} m(N)^2/(2-2 sigma) at generic N vs sign changes
for N in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
    print(f"  N={N:>8}: m(N)={m[N]:+.3e}  sqrt(N)*m(N)={math.sqrt(N)*m[N]:+.4f}  N^(1/8)*m(N)={N**0.125*m[N]:+.4e}")
