"""T2 (deleted-births) test, checked on the tables.

Births = all primes EXCEPT a set T.  The walk is W_T(x) = sum_{n<=x} prod_{p not in T} localArrow(p, n),
Dirichlet series  zeta(s)^{-1} * prod_{p in T} (1 - p^{-s})^{-2}  ~  (s-1)^{1 - 2*delta(T)}  near s = 1,
where delta(T) is the relative density of T among the primes.

Claim checked here (structural, classical):
  * delta(T) = 1/2 and T = split primes of a quadratic field (p = 1 mod 4, p = 1 mod 3):
        the series is  L(s, chi) * (finite Euler factor) * prod_{inert p} (1 - p^{-2s}),
        NO singularity at s = 1 and W_T(x) = O(sqrt x) unconditionally.
  * delta(T) != 0, 1/2 (p = 1 mod 5, p = 1 mod 8: delta = 1/4):
        algebraic singularity (s-1)^{1/2} at s = 1 and W_T(x) ~ c x / (log x)^{3/2}:
        the walk is NOT O(x^{1-eps}).  These are valid T2 instances.
  * delta(T) = 3/4 (p != 1 mod 5 deleted):  (s-1)^{-1/2}, W_T(x) ~ c x / (log x)^{1/2}.

    n/experiments/math/rh-search/.venv/bin/python n/experiments/math/rh-search/numerics/gen/sieve-births/t2_deleted_births.py [N]
"""
import sys

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
mu, M, primes = tables(10 ** 7)
primes = primes[primes <= N]


def walk(deleted):
    """Cumulative walk with births = all primes p <= N with deleted(p) False."""
    arrow = np.ones(N + 1, dtype=np.int8)
    arrow[0] = 0
    for p in primes:
        p = int(p)
        if deleted(p):
            continue
        arrow[p::p] *= -1
        if p * p <= N:
            arrow[p * p::p * p] = 0
    return np.cumsum(arrow, dtype=np.int64)


cases = [
    ("none deleted (Moebius)", lambda p: False, None),
    ("T = {p = 1 mod 4}  (delta 1/2, chi_4-like)", lambda p: p % 4 == 1, 0.5),
    ("T = {p = 1 mod 3}  (delta 1/2, chi_3-like)", lambda p: p % 3 == 1, 0.5),
    ("T = {p = 1 mod 5}  (delta 1/4)", lambda p: p % 5 == 1, 0.25),
    ("T = {p = 1 mod 8}  (delta 1/4)", lambda p: p % 8 == 1, 0.25),
    ("T = {p != 1 mod 5} (delta 3/4)", lambda p: p % 5 != 1 and p != 5, 0.75),
]
marks = [10 ** k for k in range(3, 8) if 10 ** k <= N]
x = np.arange(N + 1, dtype=np.float64)
x[0] = 1.0
for name, deleted, delta in cases:
    W = walk(deleted)
    ratio_sqrt = np.abs(W[1000:]) / np.sqrt(x[1000:])
    print(f"\n{name}")
    print("   x        W(x)      W/sqrt(x)   W*(log x)^(2-2delta)/x")
    for m in marks:
        if delta is None:
            norm = float("nan")
        else:
            norm = W[m] * np.log(m) ** (2 - 2 * delta) / m
        print(f"  1e{len(str(m)) - 1}  {int(W[m]):>10d}  {W[m] / np.sqrt(m):>10.4f}  {norm:>12.5f}")
    print(f"   max_{{1e3<=x<=N}} |W(x)|/sqrt(x) = {float(ratio_sqrt.max()):.4f}")
