"""Tauberian lens: check of the deleted-births test (FRONTIER section 6, T2).

Births S = all primes except T.  classArrow_S has Dirichlet series
    D_T(s) = zeta(s)^-1 * prod_{p in T} (1 - p^-s)^-2
           = prod_{p not in T} (1 - p^-s) * prod_{p in T} (1 - p^-s)^-1.
If T has Dirichlet density d among the primes, D_T(s) ~ c (s-1)^(1-2d) near s = 1.

 * T = {p = 1 mod 4} (d = 1/2):  D_T(s) = (1 - 2^-s) L(s, chi_4) prod_{p = 3 mod 4} (1 - p^-2s),
   which is ANALYTIC at s = 1 and absolutely convergent apart from L(s, chi_4) for Re s > 1/2,
   so the walk is O(sqrt x) unconditionally (not linear, contrary to the FRONTIER example).
 * T = {p = 1 mod 5} (d = 1/4):  branch point (s-1)^(1/2): walk ~ c x / (log x)^(3/2), no power saving.
 * T = {p != 1 mod 5} (d = 3/4): (s-1)^(-1/2): walk ~ c x / (log x)^(1/2).
 * T = all primes > 30 (cofinite): walk ~ c x (true linear growth).

Prints sup |W(x)| / sqrt(x) and W(x)/x at checkpoints so the three regimes are visible.
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from common import tables  # noqa: E402


def walk(N, primes, unborn):
    """Partial sums of classArrow_S, S = primes minus {p: unborn(p)}."""
    arrow = np.ones(N + 1, dtype=np.int8)
    arrow[0] = 0
    for p in primes:
        p = int(p)
        if unborn(p):
            continue
        arrow[p::p] *= -1
        if p * p <= N:
            arrow[p * p::p * p] = 0
    return np.cumsum(arrow, dtype=np.int64)


def report(name, W, N):
    x = np.arange(1, N + 1, dtype=np.float64)
    ratio = np.abs(W[1:]) / np.sqrt(x)
    marks = [10 ** k for k in range(3, 8) if 10 ** k <= N]
    cells = "  ".join(f"1e{len(str(m)) - 1}: W={int(W[m]):+d} W/x={W[m] / m:+.5f} |W|/sqrt={abs(W[m]) / m ** 0.5:.3f}"
                      for m in marks)
    print(f"{name}\n   sup_x |W|/sqrt(x) = {float(ratio.max()):.3f} (at x={int(np.argmax(ratio)) + 1})\n   {cells}")


def main():
    N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
    mu, M, primes = tables(10 ** 7)
    primes = primes[primes <= N]
    W0 = walk(N, primes, lambda p: False)
    assert np.array_equal(W0[: N + 1], M[: N + 1].astype(np.int64)), "all-born walk must equal Mertens"
    report("T = empty (all born): Mertens M(x)", W0, N)
    report("T = {p = 1 mod 4}: predicted O(sqrt x) unconditionally [L(s,chi_4) pattern]",
           walk(N, primes, lambda p: p % 4 == 1), N)
    report("T = {p = 3 mod 4}: series (1-2^-s)/L(s,chi_4) * prod_{p=3 mod 4}(1-p^-2s)^-1 [zeros of L(chi_4)]",
           walk(N, primes, lambda p: p % 4 == 3), N)
    W = walk(N, primes, lambda p: p % 5 == 1)
    report("T = {p = 1 mod 5} (density 1/4): predicted ~ c x/(log x)^1.5", W, N)
    for m in (10 ** 5, 10 ** 6, 10 ** 7):
        if m <= N:
            print(f"      x={m:.0e}: W (log x)^1.5 / x = {W[m] * np.log(m) ** 1.5 / m:+.4f}")
    nonneg = np.nonzero(W[1:] >= 0)[0]
    print(f"      one-signedness: last x <= N with W(x) >= 0 is x = {int(nonneg[-1]) + 1 if len(nonneg) else 0}"
          "  (W < 0 afterwards: the one-sided bound W <= x^theta holds trivially, yet Landau gives nothing"
          " because the series has a real branch point at s = 1 -- this is where 'every prime is born' is used)")
    W = walk(N, primes, lambda p: p % 5 != 1 and p != 5)
    report("T = {p != 0,1 mod 5} (density 3/4): predicted ~ c x/(log x)^0.5", W, N)
    for m in (10 ** 5, 10 ** 6, 10 ** 7):
        if m <= N:
            print(f"      x={m:.0e}: W (log x)^0.5 / x = {W[m] * np.log(m) ** 0.5 / m:+.4f}")
    report("T = all primes > 30 (births 2..29 only): predicted linear, slope prod_{p<=29}(1-1/p)^2 = "
           f"{float(np.prod([(1 - 1 / p) ** 2 for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)])):.5f}",
           walk(N, primes, lambda p: p > 30), N)


if __name__ == "__main__":
    main()
