"""The ladder behind the open goal: one rung per prime q.

Rung q of G is "J q U converges as U → ∞", where
    σ_q·J q (log x) = Σ_{n≤x} μ(n) n^{-σ_q} − M(x) x^{-σ_q},   σ_q = 1/2 + 1/q.
If it converges, the limit must be 1/(σ_q ζ(σ_q)) (0 at q = 2), and convergence for a
single q ≥ 3 already forces ζ(s) ≠ 0 on Re s > σ_q (both kernel-checked in RHCore).

This prints, for each rung, the abscissa, whether the unconditional 7/8 abscissa reaches
it, the forced limit, and how far the computed curve is from that limit on [x/10, x].
Agreement is consistent with RH; it is not evidence that any rung q ≥ 3 is provable.

    n/experiments/math/rh-search/.venv/bin/python n/experiments/math/rh-search/numerics/ladder.py [N]
"""
import sys

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import J_curve, J_limit_if_convergent, sigma_q, tables  # noqa: E402

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
mu, M, primes = tables(N)
UNCONDITIONAL_ABSCISSA = 7 / 8

print(f"tables to N = {N:,}; M(N) = {int(M[N])}")
print(f"{'q':>5} {'σ_q':>8} {'reached by 7/8?':>16} {'forced limit':>13} "
      f"{'J at N':>11} {'max |J − limit| on [N/10, N]':>30} {'× N^(σ_q − 1/2)':>16}")
for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 101, 1009, 10007):
    s = sigma_q(q)
    curve = J_curve(q, mu, M)
    limit = J_limit_if_convergent(q)
    dev = float(np.max(np.abs(curve[N // 10:] - limit)))
    reached = "yes" if s > UNCONDITIONAL_ABSCISSA else "no"
    print(f"{q:>5} {s:>8.5f} {reached:>16} {limit:>13.6f} {curve[N]:>11.6f} {dev:>30.3e} "
          f"{dev * N ** (s - 0.5):>16.3f}")
print("\nThe last column rescales the deviation by N^(σ_q − 1/2): it stays O(1) across rungs,")
print("which is what |M(x)| ≲ √x on this range predicts. Nothing here distinguishes a rung")
print("that is provable from one that is not; the proof status is set by zero-free regions.")
