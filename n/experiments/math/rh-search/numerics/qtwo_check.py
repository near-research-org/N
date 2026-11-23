"""Rung q = 2 numerics (battery test T6) for n/experiments/math/rh-search/lean/QTwo.lean.

QTwo.lean proves J 2 U -> 0 from the decomposition (RHCore
`FTNDynamics.J_two_eq_harmonic_spin_sub_boundary`, U >= 0)

    J 2 (log x) = H(x) - B(x),   H(x) = sum_{n<=x} mu(n)/n,   B(x) = M(x)/x,

with H -> 0 (`Erdos970.mu_pnt_alt`) and B -> 0 (`Erdos970.M_isLittleO`).  This script
checks on the tables that
  * the integral definition, evaluated independently as
        int_0^{log x} M(floor(e^u)) e^{-u} du = sum_{k=1}^{x-1} M(k) (1/k - 1/(k+1)),
    agrees with H(x) - B(x) at every integer x <= N;
  * H, B and J 2 shrink along x = 10^k.
Numerical agreement is evidence, never proof; the proof is the CLEAN Lean file.

    n/experiments/math/rh-search/.venv/bin/python n/experiments/math/rh-search/numerics/qtwo_check.py [N]
"""
import sys

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
mu, M, _ = tables(N)
n = np.arange(N + 1, dtype=np.float64)
n[0] = 1.0

harmonic = np.cumsum(mu / n)            # H(x); entry 0 is 0 because mu[0] = 0
boundary = M / n                        # B(x) = M(x)/x
closed = harmonic - boundary            # closed form of J 2 (log x)

# independent evaluation of the integral definition, exact on each step [log k, log(k+1))
steps = M[1:N] * (1.0 / n[1:N] - 1.0 / n[2:N + 1])
integral = np.concatenate(([0.0, 0.0], np.cumsum(steps)))   # integral[x] = sum_{k<=x-1}
assert len(integral) == N + 1

gap = float(np.max(np.abs(closed[1:] - integral[1:])))
print(f"tables to N = {N:,}; M(N) = {int(M[N])}")
print(f"max over 1 <= x <= N of |integral definition - (H(x) - B(x))| = {gap:.3e}")
print(f"{'x':>10} {'H(x)':>13} {'B(x)=M(x)/x':>13} {'J 2 (log x)':>13} "
      f"{'sup |J 2| on [x/10, x]':>24} {'sup |H| on [x/10, x]':>22} {'sup |B| on [x/10, x]':>22}")
k = 1
while 10 ** k <= N:
    x = 10 ** k
    lo = max(1, x // 10)
    print(f"{x:>10} {harmonic[x]:>+13.6e} {boundary[x]:>+13.6e} {closed[x]:>+13.6e} "
          f"{float(np.max(np.abs(closed[lo:x + 1]))):>24.3e} "
          f"{float(np.max(np.abs(harmonic[lo:x + 1]))):>22.3e} "
          f"{float(np.max(np.abs(boundary[lo:x + 1]))):>22.3e}")
    k += 1
