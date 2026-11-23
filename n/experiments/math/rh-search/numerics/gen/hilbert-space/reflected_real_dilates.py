"""Reflected Nyman-Beurling criterion below the critical line: integer versus real dilates.

Target chi' = 1_{x>=1}; vectors {x/theta}, theta in (1/q) * {q, q+1, ..., N}  (so 1 <= theta <= N/q),
constraint sum a_theta/theta = 0  (functions supported on [1,inf), jumps on the lattice (1/q)Z).
After the substitution y = q x this is: target 1_{y>=q}, vectors r_n(y) = {y/n}, q <= n <= N, and
   dist_x^2 = q^{2 sigma} * dist_y^2 .
q = 1 is the integer-dilate (Baez-Duarte / Bagchi) problem.  As q -> inf (and N/q -> inf) the span
exhausts Beurling's space, whose distance is
   D(sigma)^2 = (1 - prod_{Re rho > sigma} |1 - 2 sigma/rho|^2) / (2 sigma)
              = c*(sigma) := (1 - (xi(2 sigma)/xi(0))^2)/(2 sigma)    iff zeta has no zero with Re rho < sigma.
Finding: for sigma < 1/2 the integer-dilate limit is strictly larger than c*(sigma) (the closed
integer span lies in the step functions on unit cells); refinement in q moves the value toward c*.
"""
import sys
import math
import time

import numpy as np
import mpmath as mp

sys.path.insert(0, "n/experiments/math/rh-search/numerics/gen/hilbert-space")
from gram_sigma import gram, c_star  # noqa: E402

mp.mp.dps = 30
NMAX = 1600
QS = [1, 2, 3, 4, 6, 8, 12, 16]
NS = [200, 400, 800, 1600]

for sigma in (1 / 6, 0.25, 0.4):
    t0 = time.time()
    s = 2 * sigma
    G, bvec, chi2 = gram(NMAX, sigma)
    z_s = float(mp.zeta(s))
    n_all = np.arange(1, NMAX + 1, dtype=np.float64)
    print(f"\nsigma = {sigma:.4f}   c*(sigma) = {c_star(sigma):.6f}   [Gram {NMAX}x{NMAX} in {time.time()-t0:.0f}s, "
          f"cond = {np.linalg.cond(G):.1e}]")
    print("   q \\ N   " + "  ".join(f"{N:>9d}" for N in NS) + "     (entries: q^{2 sigma} * dist^2 ; theta_max = N/q)")
    for q in QS:
        vals = []
        for N in NS:
            idx = np.arange(q - 1, N)
            Gs = G[np.ix_(idx, idx)]
            n = n_all[idx]
            b = -q ** (1 - s) / (n * (1 - s)) - n ** (-s) * z_s / s
            c = 1 / n
            sol = np.linalg.solve(Gs, np.column_stack([b, c]))
            gb, gc = sol[:, 0], sol[:, 1]
            unc = q ** (-s) / s - b @ gb
            con = unc + (c @ gb) ** 2 / (c @ gc)
            vals.append(q ** s * con)
        print(f"  {q:>3d}      " + "  ".join(f"{v:>9.6f}" for v in vals))
