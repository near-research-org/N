"""T6 check of the abscissa transfer identity proved in lean/Monotone.lean
(`RHMonotone.J_eq_damped_add_integral`):

    J q' U = e^{-δU} J q U + δ ∫_0^U e^{-δv} J q v dv,   δ = σ_{q'} − σ_q.

With U = log x (x integer) and v = log t the integral is exact piece by piece, because
on t ∈ [n, n+1):  J q (log t) = J q (log n) + M(n) (n^{-σ} − t^{-σ}) / σ.

Numerical agreement is evidence only; the identity itself is kernel-checked.
"""
import sys

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import J_curve, sigma_q, tables  # noqa: E402


def transfer_rhs(q, qp, mu, M):
    s, sp = sigma_q(q), sigma_q(qp)
    d = sp - s
    Jq = J_curve(q, mu, M)
    n = np.arange(len(mu), dtype=np.float64)
    n[0] = 1.0
    a = n ** (-d) - (n + 1.0) ** (-d)
    b = n ** (-d - s) - (n + 1.0) ** (-d - s)
    piece = (Jq + M * n ** (-s) / s) * a / d - (M / s) * b / (d + s)
    piece[0] = 0.0
    # integral over [1, x) = sum of pieces n = 1..x-1
    integral = np.concatenate(([0.0, 0.0], np.cumsum(piece[1:-1])))
    return n ** (-d) * Jq + d * integral


def main():
    n = 10 ** 7
    mu, M, _ = tables(n)
    worst = 0.0
    for q, qp in ((3, 2), (5, 3), (7, 2), (101, 7), (1009, 5), (1009, 2)):
        lhs = J_curve(qp, mu, M)
        rhs = transfer_rhs(q, qp, mu, M)
        err = np.abs(lhs[1:] - rhs[1:])
        worst = max(worst, float(err.max()))
        marks = "  ".join(f"x=1e{k}: lhs={lhs[10 ** k]:+.9f} rhs={rhs[10 ** k]:+.9f}"
                          for k in (3, 5, 7))
        print(f"q={q:5d} -> q'={qp:3d}  max|lhs-rhs| on [1,{n}] = {float(err.max()):.3e} | {marks}")
    print(f"worst absolute discrepancy: {worst:.3e}")


if __name__ == "__main__":
    main()
