"""Tauberian lens: numbers behind the obstructed routes (so nobody repeats them).

A. Mean square / two-point correlations.
   Exact identity:  M(x)^2 = Q(x) + 2 * sum_{h=1}^{x-1} C_h(x-h),
       Q(x) = #squarefree <= x,  C_h(y) = sum_{n<=y} mu(n) mu(n+h).
   So a bound |C_h(y)| <= C y^a uniform in 1 <= h <= x gives |M(x)| << x^((1+a)/2):
       a < 3/4 beats 7/8,  a < 2/3 gives the rung q = 3.  Available: a = 1 - o(1) at fixed h.
   Even square-root cancellation at every shift (a = 1/2) only gives exponent 3/4: the sum
   over shifts must itself cancel, and that cancellation IS the bound on M.

B. Character-twin hyperbola.  mu = f_chi * b_chi with walk(f_chi) = O(x^(1/2)) unconditionally
   and sum b_chi = O(x^(beta+eps)), beta = sup of real parts of zeros of zeta*L(chi).
   Hyperbola method gives M(x) << x^(E(beta)+eps), E(beta) = (2-beta)/(3-2 beta) >= beta,
   equality only at beta = 1: no self-improvement.

C. Renewal contraction.  J = h - J * nu_2 with nu_2 = sum_{m>=2} m^-sigma delta_{log m}:
   contraction in sup-norm with weight e^{eta U} needs zeta(sigma+eta) < 2, i.e. sigma+eta > 1.7286...

D. OAI seven-eighths ledger (read from source, NOT recompiled here):
   Endpoint.balancedExponent(delta, y) <= -49/440640 is the binding margin of the probe exponent 3/16.
   True minimum of -balancedExponent on [0,5/6] x [0,1/2] computed below; compare with the
   1/24 needed to move the abscissa from 7/8 to 5/6.
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from common import tables  # noqa: E402

import mpmath  # noqa: E402


def part_a(mu, M):
    print("== A. two-point correlations and the mean-square identity ==")
    x = 3000
    m = mu[: x + 1].astype(np.int64)
    Q = int(np.sum(m[1:] ** 2))
    total = 0
    for h in range(1, x):
        total += int(np.dot(m[1: x - h + 1], m[1 + h: x + 1]))
    print(f"x={x}: M^2={int(M[x]) ** 2}  Q={Q}  sum_h C_h(x-h)={total}  "
          f"identity M^2 = Q + 2*sum holds: {int(M[x]) ** 2 == Q + 2 * total}")
    for x in (10 ** 6, 10 ** 7):
        v = mu[: x + 2001].astype(np.float64) if x + 2000 < len(mu) else None
        if v is None:
            xx = len(mu) - 2001
            v = mu.astype(np.float64)
        else:
            xx = x
        base = v[1: xx + 1]
        vals = np.array([float(np.dot(base, v[1 + h: xx + 1 + h])) for h in range(1, 2001)])
        print(f"x={xx:.0e}: over shifts h=1..2000:  max|C_h(x)|/sqrt(x) = {np.abs(vals).max() / xx ** 0.5:.3f}  "
              f"rms/sqrt(x) = {np.sqrt(np.mean(vals ** 2)) / xx ** 0.5:.3f}  mean C_h = {vals.mean():+.1f}  "
              f"[random model rms/sqrt(x) ~ sqrt(prod(1-2/p^2)) = 0.568]")
        Qx = float(np.sum(v[1: xx + 1] ** 2))
        print(f"          (M(x)^2 - Q(x))/2 = {(float(M[xx]) ** 2 - Qx) / 2:+.1f} = sum over ALL shifts h<x of C_h(x-h); "
              f"-3x/pi^2 = {-3 * xx / np.pi ** 2:+.1f}")
    print("uniform exponent a for |C_h| -> exponent (1+a)/2 for M:")
    for a in (1.0, 0.75, 2 / 3, 0.5):
        print(f"   a = {a:.4f}  ->  (1+a)/2 = {(1 + a) / 2:.4f}")


def part_b():
    print("\n== B. character-twin hyperbola exponent map E(beta) = (2-beta)/(3-2beta) ==")
    for beta in (0.5, 0.6, 0.75, 5 / 6, 0.875, 0.95, 1.0):
        e = (2 - beta) / (3 - 2 * beta)
        print(f"   beta = {beta:.4f}  ->  E = {e:.4f}   E - beta = {e - beta:+.4f}")


def part_c():
    print("\n== C. renewal contraction threshold ==")
    root = mpmath.findroot(lambda s: mpmath.zeta(s) - 2, 1.7)
    print(f"   zeta(s) = 2 at s = {float(root):.6f}: the positive-weight identity alone is contractive only for "
          f"sigma + eta > {float(root):.4f}")


def part_d():
    print("\n== D. OAI ledger margin (Endpoint.balancedExponent), read from source ==")

    def neg_bal(delta, y):
        den = (37 + 34 * y) / 18
        pw = (7 + 18 * y + 8 * y * y) / 9
        bal_den = (5 / 6 - delta) * den + delta * pw
        cutoff = 1 + delta * pw / (2 * bal_den)
        rows = 1 - 5 / 6 + (5 / 6 - delta) * cutoff
        bal = -(1 / 48) + (2 / 3) * delta + delta * (0.5 - y) / 6 - (13 / 16) * (1 - rows)
        return -bal

    best = (1e9, None, None)
    for delta in np.linspace(0, 5 / 6, 20001):
        for y in np.linspace(0, 0.5, 51):
            v = neg_bal(delta, y)
            if v < best[0]:
                best = (v, delta, y)
    print(f"   min over [0,5/6]x[0,1/2] of -balancedExponent = {best[0]:.6e} at delta = {best[1]:.5f}, y = {best[2]:.3f}"
          f"   (79/204 = {79 / 204:.5f})")
    print(f"   proved lower bound in the library: 49/440640 = {49 / 440640:.6e}")
    print(f"   needed to reach the rung q = 3: 7/8 - 5/6 = 1/24 = {1 / 24:.6e}  "
          f"(ratio to the true margin: {(1 / 24) / best[0]:.0f}x)")


def main():
    mu, M, _ = tables(10 ** 7)
    part_a(mu, M)
    part_b()
    part_c()
    part_d()


if __name__ == "__main__":
    main()
