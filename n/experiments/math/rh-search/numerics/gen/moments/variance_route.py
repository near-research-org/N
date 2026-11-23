"""Pre-screen for the L2 / variance route (lens: mean values).

Objects (exact, from numerics/common.py tables up to 10^7):
  M(n)                    Mertens function = N.walk n
  V(X,H) = (1/X) * sum_{X <= x < 2X-H} (M(x+H) - M(x))^2      variance of mu in short intervals
  I_sigma(X) = int_1^X M(x)^2 x^{-2 sigma - 1} dx              L2 horizon at abscissa sigma

Checks
  (a) V(X, X^delta)/H for several delta.  Square-root cancellation on average means
      V/H = O(X^eps); the diagonal term alone gives 6/pi^2 = 0.6079.  The route needs
      V(X, X^delta) <= H^2 X^{-kappa} with kappa > 1/3 for some 1/3 < delta < 5/6.
  (b) the elementary telescoping lemma used by the route:
      |M(2X) - M(X)| <= (X/H) * sqrt(V(X,H)) + 3H + 2      (checked, not assumed).
  (c) I_sigma(X) for sigma = sigma_q, q = 3,5,7,11 and sigma = 1/2: saturation for sigma > 1/2,
      logarithmic growth at 1/2.
  (d) Plancherel: I_{5/6}(infinity) = (1/2pi) int |1/((5/6+it) zeta(5/6+it))|^2 dt  if zeta has no
      zero with real part > 5/6.  Compare I_{5/6}(10^7) with the t-integral over |t| <= T.
Numerical agreement is evidence only ("numerically consistent up to 10^7").
"""
import math
import sys

import numpy as np

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402


def variance(M, X, H):
    lo, hi = X, 2 * X - H
    diff = (M[lo + H:hi + H].astype(np.int64) - M[lo:hi].astype(np.int64)).astype(np.float64)
    return float(np.dot(diff, diff)) / X


def horizon_L2(M, sigma, marks):
    n = np.arange(1, len(M) - 1, dtype=np.float64)
    w = (n ** (-2 * sigma) - (n + 1) ** (-2 * sigma)) / (2 * sigma)
    c = np.cumsum(M[1:-1].astype(np.float64) ** 2 * w)
    return [float(c[m - 2]) for m in marks]


def main():
    N = 10 ** 7
    mu, M, _ = tables(N)
    X = N // 2
    print(f"(a),(b)  X = {X}, window [X, 2X];  6/pi^2 = {6 / math.pi ** 2:.4f}")
    print("  delta    H        V(X,H)        V/H      V/H^2     kappa=-log(V/H^2)/log X   "
          "telescoping rhs   |M(2X)-M(X)|")
    actual = abs(int(M[2 * X]) - int(M[X]))
    for delta in (0.15, 0.2, 0.25, 1 / 3, 0.4, 0.5, 0.6, 0.7, 0.8):
        H = int(round(X ** delta))
        V = variance(M, X, H)
        kappa = -math.log(V / H ** 2) / math.log(X)
        rhs = (X / H) * math.sqrt(V) + 3 * H + 2
        print(f"  {delta:.3f}  {H:7d}  {V:12.2f}  {V / H:8.4f}  {V / H ** 2:.3e}   {kappa:.4f}"
              f"                    {rhs:12.1f}      {actual}")
    print("  (route needs kappa > 1/3 at some 1/3 < delta < 5/6, uniformly in X; "
          "RH gives kappa = delta - eps;")
    print("   the zero-free half-plane Re s > 7/8 gives only kappa = delta - 3/4 - eps.)")

    marks = [10 ** k for k in range(3, 8)]
    print("(c)  I_sigma(X) = int_1^X M(x)^2 x^(-2 sigma - 1) dx")
    print("  sigma      " + "  ".join(f"X=1e{len(str(m)) - 1:<8d}" for m in marks))
    for label, sigma in (("5/6 (q=3)", 5 / 6), ("0.7 (q=5)", 0.7), ("9/14 (q=7)", 9 / 14),
                         ("13/22 (q=11)", 13 / 22), ("0.52", 0.52), ("1/2", 0.5)):
        vals = horizon_L2(M, sigma, marks)
        print(f"  {label:12s} " + "  ".join(f"{v:10.6f}" for v in vals))

    # (d) Plancherel comparison at sigma = 5/6
    import mpmath
    mpmath.mp.dps = 15
    sigma = 5 / 6
    T, step = 400.0, 0.02
    ts = np.arange(0.0, T + step / 2, step)
    vals = np.empty(len(ts))
    for k, t in enumerate(ts):
        s = mpmath.mpc(sigma, t)
        vals[k] = float(1 / (abs(s) ** 2 * abs(mpmath.zeta(s)) ** 2))
    integral = 2 * float(np.trapezoid(vals, ts)) / (2 * math.pi)
    # tail |t| > T: mean value of |1/zeta(sigma+it)|^2 is zeta(2 sigma)/zeta(4 sigma)
    mean = float(mpmath.zeta(2 * sigma) / mpmath.zeta(4 * sigma))
    tail = 2 * mean / T / (2 * math.pi)
    I = horizon_L2(M, sigma, [N])[0]
    print(f"(d)  sigma = 5/6:  I(10^7) = {I:.6f};  (1/2pi) int_|t|<={T:.0f} = {integral:.6f}; "
          f"heuristic tail = {tail:.6f}; sum = {integral + tail:.6f}")


if __name__ == "__main__":
    main()
