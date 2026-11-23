"""Tauberian lens, route A pre-screen: one-sided extremes of the horizon integral.

J_sigma(x) := integral_1^x M(t) t^(-sigma-1) dt  (= RHCore `J q (log x)` when sigma = 1/2 + 1/q).

Landau's theorem (1905) applied to C - J >= 0 shows: if J_sigma is bounded on ONE side
then zeta has no zeros with Re s > sigma.  This script only pre-screens the numbers that
the reduction talks about; numerical agreement is evidence, never proof.

Checks (all exact piecewise formulas, x <= 1e7):
  1. sup_x J_sigma(x) and inf_x J_sigma(x); conjectured closed form sup = (1 - 2^-sigma)/sigma.
     On [n, n+1) M is constant so J is monotone there: sup over reals = sup over integers.
  2. Laplace identity  integral_1^inf J_sigma(x) x^(-z-1) dx = 1/(z (z+sigma) zeta(z+sigma)).
  3. Averaging identity (sigma' = sigma + d, d > 0):
        J_sigma'(x) = x^-d J_sigma(x) + d * integral_1^x J_sigma(t) t^(-d-1) dt,
     a probability average of {J_sigma(t): t <= x}; hence sup J is nonincreasing in sigma.
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from common import tables, J_curve  # noqa: E402

import mpmath  # noqa: E402


def limit_value(s):
    if abs(s - 1.0) < 1e-15:
        return 0.0
    return float(1 / (s * mpmath.zeta(s)))


def main():
    N = 10 ** 7
    mu, M, _ = tables(N)
    n = np.arange(N + 1, dtype=np.float64)
    n[0] = 1.0
    sig_list = [("q=2", 1.0), ("7/8", 0.875), ("q=3", 5 / 6), ("3/4", 0.75), ("q=5", 0.7),
                ("q=7", 0.5 + 1 / 7), ("q=11", 0.5 + 1 / 11), ("q=101", 0.5 + 1 / 101),
                ("q=1009", 0.5 + 1 / 1009), ("1/2", 0.5), ("0.45", 0.45), ("0.40", 0.40)]
    print("== 1. one-sided extremes of J_sigma on 1 <= x <= 1e7 ==")
    print("name    sigma    sup J      argsup  (1-2^-s)/s  | inf J      arginf    | limit L    "
          "| sup(J-L) x>=1e3  inf(J-L) x>=1e3 | on [5e6,1e7]: sup(J-L) inf(J-L)")
    curves = {}
    for name, s in sig_list:
        c = J_curve(2, mu, M, sigma=s)
        curves[name] = c
        body = c[1:]
        imax = int(np.argmax(body)) + 1
        imin = int(np.argmin(body)) + 1
        L = limit_value(s)
        late = c[1000:] - L
        tail = c[N // 2:] - L
        print(f"{name:7s} {s:.5f}  {c[imax]:+.6f}  {imax:6d}  {(1 - 2 ** -s) / s:+.6f}  | "
              f"{c[imin]:+.6f}  {imin:8d}  | {L:+.6f}  | {late.max():+.3e}  {late.min():+.3e}      | "
              f"{tail.max():+.3e} {tail.min():+.3e}")

    print()
    print("== 2. Laplace identity for sigma = 5/6 (q = 3) ==")
    s = 5 / 6
    c = curves["q=3"]
    Mf = M.astype(np.float64)
    a = n[1:N]          # n = 1 .. N-1
    b = n[2:N + 1]      # n + 1
    Jn = c[1:N]
    Mn = Mf[1:N]
    for z in (0.5, 1.0, 2.0):
        seg0 = (a ** -z - b ** -z) / z
        seg1 = (a ** -(s + z) - b ** -(s + z)) / (s + z)
        lhs = float(np.sum(Jn * seg0 + (Mn / s) * (a ** -s * seg0 - seg1)))
        tail = limit_value(s) * N ** -z / z
        rhs = float(1 / (z * (z + s) * mpmath.zeta(z + s)))
        print(f"z={z:3.1f}: sum to 1e7 = {lhs:+.9f}  + tail estimate {tail:+.3e}  = {lhs + tail:+.9f}"
              f"   closed form 1/(z(z+s)zeta(z+s)) = {rhs:+.9f}   diff = {lhs + tail - rhs:+.2e}")

    print()
    print("== 3. averaging identity: J_{5/6+d}(x) = x^-d J_{5/6}(x) + d int_1^x J_{5/6}(t) t^(-d-1) dt ==")
    for d, name in ((1 / 6, "q=2"), (0.875 - 5 / 6, "7/8")):
        seg0 = (a ** -d - b ** -d) / d
        seg1 = (a ** -(s + d) - b ** -(s + d)) / (s + d)
        pieces = Jn * seg0 + (Mn / s) * (a ** -s * seg0 - seg1)
        integral = np.concatenate(([0.0, 0.0], np.cumsum(pieces)))  # integral[x] for integer x
        target = curves[name]
        worst = 0.0
        for x in (10, 1000, 10 ** 5, 10 ** 6, 10 ** 7):
            val = x ** -d * c[x] + d * integral[x]
            worst = max(worst, abs(val - target[x]))
        print(f"d={d:.5f} (target sigma {s + d:.5f}): max |rhs - J_sigma'(x)| over x in "
              f"{{10,1e3,1e5,1e6,1e7}} = {worst:.2e}")

    print()
    print("== 4. how large would a counterexample be? ==")
    print("A zero rho = beta + i gamma with beta > sigma contributes ~ x^(beta-sigma)/(gamma^2 |zeta'(rho)|) to J.")
    print("Zeros are verified on the critical line for |gamma| <= 3e12, so with sigma = 5/6 a violation of")
    print("sup J = J(2) needs x^(beta-5/6) >~ gamma^2 ~ 1e25, i.e. x >~ 1e25^(1/(beta-5/6)) >= 1e600.")
    print("=> this table can only confirm formulas, it cannot test the crux.")


if __name__ == "__main__":
    main()
