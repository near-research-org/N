"""Rebuild Liu's exponent comparison system (arXiv 2610.12234, §18, §29–30) and
measure how the record moves when one analytic input improves.

B = 11/12 - ℓ/4 (direct vs principal). Feasible when, for every zero class
δ ∈ (0, α] and amplitude class x ∈ [0, 1/2],
  E(δ,x) = -1/4 + b/6 + 5ℓ/4 + (1/2+ℓ)δ + ℓxδ - h(1 - R) ≤ 0,   h = (1+b+3ℓ)/2,
  R = 1 - δ + (α-δ)δP/(2J),  J = (α-δ)D + δP,
  D = 3 - (1+c)x,  P = (2-cx)(1-x),  c = 2/(3κ),
with the moment hypothesis κ ≥ 2B - 1, 13/18 ≤ κ ≤ 1.
α = 5/6 is the sixth-power amplification exponent.
"""
import sys
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def maxE(b, l, kappa, alpha, n=400):
    d = np.linspace(1e-4, alpha, n)[:, None]
    x = np.linspace(0, 0.5, 81)[None, :]
    c = 2 / (3 * kappa)
    D = 3 - (1 + c) * x
    P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    R = 1 - d + (alpha - d) * d * P / (2 * J)
    h = (1 + b + 3 * l) / 2
    E = -0.25 + b / 6 + 1.25 * l + (0.5 + l) * d + l * x * d - h * (1 - R)
    return E.max()

def best_l(alpha, kmin=13 / 18):
    """Largest selected-prime length ℓ (smallest B) with a feasible b."""
    def worst(l):
        B = 11 / 12 - l / 4
        kappa = min(1.0, max(kmin, 2 * B - 1))
        r = minimize_scalar(lambda b: maxE(b, l, kappa, alpha), bounds=(0.0, 0.3),
                            method="bounded", options={"xatol": 1e-9})
        return r.fun
    return brentq(worst, 0.15, 0.2, xtol=1e-12)

def record(alpha, kmin=13 / 18):
    return 11 / 12 - best_l(alpha, kmin) / 4

if __name__ == "__main__":
    print(f"OpenAI moment range (κ ≥ 3/4), α = 5/6: B = {record(5/6, 3/4):.6f}")
    base = record(5 / 6)
    print(f"Liu moment range (κ ≥ 13/18), α = 5/6: B = {base:.6f}   (Liu: 0.874957)")
    for a in [5/6 - 0.001, 5/6 - 0.01, 0.8, 0.75]:
        print(f"α = {a:.4f}: B = {record(a):.6f}   ΔB = {record(a) - base:+.6f}")
