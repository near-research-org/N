"""Sensitivity of the record B to each analytic input of Liu's system.
Each lever is an improvement of size η in one input; dB/dη is the payoff."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def maxE(b, l, kappa, alpha=5/6, Rshift=0.0, cdelta=0.5, z=0.0, n=400):
    d = np.linspace(1e-4, alpha, n)[:, None]
    x = np.linspace(0, 0.5, 81)[None, :]
    c = 2 / (3 * kappa)
    D = 3 - (1 + c) * x
    P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    R = 1 - d + (alpha - d) * d * P / (2 * J) - Rshift
    h = (1 + b + 3 * l) / 2
    E = -0.25 - z + b / 6 + 1.25 * l + (cdelta + l) * d + l * x * d - h * (1 - R)
    return E.max()

def record(kfree=None, **kw):
    def worst(l):
        B = 11 / 12 - l / 4
        kappa = kfree if kfree is not None else min(1.0, max(13 / 18, 2 * B - 1))
        r = minimize_scalar(lambda b: maxE(b, l, kappa, **kw), bounds=(0.0, 0.3),
                            method="bounded", options={"xatol": 1e-10})
        return r.fun
    return 11 / 12 - brentq(worst, 0.1, 0.25, xtol=1e-12) / 4

base = record()
print(f"baseline B = {base:.7f}")
eta = 1e-3
levers = {
    "count exponent R lowered by η (better large-values / zero-class count)": dict(Rshift=eta),
    "amplification exponent α lowered by η": dict(alpha=5/6 - eta),
    "joint conductor-deficit slope δ/2 lowered by η": dict(cdelta=0.5 - eta),
    "constant saving η in the nonprincipal exponent (contour/Gram/functional eq.)": dict(z=eta),
}
for name, kw in levers.items():
    B = record(**kw)
    print(f"{(B - base) / eta:+.4f} per unit   {name}")
for k in [0.74, 0.73, 13 / 18]:
    print(f"moment κ = {k:.4f} unconditionally (no κ = 2B−1 bootstrap): B = {record(kfree=k):.7f}")

# Does the lever only need to work near the critical class (δ ≈ ξ, x = 1/2)?
def maxE_local(b, l, kappa, eta, win, n=400):
    alpha = 5 / 6
    d = np.linspace(1e-4, alpha, n)[:, None]
    x = np.linspace(0, 0.5, 81)[None, :]
    c = 2 / (3 * kappa)
    D = 3 - (1 + c) * x
    P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    near = (np.abs(d - 0.3886) < win) & (x > 0.5 - win)
    R = 1 - d + (alpha - d) * d * P / (2 * J) - eta * near
    h = (1 + b + 3 * l) / 2
    E = -0.25 + b / 6 + 1.25 * l + (0.5 + l) * d + l * x * d - h * (1 - R)
    return E.max()

def record_local(eta, win):
    def worst(l):
        B = 11 / 12 - l / 4
        kappa = min(1.0, max(13 / 18, 2 * B - 1))
        r = minimize_scalar(lambda b: maxE_local(b, l, kappa, eta, win), bounds=(0.0, 0.3),
                            method="bounded", options={"xatol": 1e-10})
        return r.fun
    return 11 / 12 - brentq(worst, 0.1, 0.25, xtol=1e-12) / 4

for win in [0.2, 0.1, 0.05, 0.02]:
    B = record_local(1e-3, win)
    print(f"count lowered by 1e-3 only within ±{win} of the critical class: dB/dη = {(B - base) / 1e-3:+.4f}")
