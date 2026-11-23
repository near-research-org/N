"""The count is R = (1 − δ) + λ·loss, with loss = (α − δ)δP/(2J). Here 1 − δ is the
density hypothesis for the sextic family, and λ = 1 is what is proved today.
How does the record depend on λ?"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def maxE(b, l, kappa, lam, alpha=5/6, n=400):
    d = np.linspace(1e-4, alpha, n)[:, None]
    x = np.linspace(0, 0.5, 81)[None, :]
    c = 2 / (3 * kappa)
    D = 3 - (1 + c) * x
    P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    R = 1 - d + lam * (alpha - d) * d * P / (2 * J)
    h = (1 + b + 3 * l) / 2
    E = -0.25 + b / 6 + 1.25 * l + (0.5 + l) * d + l * x * d - h * (1 - R)
    return E.max()

def record(lam):
    def worst(l):
        B = 11 / 12 - l / 4
        kappa = min(1.0, max(13 / 18, 2 * B - 1))
        r = minimize_scalar(lambda b: maxE(b, l, kappa, lam), bounds=(-0.2, 0.4),
                            method="bounded", options={"xatol": 1e-10})
        return r.fun
    return 11 / 12 - brentq(worst, 0.05, 0.4, xtol=1e-12) / 4

for lam in [1.0, 0.99, 0.95, 0.9, 0.75, 0.5, 0.0]:
    print(f"λ = {lam:4.2f} (loss kept): θ = {record(lam):.6f}")
