"""Lever: restrict the prime-sum size class x = ḡ/δ to x ≤ 1/2 − η (zeros cannot
coexist with maximally large auxiliary prime sums). Record θ as a function of η."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def maxE(b, l, kappa, xmax, alpha=5/6, n=400):
    d = np.linspace(1e-4, alpha, n)[:, None]
    x = np.linspace(0, xmax, 81)[None, :]
    c = 2 / (3 * kappa)
    D = 3 - (1 + c) * x
    P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    R = 1 - d + (alpha - d) * d * P / (2 * J)
    h = (1 + b + 3 * l) / 2
    E = -0.25 + b / 6 + 1.25 * l + (0.5 + l) * d + l * x * d - h * (1 - R)
    return E.max()

def record(xmax):
    def worst(l):
        B = 11 / 12 - l / 4
        kappa = min(1.0, max(13 / 18, 2 * B - 1))
        r = minimize_scalar(lambda b: maxE(b, l, kappa, xmax), bounds=(-0.2, 0.4),
                            method="bounded", options={"xatol": 1e-10})
        return r.fun
    return 11 / 12 - brentq(worst, 0.05, 0.4, xtol=1e-12) / 4

for eta in [0, 0.001, 0.005, 0.01, 0.05, 0.1, 0.25, 0.5]:
    print(f"x ≤ 1/2 − {eta:<5}: θ = {record(0.5 - eta):.6f}")
