"""Locate the worst split (t, r, m) at the critical class, using count.py's formulas."""
import numpy as np
from scipy.optimize import minimize_scalar
d, x, kappa, alpha = 0.38858, 0.5, 0.74991, 5/6
FI = lambda r: r + x * (1 - r)
FS = lambda m: 2 * m + 2 * x * (1 - 2 * m) / (6 * kappa)
def short(t):
    rs = np.linspace(t - 0.5, min(t, 1.0), 20001)
    v = np.minimum(FI(rs), FS(t - rs)); i = v.argmax()
    return 1 - d * v[i], rs[i]
def worst(t): return max(short(t)[0], 1 - alpha + (alpha - d) * t)
t = minimize_scalar(worst, bounds=(1, 1.5), method="bounded", options={"xatol": 1e-12}).x
R, r = short(t)
print(f"t*={t:.5f} r*={r:.5f} m*={t-r:.5f} R={R:.6f} FI={FI(r):.5f} FS={FS(t-r):.5f}")
print(f"thresholds: |M|^2 >= U^{d*r:.4f}, |S|^2 >= U^{d*(t-r):.4f}")
print("predicted count exponents: M-moment 1-d*r =", round(1-d*r,4), " S 4th-moment 1-2*d*m =", round(1-2*d*(t-r),4))
