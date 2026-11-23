"""The count exponent R(δ, x), rebuilt from its pieces (Liu §10, §29), so that each
moment input can be varied on its own.

A zero of class δ gives detectors of lengths r + m ≥ t with |M_r|² ≥ U^(δr),
|S_m|² ≥ U^(δm). Savings divided by δ, with prime-sum size x = ḡ/δ:
  Möbius second moment (9.1):   F_I(r) = r + 2x·z_M(r),  z_M = (1 − r)/2
  unweighted fourth moment (9.4): F_S(m) = 2m + 2x·z_S(m), z_S = (1 − 2m)/(6κ)
The zero picks the worst split r, so the short count is 1 − δ·max_r min(F_I, F_S).
Sixth-power amplification (9.3) gives the long count R_long(t) = 1 − α + (α − δ)t.
The detector cutoff t ∈ [1, 3/2] is ours to choose."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def R_count(d, x, kappa, alpha=5/6, gM=1.0, gS=1.0):
    def short(t):
        # worst split: the r where both moments give the same saving
        FI = lambda r: r + 2 * x * gM * (1 - r) / 2
        FS = lambda r: 2 * (t - r) + 2 * x * gS * (1 - 2 * (t - r)) / (6 * kappa)
        rs = np.linspace(t - 0.5, min(t, 1.0), 2001)
        best = np.minimum(FI(rs), FS(rs)).max()
        return 1 - d * best
    def worst(t):
        return max(short(t), 1 - alpha + (alpha - d) * t)
    r = minimize_scalar(worst, bounds=(1.0, 1.5), method="bounded", options={"xatol": 1e-10})
    return r.fun

def closed(d, x, kappa, alpha=5/6):
    c = 2 / (3 * kappa); D = 3 - (1 + c) * x; P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    return 1 - d + (alpha - d) * d * P / (2 * J)

k = 0.74991
for d, x in [(0.3886, 0.5), (0.2, 0.3), (0.6, 0.5)]:
    print(f"δ={d}, x={x}: rebuilt R = {R_count(d, x, k):.6f}, Liu's closed form = {closed(d, x, k):.6f}")
print("critical class R:", round(R_count(0.38858, 0.5, k), 6), "(should be 2/3)")

print()
k, d0, x0 = 0.74991, 0.38858, 0.5
R0 = R_count(d0, x0, k)
h = 0.01
for name, kw in [("Möbius moment prime length z_M ×(1+η)", dict(gM=1 + h)),
                 ("fourth moment prime length z_S ×(1+η)", dict(gS=1 + h)),
                 ("amplification α − η", dict(alpha=5/6 - h))]:
    dR = (R_count(d0, x0, k, **kw) - R0) / h
    print(f"{name}: dR/dη = {dR:+.4f}  →  record dB/dη ≈ {-0.153 * -dR:+.4f}")
