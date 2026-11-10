"""Strong gravity from what is locked: time is energy, and everything weighs its energy at every height.

Lowering a clock by dPhi takes out (its energy) x dPhi/c^2, and its energy is what it weighs at that height,
so dE/E = dPhi/c^2 all the way down: clock rate e^(Phi/c^2), never zero. Rulers shrink by the same share
(clocks_pull.py), so light's speed is c e^(2 Phi/c^2), a refractive index n = e^(2GM/(r c^2)).
1. First order: 1 - 2GM/rc^2 + 2(GM/rc^2)^2 in the clock, 1 + 2GM/rc^2 in rulers: Einstein's beta = gamma = 1.
2. No horizon: no radius where clocks stop.
3. The shadow: light is captured below b = min r n(r) = 2e GM/c^2 (Einstein 3 sqrt3 = 5.196).
"""
import math
from scipy.optimize import minimize_scalar
print("1. clock e^(-2u) = 1 - 2u + 2u^2 (Einstein's beta = 1); rulers e^(2u) = 1 + 2u (gamma = 1); u = GM/(r c^2)")
for r in (2.0, 1.0, 0.5, 0.1):
    print(f"2. at r = {r} GM/c^2 the clock runs at {math.exp(-1/r):.3g} of the far rate (never zero: no horizon)")
res = minimize_scalar(lambda r: r*math.exp(2/r), bounds=(0.5, 10), method="bounded")
b = res.fun; gr = 3*math.sqrt(3)
print(f"3. capture below b = {b:.4f} GM/c^2 (2e = {2*math.e:.4f}); Einstein {gr:.4f}; ratio {b/gr:.4f}; deviation delta = {b/gr - 1:+.3f}")
print("   EHT: Sgr A* delta = -0.08 +- 0.09 (VLTI), M87* within ~10%. The earlier 1PN pull carried to strong field gave 1.060 (superseded)")
