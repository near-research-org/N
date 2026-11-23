"""The leftover nuclear force (Pedro, 2026-11-05): nothing passes between nucleons; when they get close their
spins slow down (lose spin energy). Since mass is spin energy, that lost spin is the binding (the mass defect).
Nothing passes, so the effect starts only when the nucleons' quark loops overlap: at twice the loop radius.
Loop radius hbar/(m_q c) with m_q = 307 MeV (each quark's share of the proton's Y).
"""
import math
from scipy.optimize import brentq
hc, mq, mN = 197.327, 307.0, 938.92
rq = hc/mq; R = 2*rq
print(f"quark loop radius {rq:.3f} fm; nucleons start to touch at {R:.3f} fm")
print(f"(1) range of the nuclear force: {R:.2f} fm  (the pion's reach hbar/(m_pi c) = {hc/139.57:.2f} fm; measured effective range of the deuteron pull 1.75 fm)")
print(f"(2) nuclei packed with nucleons touching: radius = {R:.2f} fm x A^(1/3)  (measured: 1.2 fm for charge, 1.25 for matter)")
mu = mN/2; B = 2.2246
def f(V0):
    k = math.sqrt(2*mu*(V0 - B))/hc; kap = math.sqrt(2*mu*B)/hc
    return k/math.tan(k*R) + kap
V0 = brentq(f, B + 1, 200)
print(f"(3) depth the slowing must reach to bind the deuteron at {B} MeV with this range: {V0:.1f} MeV"
      f" ({100*V0/(2*3*mq):.1f}% of the two nucleons' quark spin energy, {2*3*mq:.0f} MeV)")
