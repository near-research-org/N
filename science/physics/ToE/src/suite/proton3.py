"""One geometry for the proton: quark + diquark, quarks as loop-shells (radius hbar/(m_q c), m_q from the Y).

proton = u + [ud], neutron = d + [ud]; single quark at +2d/3, diquark at -d/3 (placed by mass), the diquark's
two quarks at +-s/2 across the axis. Electric energy, proton minus neutron:
   own shells: (1 - 2/3) alpha hbar c / (2 R);  pairs: alpha hbar c [ (2/3)<1/D1> - (1/3)<1/D2> ]  (the diquark's
   inner pair cancels between proton and neutron). Here D1 = D2 = sqrt(d^2 + s^2/4).
Lead tested too: d = (quark loop radius) + (side of the Y), with no fitting.
"""
import math, numpy as np
hc = 0.1973; sig = 0.18/hc; ahc = 1.43996e-3
R_Y = math.sqrt(2*hc/(3*math.pi*sig)); M_Y = 1.5*math.pi*sig*R_Y; Rq = hc/(M_Y/3); side = math.sqrt(3)*R_Y
rng = np.random.default_rng(1)
def shell(n): v = rng.normal(size=(n, 3)); return Rq*v/np.linalg.norm(v, axis=1)[:, None]
def em(d, s):
    D = math.sqrt(d*d + s*s/4)
    inv = np.mean(1/np.linalg.norm(shell(2_000_000) - (shell(2_000_000) + np.array([D, 0, 0])), axis=1))
    return 1000*((1/3)*ahc/(2*Rq) + (1/3)*ahc*inv)
d_fit = math.sqrt(9*0.1161); d_lead = Rq + side
print(f"quark loop {Rq:.3f} fm, Y side {side:.3f} fm")
for name, d in (("d from the neutron", d_fit), ("d = loop + Y side (no fit)", d_lead)):
    rp = math.sqrt(d*d/3 + Rq*Rq); rn2 = -d*d/9
    print(f"{name}: d = {d:.3f} fm -> proton {rp:.3f} fm (0.8409), neutron r^2 {rn2:+.4f} fm^2 (-0.1161)")
    for s in (0.0, side):
        e = em(d, s)
        print(f"    diquark spread s = {s:.3f} fm: electricity {e:.2f} MeV toward the proton (lattice 0.58 +- 0.16);"
              f" m_n - m_p = {2.54 - e:.2f} MeV with d - u = 2.54 (1.293)")
