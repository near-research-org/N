"""How much a shaken charge or an orbiting pair radiates, from what is locked.

Charges: the arrows' push falls as 1/r^2 (the hedgehog), and a change is carried at c (time bounds the reach).
Shake a charge: the arrows outside c t still point to where it was, inside to where it is; the kink between
carries a sideways field E_side = E_radial x (a t sin(theta)/c) at radius c t (J. J. Thomson 1907). Its energy
flow gives Larmor's power. Gravity: the same kink argument for masses gives, for a pair, no dipole (the
centre of mass does not shake) and a quadrupole with the electric strength 1/(180 c^5) (Landau-Lifshitz
71). What carries the gravitational change is locked spins, and a locked spin pulls 2x its energy
(light bending; radiation pulls 2x in the expansion), so by reciprocity the source couples 2x in amplitude:
4x in power. That is exactly Einstein's G/(45 c^5) (Landau-Lifshitz 110). Energy leaves the pair into the
field's many modes (second law), so orbits tighten.
"""
import math
import numpy as np
# 1. Larmor from the kink: integrate the sideways field's energy flow over the sphere
q, a, c = 1.0, 1.0, 1.0
th = np.linspace(0, math.pi, 20001)
E_side = q*a*np.sin(th)/(c**2)          # times 1/R
P = c/(4*math.pi)*np.trapezoid(E_side**2*2*math.pi*np.sin(th), th)
print(f"1. Larmor from the kink: P = {P:.6f} q^2 a^2/c^3 (Larmor: 2/3 = {2/3:.6f})")
# 2. quadrupole: electric-type 1/180, times 2^2 -> 1/45 = Einstein's
print(f"2. quadrupole strength: electric 1/180; carried by locked spins (2x pull -> 4x power): 4/180 = 1/{180/4:.0f}; Einstein 1/45")
# 3. Hulse-Taylor and the Double Pulsar
G, Msun, c_ = 6.6743e-11, 1.98847e30, 299792458.0
def Pdot(Pb_days, e, mp, mc):
    Pb = Pb_days*86400; T = G*Msun/c_**3
    f = (1 + 73/24*e**2 + 37/96*e**4)/(1 - e*e)**3.5
    return -192*math.pi/5*(2*math.pi*T/Pb)**(5/3)*f*mp*mc/(mp + mc)**(1/3)
for nm, args, meas, err in (("Hulse-Taylor", (0.322997448918, 0.6171340, 1.4398, 1.3886), -2.398e-12, 0.004e-12),
                            ("Double Pulsar", (0.10225156248, 0.0877775, 1.338185, 1.248868), -1.247920e-12, 0.000078e-12)):
    p = Pdot(*args)
    print(f"3. {nm}: orbit period shrinks by {p:.4e} s/s; measured (intrinsic) {meas:.4e} +- {err:.0e}: ratio {meas/p:.5f}")
