"""The proton from quarks as lock loops (particles at c held by a pull that does not fall with distance).

Pieces: the quark-quark pull sigma = 0.18 GeV^2 (0.912 GeV/fm; from the quark potential, put in);
each quark is a lock loop, radius hbar/(m c) (the n = 1 loop that gives g = 2, spin 1/2).
"""
import math
hc = 0.1973                                   # GeV fm
sig = 0.18/hc                                 # GeV/fm
mp, mn = 0.93827, 0.93957

# (1) mass: three quarks at c on a Y of pulls that rotate with them (relativistic string arms, one per quark)
#     each arm of length R: energy (pi/2) sigma R, spin (pi/4) sigma R^2 / c.  Total spin 1/2 (hbar):
R_Y = math.sqrt(2*hc/(3*math.pi*sig)); M_Y = 1.5*math.pi*sig*R_Y
print(f"(1) Y of three rotating pulls at spin 1/2: arms {R_Y:.3f} fm, mass {M_Y:.3f} GeV (proton 0.938)")
#     the same Y on a Regge line: J = M^2/(3 pi sigma) -> slope
print(f"    its Regge slope 1/(3 pi sigma) = {1/(3*math.pi*0.18):.2f} GeV^-2; quark + diquark string 1/(2 pi sigma) = {1/(2*math.pi*0.18):.2f}; measured nucleon line 0.99")

# (2) charge radius: quarks as loops of radius hbar/(m_q c), m_q = m_p/3, around their centres X
Rq = hc/(mp/3)
print(f"(2) a quark's own loop: radius {Rq:.3f} fm")
r_Y = math.sqrt(R_Y**2 + Rq**2)
print(f"    Y (quarks at the arm ends, symmetric): proton {r_Y:.3f} fm; neutron r^2 = 0 (measured 0.841 fm; -0.1161 fm^2)")
# quark + diquark, centres placed by mass (diquark twice as heavy): single quark at 2d/3, diquark at d/3 from the centre
#   proton  = u + [ud]:  r^2 = 2/3 (2d/3)^2 + 1/3 (d/3)^2 + Rq^2 = d^2/3 + Rq^2
#   neutron = d + [ud]:  r^2 = -1/3 (2d/3)^2 + 1/3 (d/3)^2       = -d^2/9   (loops cancel: charges add to 0)
rn2 = -0.1161
d = math.sqrt(-9*rn2)
rp = math.sqrt(d*d/3 + Rq*Rq)
print(f"    quark + diquark: the neutron's measured r^2 fixes the separation d = {d:.3f} fm;")
print(f"      then the proton's charge radius is {rp:.3f} fm (measured 0.8409 +- 0.0004)")
d_str = 2*mp/(math.pi*sig)
print(f"      (a rotating quark-diquark string of the proton's energy has length {d_str:.3f} fm)")
