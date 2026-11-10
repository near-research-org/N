"""The proton, closing the loop: each quark's mass is its share of the Y, and n - p from loop-shaped charges.

(1) m_q = M_Y/3 from the Y of rotating pulls (spin 1/2, sigma only), loop radius hbar/(m_q c).
(2) A quark's charge goes round its loop; a loop pointing every way averages to a shell of that radius.
    Electric energy = each shell's own energy (alpha hbar c q^2 / (2R)) + every pair (alpha hbar c q_i q_j <1/r_ij>).
    proton uud: sum q^2 = 1, sum of pairs = 0;  neutron udd: sum q^2 = 2/3, sum of pairs = -1/3.
    So electricity makes the proton heavier; m_n - m_p = (m_d - m_u)_eff - (electric part).
"""
import math, numpy as np
hc = 0.1973; sig = 0.18/hc; ahc = 1.43996e-3       # alpha hbar c in GeV fm
R_Y = math.sqrt(2*hc/(3*math.pi*sig)); M_Y = 1.5*math.pi*sig*R_Y
mq = M_Y/3; Rq = hc/mq
print(f"(1) quark mass = its share of the Y: {mq*1000:.0f} MeV (put in before: {938.27/3:.0f}); loop radius {Rq:.3f} fm")
d = math.sqrt(9*0.1161)
print(f"    proton radius, quark + diquark with the neutron's d = {d:.3f} fm: {math.sqrt(d*d/3 + Rq*Rq):.3f} fm (0.8409)")
print(f"    with nothing fitted: Y positions {math.sqrt(R_Y**2 + Rq**2):.3f} fm; quark + diquark at the string's own length 0.655 fm: "
      f"{math.sqrt(0.655**2/3 + Rq**2):.3f} fm, neutron r^2 {-0.655**2/9:+.3f} fm^2 (-0.116)")

rng = np.random.default_rng(0)
def shell(n, R):
    v = rng.normal(size=(n, 3)); return R*v/np.linalg.norm(v, axis=1)[:, None]
side = math.sqrt(3)*R_Y                              # the three quarks at the Y's arm ends
A, B = shell(2_000_000, Rq), shell(2_000_000, Rq) + np.array([side, 0, 0])
inv = np.mean(1/np.linalg.norm(A - B, axis=1))
self_e = ahc/(2*Rq)
E_p = 1*self_e + 0*ahc*inv
E_n = (2/3)*self_e + (-1/3)*ahc*inv
em = (E_p - E_n)*1000
print(f"(2) electric energy, proton minus neutron: {em:.2f} MeV  (own shells {(1/3)*self_e*1000:.2f}, pairs {(1/3)*ahc*inv*1000:.2f}; <1/r> = {inv:.3f}/fm)")
print(f"    (lattice QCD + QED: electricity makes the proton heavier by 0.58 +- 0.16 MeV)")
dmq = 4.70 - 2.16
print(f"    with the measured quark masses (d - u = {dmq:.2f} MeV, taken one-for-one): m_n - m_p = {dmq - em:.2f} MeV (measured 1.293)")
print(f"    d - u needed for 1.293 MeV: {1.293 + em:.2f} MeV")
