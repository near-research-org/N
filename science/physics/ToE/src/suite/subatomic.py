"""From quarks up: what the theory says now (the lock, the constant holding pull, the spin rule).

Ingredients used: particles at c held by a pull that does not fall with distance (g = 2, spin 1/2),
the lock's internal clock and its whole-turns condition, moving clocks (gamma), the 1/r^2 pull.
"""
import math
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
GeV_fm = 0.1973                                     # hbar c
sigma = 0.18                                        # GeV^2, the pull between quarks (lattice / charmonium)

def slope(pts):
    xs = [m*m for m, _ in pts]; ys = [j for _, j in pts]; mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
    b = sum((x-mx)*(y-my) for x, y in zip(xs, ys))/sum((x-mx)**2 for x in xs); return b, my - b*mx
N = [(0.938, 0.5), (1.680, 2.5), (2.220, 4.5)]; D = [(1.232, 1.5), (1.950, 3.5), (2.420, 5.5)]
bN, aN = slope(N); bD, aD = slope(D); string = 1/(2*math.pi*sigma)
print(f"(1) baryon Regge lines (spin vs mass^2): nucleon slope {bN:.2f}, Delta slope {bD:.2f}; quark-diquark string 1/(2 pi sigma) = {string:.2f}")
mp_class = math.sqrt(0.5/string)
print(f"(2) proton from the string at spin 1/2 with no offset: {mp_class:.3f} GeV (measured 0.938; the measured line's offset is {aN:+.2f})")
R = 0.938/(math.pi*sigma)*GeV_fm                     # string half-length for a rotating string of energy E: E = pi sigma R
print(f"(3) proton size: quarks at the string ends sit {R:.2f} fm out (measured charge radius 0.841 fm)")
# (4) magnetic moments: quarks are lock loops with g = 2 (spin 1/2), moment e_q hbar/(2 m_q); three quarks, m_q = m_p/3,
#     spin-flavour counting (2 like quarks pair their spins): mu_p = (4 mu_u - mu_d)/3, mu_n = (4 mu_d - mu_u)/3
mq = 0.938/3; mu_u = (2/3)*(0.938/mq); mu_d = (-1/3)*(0.938/mq)
mup, mun = (4*mu_u - mu_d)/3, (4*mu_d - mu_u)/3
print(f"(4) magnetic moments (nuclear magnetons): proton {mup:.3f} (2.793), neutron {mun:.3f} (-1.913), ratio {mun/mup:.3f} (-0.685)")
# (5) charmonium from the pull's two pieces: 1/r (from the 1/r^2 pull, strength 4/3 alpha_s) + sigma r,
#     with the lock's whole-turns condition (Bohr-Sommerfeld): integral of p dr = pi (n - 1/4), s-states
mc, a_s = 1.84, 0.39                                 # Cornell (Eichten et al. 1978) values
V = lambda r: -4/3*a_s/r + sigma*r                   # r in GeV^-1
def level(n):
    def phase(E):
        rt = brentq(lambda r: E - V(r), 1e-6, 100); rmin = 1e-9
        return quad(lambda r: math.sqrt(max(0.0, mc*(E - V(r)))), rmin, rt, limit=200)[0] - math.pi*(n - 0.25)
    return brentq(phase, -1.0, 3.0)
E1, E2 = level(1), level(2)
print(f"(5) charmonium (c quark pair, Cornell pull + whole-turns): 2S - 1S = {1000*(E2 - E1):.0f} MeV (psi(2S) - J/psi = 589 MeV)")
# (6) weak decays: a short-range interaction of one strength for every lepton gives lifetimes ~ 1/m^5
mmu, mtau, tmu = 105.658, 1776.93, 2.1970e-6
pred = tmu*(mmu/mtau)**5
print(f"(6) tau -> e nu nu from the muon by 1/m^5: {pred*1e15:.0f} fs (measured: 290.3 fs / 0.1782 = {290.3/0.1782:.0f} fs)")
# (7) hydrogen: whole turns per orbit (lock) -> Bohr levels; moving clocks (gamma) -> Sommerfeld's formula
alpha = 1/137.035999; me = 510998.95
E = lambda nr, k: me*(1/math.sqrt(1 + (alpha/(nr + math.sqrt(k*k - alpha*alpha)))**2) - 1)
fs = (E(0, 2) - E(1, 1))/4.135667696e-15/1e9       # n = 2: k = 2 (2P3/2) vs k = 1 (2P1/2 / 2S1/2)
print(f"(7) hydrogen: Bohr ground level {E(0, 1):.4f} eV (-13.6); n = 2 fine structure from moving clocks {fs:.3f} GHz (10.969 measured; Dirac 10.950)")
print("    Lamb shift (2S1/2 above 2P1/2 by 1.058 GHz): not produced")
