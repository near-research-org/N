"""How the strengths change with energy (the far universe's jiggle screening a charge), three threads.

1. The 0.036: if the hierarchy's 137 is the bare count, at what energy does the electron's own jiggle
   (one-loop vacuum polarization, exact formula) account for 137.036 - 137?
2. Where is 1/alpha exactly 127 (the hierarchy's third level alone)? Leading-log running up from the
   measured 1/alpha(m_Z) = 127.951 with every charged particle switched on at its mass.
3. The 5-circle as SU(5): the three strengths' one-loop running (b = 41/10, -19/6, -7), where they
   come closest, and the proton lifetime that scale implies.
"""
import math
from scipy.integrate import quad
from scipy.optimize import brentq
me = 0.51099895e-3  # GeV
# ---- 1 ----
def dinv(Q, m=me):  # drop of 1/alpha from 0 to spacelike Q, exact one loop, one lepton of mass m
    return (2/math.pi)*quad(lambda x: x*(1 - x)*math.log(1 + (Q/m)**2*x*(1 - x)), 0, 1)[0]
Qs = brentq(lambda Q: dinv(Q) - 0.035999166, 1e-5, 1)
print(f"1. the electron's jiggle lowers 1/alpha by 0.036 at Q = {Qs*1e3:.4f} MeV = {Qs/me:.3f} m_e")
print(f"   compare: pair threshold 2 m_e = 1.022 MeV; m_e/alpha^(1/2) = {me/math.sqrt(1/137.036)*1e3:.2f} MeV; the electron's loop size hbar/(m_e c)")
print(f"   so 1/alpha = 137 exactly at {Qs/me:.3f} m_e (length {0.3861593/(Qs/me):.4f} pm vs the loop 0.3862 pm)")

# ---- 2 ----
fermions = [  # (name, mass GeV, Nc*Q^2)
    ("e", me, 1), ("mu", 0.10566, 1), ("tau", 1.77693, 1), ("u", 0.3, 4/3), ("d", 0.3, 1/3), ("s", 0.5, 1/3),
    ("c", 1.27, 4/3), ("b", 4.18, 1/3), ("t", 172.6, 4/3)]
def inv_alpha(Q, ref=(91.1876, 127.951)):
    Q0, a0 = ref; lo, hi = sorted([Q0, Q]); s = 1 if Q > Q0 else -1; val = a0; grid = [lo] + sorted(m for _, m, _ in fermions if lo < m < hi) + [hi]
    for a, b in zip(grid, grid[1:]):
        slope = sum(w for _, m, w in fermions if m <= a)*2/(3*math.pi)
        val -= s*slope*math.log(b/a)
    return val
Q127 = brentq(lambda Q: inv_alpha(Q) - 127, 91.2, 1e4)
print(f"\n2. 1/alpha = 127 at Q = {Q127:.0f} GeV (leading log from 127.951 at m_Z; the W loop ignored)")
print(f"   compare: top 172.6, v/sqrt2 = {246.22/math.sqrt(2):.1f}, v = 246.2 GeV")

# ---- 3 ----
aZ = 1/127.951; s2 = 0.23122; a3 = 0.1180
inv = [3/5*(1 - s2)/aZ, s2/aZ, 1/a3]  # 1/alpha_1 (GUT normalized), 1/alpha_2, 1/alpha_3 at m_Z
b = [41/10, -19/6, -7]
def at(i, Q): return inv[i] - b[i]/(2*math.pi)*math.log(Q/91.1876)
for i, j in ((0, 1), (1, 2), (0, 2)):
    t = (inv[i] - inv[j])*2*math.pi/(b[i] - b[j]); Q = 91.1876*math.exp(t)
    print(f"{'' if i or j-1 else chr(10)}3. alpha_{i+1} meets alpha_{j+1} at {Q:.2e} GeV (1/alpha = {at(i, Q):.1f})")
# closest approach: minimize spread
best = min((max(at(k, 10**e) for k in range(3)) - min(at(k, 10**e) for k in range(3)), e) for e in [x/100 for x in range(1300, 1800)])
MX = 10**best[1]; aU = 1/(sum(at(k, MX) for k in range(3))/3)
mp = 0.93827; tau = MX**4/(aU**2*mp**5)*6.582e-25/3.156e7
print(f"   closest: spread {best[0]:.2f} in 1/alpha at {MX:.1e} GeV, 1/alpha_U = {1/aU:.1f}")
print(f"   proton lifetime if the 5-circle closes there: ~{tau:.0e} years (Super-K bound 2.4e34; Hyper-K reach ~1e35)")
for MXt in (1e15, 3e15, 1e16):
    print(f"     closing at {MXt:.0e} GeV: ~{MXt**4/(aU**2*mp**5)*6.582e-25/3.156e7:.0e} years")
