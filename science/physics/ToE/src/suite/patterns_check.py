"""Are the running patterns real? Precision, bookkeeping, and how often simple numbers land by chance.

1. 137 at Q* = 1.43 m_e: how far could the next order (two loops, size ~ alpha/pi x a few of the
   first) move Q*? Then count simple numbers that land inside that band.
2. 127 near 178 GeV: the high-energy strength depends on bookkeeping. PDG gives 1/alpha(m_Z) = 127.951
   (MSbar convention) and 128.952 (on-shell convention), both correct. Where is 127 in each?
3. The hierarchy as an exact law: alpha and G against their precision, and the two corrections needed.
"""
import math, itertools
from scipy.integrate import quad
from scipy.optimize import brentq
me = 0.51099895e-3
def dinv(Q): return (2/math.pi)*quad(lambda x: x*(1 - x)*math.log(1 + (Q/me)**2*x*(1 - x)), 0, 1)[0]
shift = 137.035999166 - 137
Qs = brentq(lambda Q: dinv(Q) - shift, 1e-5, 1)/me
slope = (dinv(Qs*me*1.001) - dinv(Qs*me))/math.log(1.001)
print(f"1. Q* = {Qs:.4f} m_e at one loop; d(shift)/d ln Q = {slope:.4f}")
for frac in (0.002, 0.005, 0.01):
    print(f"   if two loops change the shift by {frac:.1%}: Q* moves by {100*frac*shift/slope/1:.2f}%")
band = 0.01*shift/slope  # generous: 1% of the shift
lo, hi = Qs*(1 - band), Qs*(1 + band)
cands = {"√2": math.sqrt(2), "10/7": 10/7, "π/2": math.pi/2, "e/2": math.e/2, "√(2)·(1+α)": math.sqrt(2)*(1 + 1/137), "4/3": 4/3, "3/2": 1.5,
         "√3·(5/6)": math.sqrt(3)*5/6, "ln 4": math.log(4), "1+1/√5": 1 + 1/math.sqrt(5), "φ-1/φ²": 1.618034 - 0.381966, "2^(1/2)": 2**0.5}
simple = []
for a, b in itertools.product(range(1, 30), range(1, 30)):
    if math.gcd(a, b) == 1 and lo <= a/b <= hi: simple.append(f"{a}/{b}")
print(f"   band [{lo:.3f}, {hi:.3f}] m_e. Named numbers inside: {[k for k, v in cands.items() if lo <= v <= hi]}; fractions a/b (a, b < 30) inside: {simple}")

# ---- 2 ----
fer = [(me, 1), (0.10566, 1), (1.77693, 1), (0.3, 4/3), (0.3, 1/3), (0.5, 1/3), (1.27, 4/3), (4.18, 1/3), (172.6, 4/3)]
def inv_alpha(Q, a0):
    Q0, val = 91.1876, a0; grid = [Q0] + sorted(m for m, _ in fer if Q0 < m < Q) + [Q]
    for a, b in zip(grid, grid[1:]):
        val -= sum(w for m, w in fer if m <= a)*2/(3*math.pi)*math.log(b/a)
    return val
for name, a0 in (("MSbar 127.951", 127.951), ("on-shell 128.952", 128.952)):
    print(f"2. starting from {name} at m_Z: 1/alpha = 127 at {brentq(lambda Q: inv_alpha(Q, a0) - 127, 91.2, 1e8):.0f} GeV")
print("   two correct conventions put the 127 at different energies: the pattern is bookkeeping, not physics")

# ---- 3 ----
hc, G, mp = 1.054571817e-34*299792458, 6.6743e-11, 1.67262192369e-27
H = 2**127 + 136
Gp = hc/(mp*mp*H)
print(f"\n3. exact-law test: G from the hierarchy = {Gp:.4e} vs {G:.4e} +- 1.5e-15: off {100*(Gp/G - 1):+.2f}% = {(Gp - G)/1.5e-15:+.0f} sigma")
print(f"   1/alpha 137 vs 137.035999166 +- 2.1e-8: off {(137 - 137.035999166)/2.1e-8:+.0f} sigma")
print(f"   so both counts are bare numbers that need a correction: electricity +{100*shift/137:.3f}% (1/alpha up), gravity {100*(hc/(G*mp*mp)/H - 1):+.2f}% (opposite sign, 18x larger)")
print(f"   the hierarchy's nucleon: m_P/sqrt(H) = {math.sqrt(hc/G/H)*299792458**2/1.602176634e-13:.2f} MeV; the proton is {938.27208943 - math.sqrt(hc/G/H)*299792458**2/1.602176634e-13:.2f} MeV heavier")
