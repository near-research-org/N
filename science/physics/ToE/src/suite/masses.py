"""Mass is spin (Pedro, 2026-11-05): every particle is the same point; what is called mass is its spin energy.

Energy goes as the square of the spin's amplitude, so the amplitude goes as sqrt(m). Hunch: the three
generations are one spin seen along the frame's three axes, 120 degrees apart:
    sqrt(m_k) = A (1 + r cos(delta + 2 pi k / 3)),  k = 0, 1, 2.
Averaged over the turn, the rotating part carries r^2/2 of the energy against 1 for the steady part.
The lock's equal split (half the energy circulates: spin 1/2, g = 2) means r^2/2 = 1, r = sqrt(2), and then
    (m1 + m2 + m3) / (sqrt m1 + sqrt m2 + sqrt m3)^2 = (1 + r^2/2)/3 = 2/3   (Koide's relation).
"""
import math, numpy as np
from scipy.optimize import brentq
me, mmu, mtau = 0.51099895, 105.6583755, 1776.93
Q = lambda a, b, c: (a + b + c)/(math.sqrt(a) + math.sqrt(b) + math.sqrt(c))**2
print(f"(1) leptons: (m_e + m_mu + m_tau)/(sum of roots)^2 = {Q(me, mmu, mtau):.6f}; equal split predicts 2/3 = {2/3:.6f}")
mt_pred = brentq(lambda x: Q(me, mmu, x) - 2/3, 1000, 3000)
print(f"    tau mass from the electron and muon with the equal split: {mt_pred:.2f} MeV (measured 1776.93 +- 0.09)")
s = np.sqrt([me, mmu, mtau]); A = s.sum()/3
delta = math.atan2(-(s[1] - s[2])*math.sqrt(3)/2, s[0] - (s[1] + s[2])/2)       # phase of the k=0 axis
r = np.sqrt(2*((s/A - 1)**2).mean())
print(f"    fitted: A^2 = {A*A:.2f} MeV, rotating share r = {r:.5f} (sqrt 2 = {math.sqrt(2):.5f}), phase delta = {delta:.5f} rad (2/9 = {2/9:.5f})")
print("(2) quark triplets (running masses), same quantity (2/3 if they shared one spin):")
qm = {"u": 0.00216, "d": 0.00470, "s": 0.0935, "c": 1.273, "b": 4.183, "t": 172.57}
for tri in (("u", "d", "s"), ("c", "b", "t"), ("s", "c", "b"), ("u", "c", "t"), ("d", "s", "b")):
    print(f"    {'-'.join(tri):6s} {Q(*(qm[k] for k in tri)):.4f}")
print("(3) neutrinos (normal order, splittings 7.42e-5 and 2.51e-3 eV^2), lightest mass from the equal split:")
d21, d31 = 7.42e-5, 2.51e-3
def Qn(m1, sign):
    m = [m1, math.sqrt(m1*m1 + d21), math.sqrt(m1*m1 + d31)]
    r_ = [sign*math.sqrt(m[0]), math.sqrt(m[1]), math.sqrt(m[2])]
    return sum(m)/sum(r_)**2 - 2/3
for sign, nm in ((+1, "all roots positive"), (-1, "lightest root negative")):
    xs = np.geomspace(1e-7, 0.5, 4000); v = [Qn(x, sign) for x in xs]
    roots = [brentq(lambda x: Qn(x, sign), xs[i], xs[i+1]) for i in range(len(xs) - 1) if v[i]*v[i+1] < 0]
    for m1 in roots:
        ms = [m1, math.sqrt(m1*m1 + d21), math.sqrt(m1*m1 + d31)]
        print(f"    {nm}: m1 = {m1*1000:.3f} meV, sum = {sum(ms)*1000:.1f} meV (cosmology: < 120 meV)")
    if not roots: print(f"    {nm}: no solution")
