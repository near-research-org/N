"""Hadron spin splittings and baryon masses from lock-loop quarks and the magnet rule.

Quark masses inside hadrons from quarks.py (fit to 26 mesons): n (u,d) 0.277, s 0.395, c 1.519, b 4.754 GeV.
Magnet rule between two quark loops: energy kappa (s_i . s_j)/(m_i m_j) (spin-spin, the arrow rule).
  mesons: s1.s2 = +1/4 (spins aligned, vector), -3/4 (opposite, pseudoscalar)  ->  V - P = kappa/(m1 m2)
  baryons: M = M0 + sum m_i + kappa_B sum_{i<j} s_i.s_j/(m_i m_j)
One strength for mesons (fit to K* - K), one for baryons (fit to Delta - N); everything else predicted.
"""
import math
m = {"n": 0.277, "s": 0.395, "c": 1.519, "b": 4.754}
pairs = [("n", "n", 0.7753, 0.1380, "rho - pi"), ("n", "s", 0.8917, 0.4956, "K* - K"),
         ("n", "c", 2.0086, 1.8672, "D* - D"), ("s", "c", 2.1122, 1.9683, "Ds* - Ds"),
         ("n", "b", 5.3247, 5.2794, "B* - B"), ("s", "b", 5.4154, 5.3669, "Bs* - Bs"),
         ("c", "c", 3.0969, 2.9839, "J/psi - eta_c"), ("b", "b", 9.4603, 9.3987, "Upsilon - eta_b")]
kappa = (0.8917 - 0.4956)*m["n"]*m["s"]
print(f"mesons: kappa = {kappa*1000:.1f} MeV GeV^2 (fit to K* - K); vector - pseudoscalar splittings, MeV:")
for a, b, V, P, nm in pairs:
    pred = kappa/(m[a]*m[b])*1000; meas = (V - P)*1000
    print(f"  {nm:16s} predicted {pred:7.1f}   measured {meas:6.1f}   ratio {pred/meas:5.2f}")

# baryons: equal-mass helper for pair sums. spin sums: for S = 3/2 every pair +1/4; for the octet use known pair structure
def bary(q, spins_pairs):            # spins_pairs: list of (i, j, s_i.s_j)
    return sum(m[x] for x in q), sum(sij/(m[q[i]]*m[q[j]]) for i, j, sij in spins_pairs)
dec = [(0, 1, .25), (0, 2, .25), (1, 2, .25)]
# octet with the two like quarks in spin 1 (s.s = +1/4), the odd one antialigned to total 1/2: pairs (like,odd) = -1/2 each
octet_like = [(0, 1, .25), (0, 2, -.5), (1, 2, -.5)]
# Lambda: u,d in spin 0 (s.s = -3/4), s with them: 0
lam = [(0, 1, -.75), (0, 2, 0.0), (1, 2, 0.0)]
B = {"N": ("nnn", [(0, 1, -.75), (0, 2, 0.0), (1, 2, 0.0)], 0.9389), "Delta": ("nnn", dec, 1.2320),
     "Lambda": ("nns", lam, 1.1157), "Sigma": ("nns", octet_like, 1.1932), "Sigma*": ("nns", dec, 1.3846),
     "Xi": ("ssn", octet_like, 1.3183), "Xi*": ("ssn", dec, 1.5334), "Omega": ("sss", dec, 1.6725)}
# N: for three equal masses the total sum of s.s over pairs is -3/4 for S = 1/2 (any split); use (-3/4, 0, 0)
sN, hN = bary(B["N"][0], B["N"][1]); sD, hD = bary(B["Delta"][0], B["Delta"][1])
kB = (1.2320 - 0.9389)/(hD - hN); M0 = 0.9389 - sN - kB*hN
print(f"\nbaryons: kappa_B = {kB*1000:.1f} MeV GeV^2 (fit to Delta - N; kappa_B/kappa = {kB/kappa:.2f}), constant {M0*1000:+.0f} MeV; masses, MeV:")
for nm, (q, sp, meas) in B.items():
    s, h = bary(q, sp); pred = M0 + s + kB*h
    print(f"  {nm:7s} predicted {pred*1000:6.0f}   measured {meas*1000:6.0f}   diff {1000*(pred - meas):+5.0f}")

# Hunch: the magnet rule falls as 1/r^3, so the splitting goes as kappa' (s1.s2)/(m1 m2 R^3) with R the pair's size.
# Size from the same pull (Cornell: -4/3 a_s/r + sigma r, a_s = 0.39, sigma = 0.18) and the lock's
# whole-turn condition for the ground state, here as the minimum of hbar^2/(2 mu R^2) + V(R) (hbar c = 0.1973).
from scipy.optimize import minimize_scalar
hc = 0.1973
def size(m1, m2, a_s=0.39, sig=0.18):
    mu = m1*m2/(m1 + m2)
    E = lambda R: 1/(2*mu*R*R) - 4/3*a_s/R + sig*R            # R in GeV^-1
    R = minimize_scalar(E, bounds=(0.05, 20), method="bounded").x
    return R*hc                                                # fm
R = {nm: size(m[a], m[b]) for a, b, V, P, nm in pairs}
k2 = (0.8917 - 0.4956)*m["n"]*m["s"]*R["K* - K"]**3
print(f"\nwith each pair's size (magnet rule ~ 1/R^3; kappa' fit to K* - K): splittings, MeV")
for a, b, V, P, nm in pairs:
    pred = k2/(m[a]*m[b]*R[nm]**3)*1000; meas = (V - P)*1000
    print(f"  {nm:16s} size {R[nm]:.3f} fm   predicted {pred:7.1f}   measured {meas:6.1f}   ratio {pred/meas:5.2f}")

# FIT, labelled: which power of the size do the eight splittings want?
import numpy as np
X = [(m[a]*m[b], R[nm], (V - P)) for a, b, V, P, nm in pairs]
best = None
for p in np.linspace(0, 3, 61):
    pred = np.array([1/(mm*r**p) for mm, r, _ in X]); meas = np.array([d for *_, d in X])
    k = np.exp(np.mean(np.log(meas/pred))); err = np.sqrt(np.mean(np.log(k*pred/meas)**2))
    if best is None or err < best[1]: best = (p, err, k)
print(f"FIT: splitting ~ 1/(m1 m2 R^p): best p = {best[0]:.2f}, typical error {100*(math.exp(best[1]) - 1):.0f}% (p = 3 is the magnet rule's own 1/r^3)")
