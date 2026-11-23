"""Quark masses from mesons: a quark and an antiquark at the two ends of the rotating constant pull.

Each end has a mass m and moves at v < c on its circle; the pull (tension sigma) rotates with them.
  end balance:  m gamma v omega = sigma
  E = sum [ m gamma + (sigma/omega) arcsin v ]
  J = sum [ m gamma v^2/omega + (sigma/(2 omega^2)) (arcsin v - v sqrt(1 - v^2)) ]
Spin of the meson: J_classical = J - a (one universal offset a). Fit sigma, a and the quark masses to the
leading line of every flavour at once; compare the masses with the Standard Model's.
"""
import math, numpy as np
from scipy.optimize import brentq, least_squares
data = {  # (quark, antiquark): [(J, mass GeV)]  leading spin-vs-mass lines, PDG
    ("n", "n"): [(1, 0.775), (2, 1.318), (3, 1.689), (4, 1.967), (5, 2.330), (6, 2.450)],
    ("n", "s"): [(1, 0.892), (2, 1.427), (3, 1.776), (4, 2.045)],
    ("s", "s"): [(1, 1.019), (2, 1.525), (3, 1.854)],
    ("c", "n"): [(1, 2.010), (2, 2.461), (3, 2.763)],
    ("c", "s"): [(1, 2.112), (2, 2.569), (3, 2.860)],
    ("c", "c"): [(1, 3.097), (2, 3.556), (3, 3.842)],
    ("b", "n"): [(1, 5.325), (2, 5.737)],
    ("b", "b"): [(1, 9.460), (2, 9.912)],
}
def EJ(om, m1, m2, sig):
    E = J = 0.0
    for m in (m1, m2):
        x = sig/(max(m, 1e-9)*om); v = x/math.sqrt(1 + x*x); g = math.sqrt(1 + x*x)
        E += m*g + sig/om*math.asin(v)
        J += m*g*v*v/om + sig/(2*om*om)*(math.asin(v) - v*math.sqrt(1 - v*v))
    return E, J
def mass(Jc, m1, m2, sig):
    if Jc <= 0: return m1 + m2
    om = brentq(lambda o: EJ(o, m1, m2, sig)[1] - Jc, 1e-4, 1e4)
    return EJ(om, m1, m2, sig)[0]
names = ["n", "s", "c", "b"]
def resid(p):
    sig, a = p[0], p[1]; ms = dict(zip(names, p[2:]))
    return [mass(J - a, ms[q1], ms[q2], sig) - M for (q1, q2), pts in data.items() for J, M in pts]
fit = least_squares(resid, [0.18, 0.5, 0.06, 0.4, 1.5, 4.7], bounds=([0.05, -2, 0, 0, 0.5, 3], [0.5, 2, 1, 1.5, 3, 7]))
sig, a = fit.x[0], fit.x[1]; ms = dict(zip(names, fit.x[2:]))
r = np.array(resid(fit.x))
print(f"fit: sigma = {sig:.3f} GeV^2 (slope 1/(2 pi sigma) = {1/(2*math.pi*sig):.2f}), offset a = {a:.2f}; rms mass error {1000*np.sqrt(np.mean(r**2)):.0f} MeV over {len(r)} mesons")
pdg = {"n": ("u, d", 0.0022, 0.0047, "~0.31-0.34"), "s": ("s", 0.0935, None, "~0.48-0.50"),
       "c": ("c", 1.273, 1.67, ""), "b": ("b", 4.183, 4.78, "")}
print("quark   from mesons (GeV)   Standard Model: running mass   pole / constituent")
for q in names:
    nm, run_, pole, cons = pdg[q]
    run_s = f"{run_:.4f}" if run_ < 0.01 else f"{run_:.3f}"
    print(f"  {nm:5s}   {ms[q]:.3f}               {run_s:>8}" + (f" / {pdg[q][2]:.4f}" if q == 'n' else "") +
          f"          {pole if pole and q != 'n' else cons}")
print("worst mesons:")
lab = [(f"{q1}{q2}-bar J={J}", M) for (q1, q2), pts in data.items() for J, M in pts]
for i in np.argsort(-np.abs(r))[:4]: print(f"  {lab[i][0]:14s} measured {lab[i][1]:.3f}  model {lab[i][1] + r[i]:.3f}")

# Pattern: inside mass minus Standard Model running mass is about the same for every flavour.
run_m = {"n": 0.0035, "s": 0.0935, "c": 1.273, "b": 4.183}
print("\ninside mass minus running mass: " + ", ".join(f"{q}: {ms[q] - run_m[q]:+.3f}" for q in names) + " GeV")
# Test: every quark = its running mass + one shared amount delta (from the pull). Fit sigma, a, delta only.
def resid2(p, fix_delta=None):
    sig, a = p[0], p[1]; dl = p[2] if fix_delta is None else fix_delta(sig)
    mm = {q: run_m[q] + dl for q in names}
    return [mass(J - a, mm[q1], mm[q2], sig) - M for (q1, q2), pts in data.items() for J, M in pts]
f2 = least_squares(resid2, [0.18, 0.5, 0.3], bounds=([0.05, -2, 0], [0.5, 2, 1]))
r2 = np.array(resid2(f2.x))
print(f"one shared amount: sigma = {f2.x[0]:.3f}, a = {f2.x[1]:.2f}, delta = {f2.x[2]:.3f} GeV; rms {1000*np.sqrt(np.mean(r2**2)):.0f} MeV (3 numbers instead of 6)")
f3 = least_squares(lambda p: resid2(p, lambda s: math.sqrt(s/2)), [0.18, 0.5], bounds=([0.05, -2], [0.5, 2]))
r3 = np.array(resid2(f3.x, lambda s: math.sqrt(s/2)))
print(f"shared amount tied to the pull, delta = sqrt(sigma/2): sigma = {f3.x[0]:.3f}, a = {f3.x[1]:.2f}, delta = {math.sqrt(f3.x[0]/2):.3f}; rms {1000*np.sqrt(np.mean(r3**2)):.0f} MeV (2 numbers)")
