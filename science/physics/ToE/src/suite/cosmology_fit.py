"""FIT (not a prediction): which stretching history do the data want? (Pedro, 2026-11-04: fit first
to see the direction, then look for the rule.)

Piecewise stretching a ~ t^p:  early p = 1/2 (the sieve's reach, kept fixed);  middle p = p_mid from
redshift z1 down to z2;  late p = q after z2.  Fitted to: Pantheon+ supernovae (diagonal errors), the
light elements' timing (T = 0.08 MeV at 180 +- 20 s), the CMB release time (380 +- 20 kyr at z = 1090)
and the CMB acoustic scale (l_A = 301.5 +- 3).
"""
import numpy as np, math
from scipy.optimize import minimize
from scipy.integrate import quad
d = np.genfromtxt("data/pantheon_plus.dat", names=True, dtype=None, encoding=None)
k = (d["zHD"] > 0.01) & (d["IS_CALIBRATOR"] == 0)
zsn, musn, esn = d["zHD"][k], d["MU_SH0ES"][k], d["MU_SH0ES_ERR_DIAG"][k]
T0 = 2.348e-4; zs = 1090.0; Obh2 = 0.0224; yr = 3.156e7; Mpc = 3.0857e19; ckm = 299792.458

def history(z1, pm, z2, q):
    a1, a2 = 1/(1+z1), 1/(1+z2)
    # times in units of t0 (age today); late: t = t0 * (stuff) with a = (t/t0)^q  ->  t = a^(1/q)
    t2 = a2**(1/q); t1 = t2*(a1/a2)**(1/pm)
    def t(a):
        if a >= a2: return a**(1/q)
        if a >= a1: return t2*(a/a2)**(1/pm)
        return t1*(a/a1)**2
    def dtda(a):
        if a >= a2: return a**(1/q - 1)/q
        if a >= a1: return t2/(pm*a2)*(a/a2)**(1/pm - 1)
        return 2*t1*a/a1**2
    return t, dtda, q    # H0 * t0 = q (late power law)

def predictions(z1, pm, z2, q, H0):
    t, dtda, H0t0 = history(z1, pm, z2, q)
    t0 = H0t0/(H0/Mpc)                           # seconds (Mpc in km)
    tb = t(T0/0.08e6)*t0
    ast = 1/(1+zs); ts = t(ast)*t0
    pts = sorted(p for p in (1/(1+z1), 1/(1+z2)) if ast < p < 1)
    DM = quad(lambda a: dtda(a)/a, ast, 1, points=pts or None, limit=400)[0]
    R = lambda a: Obh2*31500*(2.7255/2.7)**-4*a
    rs = quad(lambda a: dtda(a)/a/math.sqrt(3*(1 + R(a))), 1e-12, ast, limit=400,
              points=[p for p in (1/(1+z1),) if p < ast] or None)[0]
    lA = math.pi*DM/rs
    return tb, ts, lA, t0

def sn_chi2(z1, pm, z2, q):
    t, dtda, H0t0 = history(z1, pm, z2, q)
    zz = np.sort(np.unique(np.round(zsn, 4)))
    D = np.array([quad(lambda a: dtda(a)/a, 1/(1+x), 1, limit=200, points=[p for p in (1/(1+z2),) if 1/(1+x) < p < 1] or None)[0] for x in zz])
    Dm = np.interp(zsn, zz, D)*(1+zsn)            # d_L in units of c t0
    off = musn - (5*np.log10(Dm) + 25); w = 1/esn**2; s = np.sum(w*off)/np.sum(w)
    c_t0 = 10**(s/5)                              # Mpc  (c t0 = c H0t0 / H0)
    H0 = ckm*H0t0/c_t0
    return np.sum(w*(off - s)**2), H0

import sys
MODE = sys.argv[1] if len(sys.argv) > 1 else "free"
FIX = {"golomb": 0.6243, "two-thirds": 2/3, "birth": 0.6243}.get(MODE)
def unpack(x):
    if FIX is None: return math.exp(x[0]), x[1], math.exp(x[2]), x[3]
    if MODE == "birth": return math.exp(x[0]), FIX, math.exp(x[1]), 1.0
    return math.exp(x[0]), FIX, math.exp(x[1]), x[2]
def total(x):
    z1, pm, z2, q = unpack(x)
    if not (z1 > z2 > 0.01 and 0.3 < pm < 1.5 and 0.3 < q < 3): return 1e9
    chi, H0 = sn_chi2(z1, pm, z2, q)
    tb, ts, lA, _ = predictions(z1, pm, z2, q, H0)
    age = t0_of(q, H0)/yr/1e9
    return chi + ((tb - 180)/20)**2 + ((ts/yr/1e3 - 380)/20)**2 + ((lA - 301.5)/3)**2 + (min(0, age - 13.5)/0.5)**2
def t0_of(q, H0): return q/(H0/Mpc)

best = None
for z1 in (300, 3000):
    for z2 in (0.5, 3):
        for q in (1.0, 1.3):
            x0 = [math.log(z1), 0.65, math.log(z2), q] if FIX is None else ([math.log(z1), math.log(z2)] if MODE == "birth" else [math.log(z1), math.log(z2), q])
            r = minimize(total, x0, method="Nelder-Mead", options={"maxiter": 800, "xatol": 1e-4, "fatol": 1e-3})
            if best is None or r.fun < best.fun: best = r
z1, pm, z2, q = unpack(best.x)
chi, H0 = sn_chi2(z1, pm, z2, q); tb, ts, lA, t0 = predictions(z1, pm, z2, q, H0)
print(f"FIT (labelled as a fit, not a prediction); mode {MODE}" + (": all three exponents from the birth rule (1/2, 0.6243, 1), only the two switches fitted" if MODE == "birth" else (f"; middle fixed at {FIX:.4f}" if FIX else "")) + "; age prior: at least 13.5 +- 0.5 Gyr")
print(f"  early: a ~ t^(1/2) until z1 = {z1:.0f}")
print(f"  middle: a ~ t^{pm:.3f} until z2 = {z2:.2f}")
print(f"  late:   a ~ t^{q:.3f}  (H0 t0 = {q:.3f})")
print(f"  H0 = {H0:.1f}, age = {t0/yr/1e9:.2f} Gyr")
print(f"  supernovae chi^2 = {chi:.0f}  (standard with dark energy 681, coasting 773)")
print(f"  light elements at {tb:.0f} s; CMB released at {ts/yr/1e3:.0f} kyr; l_A = {lA:.1f}")
print(f"  total misfit {best.fun:.0f}")
print("  standard model for comparison: radiation -> matter at z = 3400 (a ~ t^(2/3)), dark energy from z ~ 0.3, H0 t0 = 0.95")
