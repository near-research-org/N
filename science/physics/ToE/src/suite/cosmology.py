"""Birth-rule cosmology: the universe's reach is its age, and every period stretches with the age.

Candidate rule (from GRH/src/iterations/075): the universe has a first tick; the newest center's period
equals the age t. If every period (light's included) is set against that slowest period, a period
emitted at age t_e is seen at age t_0 stretched by t_0/t_e:
    1 + z = t_0 / t_e,  so the scale of the universe grows like t (a coasting, R_h = c t universe).
Then:
  clocks and light curves far away run slow by (1+z), and blackbody light cools as T0 (1+z): automatic;
  the age is 1/H0;
  distances: d_L = (c/H0)(1+z) ln(1+z), with no dark energy put in.
Tested against Pantheon+ (1701 supernovae; diagonal errors only, covariance ignored), the CMB's first
peak, and the light elements.
"""
import numpy as np, math
from scipy.optimize import minimize_scalar, minimize
from scipy.integrate import quad
c = 299792.458  # km/s
d = np.genfromtxt("data/pantheon_plus.dat", names=True, dtype=None, encoding=None)
z = d["zHD"]; mu = d["MU_SH0ES"]; err = d["MU_SH0ES_ERR_DIAG"]
keep = (z > 0.01) & (d["IS_CALIBRATOR"] == 0)
z, mu, err = z[keep], mu[keep], err[keep]

def mu_of(dl): return 5*np.log10(dl) + 25
def fit_H0(dl_unit):                       # dl_unit = d_L * H0 / c; H0 enters only as an offset
    off = mu - mu_of(c*dl_unit)
    w = 1/err**2; s = np.sum(w*off)/np.sum(w)      # s = -5 log10 H0
    chi2 = np.sum(w*(off - s)**2)
    return 10**(-s/5), chi2
coast = (1+z)*np.log(1+z)
def lcdm(Om):
    I = np.array([quad(lambda x: 1/np.sqrt(Om*(1+x)**3 + 1 - Om), 0, zi)[0] for zi in z])
    return (1+z)*I
H0c, chic = fit_H0(coast)
best = minimize_scalar(lambda Om: fit_H0(lcdm(Om))[1], bounds=(0.05, 1.0), method="bounded")
H0l, chil = fit_H0(lcdm(best.x))
H0e, chie = fit_H0(lcdm(1.0))
n = len(z)
print(f"supernovae used: {n} (z > 0.01, calibrators out); chi^2 with diagonal errors only")
print(f"  birth rule (coasting, no dark energy): H0 = {H0c:.1f}, chi^2 = {chic:.0f}")
print(f"  standard (flat, Omega_m = {best.x:.3f} + dark energy): H0 = {H0l:.1f}, chi^2 = {chil:.0f}")
print(f"  matter only, no dark energy:            H0 = {H0e:.1f}, chi^2 = {chie:.0f}")
for zz in (0.5, 1.0, 2.0):
    dc = (1+zz)*math.log(1+zz)
    dl = (1+zz)*quad(lambda x: 1/math.sqrt(best.x*(1+x)**3 + 1 - best.x), 0, zz)[0]
    print(f"  z = {zz}: birth rule minus standard, in magnitudes: {5*math.log10(dc/dl) + 5*math.log10(H0l/H0c):+.3f}")

Gyr = 977.8  # 1/H0 in Gyr for H0 in km/s/Mpc: 977.8/H0
print(f"\nage = 1/H0 = {Gyr/H0c:.1f} Gyr (with this H0); with H0 = 67.4: {Gyr/67.4:.1f} Gyr. Oldest stars: ~12.5-13.5 Gyr (globular clusters)")
print(f"galaxy scale a0 = c H0/(2 pi) = {c*1e3*H0c/3.086e19/(2*math.pi):.2e} m/s^2 (fits 1.2e-10)")

# CMB first peak: l ~ pi * D_M / r_s, coasting: D_M = (c/H0) ln(1+z*), comoving sound horizon
# r_s = (c/sqrt 3)(1/H0) ln(T_start/T_*) if sound waves run from temperature T_start down to T_* = 3000 K
zs = 1090
for Tstart, name in ((3000*math.e, "e x T* (a short history)"), (1.16e10, "1 MeV (light elements)"), (1.4e32, "Planck temperature")):
    l = math.pi*math.log(1 + zs)*math.sqrt(3)/math.log(Tstart/3000)
    print(f"CMB first peak if sound starts at {name}: l ~ {l:.1f}   (measured 220)")

# light elements: when is the universe at T = 0.08 MeV (deuterium survives)? coasting: t = (1/H0) T0/T
T0 = 2.35e-4  # eV
t_coast = Gyr/67.4*1e9*3.156e7*T0/0.08e6
print(f"\nlight elements: T = 0.08 MeV is reached at {t_coast/3.156e7:.0f} years (standard: ~3 minutes); free neutrons live 878 s."
      "\n  Known (Kaplinghat et al. 1999): a coasting universe can make enough helium-4 at high baryon density, but almost no deuterium (measured D/H = 2.5e-5).")
