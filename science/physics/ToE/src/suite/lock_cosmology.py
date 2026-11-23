"""The lock's two kinds as the universe's contents, with Pedro's pull.

Locked spins (move at c): their periods stretch with the universe, so each one's energy falls as 1/a;
  diluted by volume, their energy density falls as a^-4: radiation.
Wobbling spins (held loops, rest energy m c^2 fixed by the holding pull): density falls as a^-3: matter.
Pedro's pull on a shell: pull factor (1 + 3 w^2/c^2 - 6 w_r^2/c^2), w = the source's motion.
  Matter at rest: factor 1. Locked spins moving every way at c: average factor 4 - 6<cos^2> = 2.
  So a shell decelerates as  a''/a = -(4 pi G/3)(rho_m + 2 rho_r) + Lambda c^2/3:  Friedmann's equation.
Then: when does radiation hand over to matter (a content ratio), and what does the late push need?
"""
import numpy as np, math
from scipy.integrate import solve_ivp, quad
G, c, yr, Mpc = 6.674e-11, 2.998e8, 3.156e7, 3.0857e22
rng = np.random.default_rng(0); u = rng.normal(size=(10**6, 3)); u /= np.linalg.norm(u, axis=1)[:, None]
print(f"(1) Pedro's pull from locked spins moving every way at c: average factor {np.mean(4 - 6*u[:, 2]**2):.4f} (GR: rho + 3p = 2 rho)")
rho_unit = 1.878e-26                                         # kg/m^3 per (omega = Omega h^2)
rho_r0 = 4.645e-31*1.6918                                    # photons + neutrinos today
T0 = 2.348e-4; zs = 1090.0; wb = 0.0224
d = np.genfromtxt("data/pantheon_plus.dat", names=True, dtype=None, encoding=None)
k = (d["zHD"] > 0.01) & (d["IS_CALIBRATOR"] == 0); zsn, musn, esn = d["zHD"][k], d["MU_SH0ES"][k], d["MU_SH0ES_ERR_DIAG"][k]

def universe(wm, wL=0.0):
    """Zero-energy shell (flat): a'^2 = (8 pi G/3)(rho_m/a + rho_r/a^2 + rho_L a^2); integrate t and distances in ln a."""
    rm, rL = wm*rho_unit, wL*rho_unit
    la = np.linspace(math.log(1e-12), 0, 200001); A = np.exp(la)
    H = np.sqrt(8*math.pi*G/3*(rm/A**3 + rho_r0/A**4 + rL))
    dt = 1/H                                           # dt/dln a
    ts = np.concatenate([[0], np.cumsum(0.5*(dt[1:] + dt[:-1])*np.diff(la))]) + 1/(2*H[0])
    t0 = ts[-1]; H0 = H[-1]*Mpc/1e3
    t_of_a = lambda a: float(np.interp(math.log(a), la, ts))
    tb, tr = t_of_a(T0/0.08e6), t_of_a(1/(1+zs))
    f = c/(A*H)                                        # c dt/a per dln a
    cum = np.concatenate([[0], np.cumsum(0.5*(f[1:] + f[:-1])*np.diff(la))])
    D_of_a = lambda a: cum[-1] - float(np.interp(math.log(a), la, cum))
    R = wb*31500*(2.7255/2.7)**-4*A
    g = f/np.sqrt(3*(1 + R))
    rcum = np.concatenate([[0], np.cumsum(0.5*(g[1:] + g[:-1])*np.diff(la))]) + g[0]
    rs = float(np.interp(math.log(1/(1+zs)), la, rcum))
    lA = math.pi*D_of_a(1/(1+zs))/rs
    zeq = rm/rho_r0 - 1
    Dl = np.array([D_of_a(1/(1+z)) for z in zsn])*(1+zsn)/Mpc
    off = musn - (5*np.log10(Dl) + 25); w = 1/esn**2; sh = np.sum(w*off)/np.sum(w); chi = np.sum(w*(off - sh)**2)
    return dict(zeq=zeq, tb=tb, tr=tr/yr/1e3, lA=lA, age=t0/yr/1e9, H0=H0, chi=chi)

cases = [("visible matter only (baryons), no Lambda", dict(wm=wb)),
         ("baryons + unseen matter (omega_m = 0.143), no Lambda", dict(wm=0.143)),
         ("baryons + unseen matter + constant Lambda (standard)", dict(wm=0.143, wL=0.313))]
print("\n(2) contents -> history   [z_eq | light elements s | CMB kyr | l_A | age Gyr | H0 | SN chi^2]")
for name, kw in cases:
    r = universe(**kw)
    print(f"  {name}:\n     z_eq {r['zeq']:6.0f} | {r['tb']:6.0f} | {r['tr']:6.0f} | {r['lA']:6.1f} | {r['age']:5.2f} | {r['H0']:5.1f} | {r['chi']:5.0f}")
print("  measured: z_eq ~ 3400 | ~180 s | 380 kyr | 301.5 | 13.8 (standard) | 67-73 | (best 681)")
print("\n(3) a Lambda tied to the age, Lambda c^2/3 = k/t^2 (the birth rule's reach c x age):")
print("    a changing Lambda feeds the shell energy at dE/dt = -(dLambda/dt) c^2 a^2/3 = 2k a^2/t^3;")
print("    in the radiation era a^2 ~ t, so E ~ 2k (1/t_first - 1/t): it diverges at the first tick.")
print("    It cannot hold from the start; it could only switch on late.")
print(f"\n(4) the hand-over needs unseen matter: with visible matter only, z_eq = {wb*rho_unit/rho_r0 - 1:.0f}; the fit's first switch was 3844")
