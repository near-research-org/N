"""The late push as structure (Pedro, 2026-11-05: the spin force pushes as well as pulls; structure can push
globally as a magnet pushes locally). How does the push's strength per volume change as the universe grows?
  push per volume ~ a^n:  n = 0 is a constant push (Lambda); n > 0 grows with the universe, as structure does.
Fit n and the push's size to the supernovae (Pantheon+, diagonal errors) and the CMB's acoustic scale
(l_A = 301.47 +- 0.09, Planck; used with +-0.3), with the unseen matter of the standard model put in.
"""
import numpy as np, math
G, c, Mpc = 6.674e-11, 2.998e8, 3.0857e22
rho_unit = 1.878e-26; rho_r0 = 4.645e-31*1.6918; wb, wm = 0.0224, 0.143; zs = 1090.0
d = np.genfromtxt("data/pantheon_plus.dat", names=True, dtype=None, encoding=None)
k = (d["zHD"] > 0.01) & (d["IS_CALIBRATOR"] == 0); zsn, musn, esn = d["zHD"][k], d["MU_SH0ES"][k], d["MU_SH0ES_ERR_DIAG"][k]
la = np.linspace(math.log(1e-9), 0, 120001); A = np.exp(la)
def model(wP, n):
    H = np.sqrt(8*math.pi*G/3*(wm*rho_unit/A**3 + rho_r0/A**4 + wP*rho_unit*A**n))
    f = c/(A*H); cum = np.concatenate([[0], np.cumsum(0.5*(f[1:] + f[:-1])*np.diff(la))])
    D = lambda z: cum[-1] - np.interp(np.log(1/(1+z)), la, cum)
    R = wb*31500*(2.7255/2.7)**-4*A; g = f/np.sqrt(3*(1 + R))
    rcum = np.concatenate([[0], np.cumsum(0.5*(g[1:] + g[:-1])*np.diff(la))]) + g[0]
    lA = math.pi*D(zs)/np.interp(np.log(1/(1+zs)), la, rcum)
    Dl = D(zsn)*(1+zsn)/Mpc; off = musn - (5*np.log10(Dl) + 25); w = 1/esn**2; s = np.sum(w*off)/np.sum(w)
    chi = np.sum(w*(off - s)**2)
    t0 = np.sum(0.5*(1/H[1:] + 1/H[:-1])*np.diff(la))/3.156e16
    return chi, lA, H[-1]*Mpc/1e3, t0
best = {}
for n in np.round(np.arange(-1.5, 1.51, 0.25), 2):
    bb = None
    for wP in np.linspace(0.15, 0.55, 81):
        chi, lA, H0, t0 = model(wP, n)
        tot = chi + ((lA - 301.47)/0.3)**2
        if bb is None or tot < bb[0]: bb = (tot, chi, lA, H0, t0, wP)
    best[n] = bb
print(" n (push ~ a^n)   SN chi^2   l_A     H0     age Gyr   total")
for n, (tot, chi, lA, H0, t0, wP) in best.items():
    print(f"  {n:+5.2f}          {chi:6.1f}    {lA:6.2f}  {H0:5.1f}   {t0:5.2f}   {tot:7.1f}")
nb = min(best, key=lambda n: best[n][0])
print(f"best n = {nb:+.2f} (n = 0 is a constant push; equation of state w = -1 - n/3 = {-1 - nb/3:.2f})")
