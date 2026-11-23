"""Galaxy clusters: does the birth rule's galaxy scale a0 = c/(2 pi age) account for the cluster's pull
without unseen matter?

Coma cluster, hot gas as a beta model (approximate literature values, Briel et al. 1992, H0 = 70):
  n_e(r) = n0 (1 + (r/rc)^2)^(-3 beta/2), n0 = 3.4e-3 cm^-3, rc = 0.29 Mpc, beta = 0.75, T = 8.2 keV (isothermal)
Pull needed to hold the gas (hydrostatic): g(r) = 3 beta kT r / (mu m_p (r^2 + rc^2)), mu = 0.6
Visible pull: gas (rho = 1.17 m_p n_e) plus galaxies' stars (taken as 20% of the gas mass).
Birth-rule pull with a0: g = gN/2 + sqrt(gN^2/4 + gN a0)  (same rule as the galaxy rows)
"""
import math
G, mp, kpc, Msun = 6.674e-11, 1.6726e-27, 3.0857e19, 1.989e30
age = 13.86e9*3.156e7; a0 = 2.998e8/(2*math.pi*age)
n0, rc, beta, kT, mu = 3.4e-3*1e6, 290*kpc, 0.75, 8.2*1.602e-16, 0.6
rho = lambda r: 1.17*mp*n0*(1 + (r/rc)**2)**(-1.5*beta)
def Mgas(R, n=4000):
    s = 0.0; dr = R/n
    for i in range(n):
        r = (i + .5)*dr; s += 4*math.pi*r*r*rho(r)*dr
    return s
print(f"a0 = c/(2 pi age) = {a0:.2e} m/s^2")
print("  r (Mpc)  needed g      visible gN    birth-rule g    needed/birth-rule   needed/visible")
for rM in (0.25, 0.5, 1.0, 2.0):
    r = rM*1000*kpc
    need = 3*beta*kT*r/(mu*mp*(r*r + rc*rc))
    Mb = 1.2*Mgas(r); gN = G*Mb/r**2
    gb = gN/2 + math.sqrt(gN*gN/4 + gN*a0)
    print(f"  {rM:5.2f}    {need:.2e}    {gN:.2e}      {gb:.2e}          {need/gb:5.2f}              {need/gN:5.1f}")
