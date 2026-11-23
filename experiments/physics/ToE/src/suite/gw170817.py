"""GW170817: what an instantaneous change in the pull would look like at LIGO.

Two neutron stars, 40 Mpc away, at gravitational-wave frequency 100 Hz.
Instantaneous: the tidal field of the binary's changing shape, felt at once, falls as 1/R^5
  (quadrupole tidal acceleration), so the strain is about 3 G mu a^2 / (R^5 (2 Omega)^2).
Travelling wave (what was measured): about 4 G^2 mu M / (c^4 a R).
"""
import math
G, c, Msun, Mpc = 6.674e-11, 2.998e8, 1.989e30, 3.086e22
M = 2.74*Msun; mu = 1.36*1.38/2.74*Msun; R = 40*Mpc
Om = math.pi*100.0; a = (G*M/Om**2)**(1/3)
h_inst = 3*G*mu*a*a/(R**5*(2*Om)**2)
h_wave = 4*G*G*mu*M/(c**4*a*R)
yr = 3.156e7
print(f"light travel time: {R/c/yr/1e6:.0f} million years")
print(f"arrival, instantaneous: {R/c/yr/1e6:.0f} million years before the light;  measured: gravity 1.7 s before the light")
print(f"strain at 100 Hz, instantaneous tidal change: {h_inst:.0e};  travelling wave: {h_wave:.0e};  measured: ~1e-22")
