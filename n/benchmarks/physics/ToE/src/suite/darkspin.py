"""Galaxies and clusters with the dark spins (MODEL §1, item 9: reversed-hand neutral spins, felt only by
gravity, cold, collisionless). Their amount, 5.36x the visible, is put in (not yet derived).

1. Milky Way rotation: the visible mass alone (suite: 161/114/102 km/s at 10/20/25 kpc) plus a halo of dark
   spins. Cold collisionless matter settles into the NFW shape (simulations); mass M200 ~ 1.0e12 Msun from
   Gaia, concentration ~ 12.
2. Clusters hold the cosmic mix: visible share Omega_b/Omega_m = 1/(1 + 5.36), against what X-ray and
   lensing measure for clusters.
"""
import math
G, Msun, kpc = 6.6743e-11, 1.98847e30, 3.0857e19
H0 = 67.4e3/3.0857e22; rho_c = 3*H0**2/(8*math.pi*G)
def v_nfw(r_kpc, M200=1.0e12, conc=12):
    R200 = (3*M200*Msun/(4*math.pi*200*rho_c))**(1/3); rs = R200/conc
    m = lambda x: math.log(1 + x) - x/(1 + x)
    r = r_kpc*kpc; M = M200*Msun*m(r/rs)/m(conc)
    return math.sqrt(G*M/r)/1e3, R200/kpc
vis = {10: 161, 20: 114, 25: 102}; meas = {10: 230, 20: 215, 25: 200}
out = []
for r, v in vis.items():
    vh, R200 = v_nfw(r); vt = math.hypot(v, vh); out.append(vt)
    print(f"1. {r} kpc: visible {v} + dark spins {vh:.0f} -> {vt:.0f} km/s (measured ~{meas[r]})")
print(f"   halo M200 = 1.0e12 Msun, R200 = {R200:.0f} kpc, concentration 12 (put in, from Gaia)")
fb = 1/(1 + 5.36)
print(f"2. clusters: visible share of the mass {fb:.3f} if they hold the cosmic mix; measured (gas ~0.12-0.13 + stars ~0.015) ~0.14,"
      f" ratio {0.14/fb:.2f} (some gas is pushed out, as simulations show)")
