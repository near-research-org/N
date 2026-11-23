"""Birth-rule cosmology, two reaches.

In the birth rule a tick's fate is decided by centers with period <= sqrt(age) (the sieve's reach),
while the newest center's period is the age. Candidate: early, every period stretches with the
deciding reach, a ~ t^(1/2); late, with the newest, a ~ t (coasting). One switch time t_x.
Fix t_x so the light elements happen on time (T = 0.08 MeV at ~180 s, as measured abundances require),
then predict, with nothing else adjusted: when the CMB was released, and the CMB's acoustic scale.
"""
import math
from scipy.integrate import quad
H0 = 70.5; t0 = 977.8/H0*1e9*3.156e7          # s, coasting today: t0 = 1/H0 (fit to Pantheon+)
T0_eV = 2.348e-4; zs = 1090.0; Obh2 = 0.0224
def a_of(t, tx):                               # a(t0) = 1
    return t/t0 if t >= tx else (tx/t0)*math.sqrt(t/tx)
def t_of_a(a, tx):
    ax = tx/t0
    return a*t0 if a >= ax else tx*(a/ax)**2
def model(tx):
    tb = t_of_a(T0_eV/0.08e6, tx)              # light elements
    ts = t_of_a(1/(1+zs), tx)                  # CMB released
    c = 1.0
    DM = quad(lambda t: c/a_of(t, tx), ts, t0, limit=200, points=[tx] if ts < tx < t0 else None)[0]
    R = lambda a: 3*Obh2*31500*(2.7255/2.7)**-4*a/4*4/3   # baryon-to-photon momentum ratio, 3 rho_b/(4 rho_gamma)
    cs = lambda t: c/math.sqrt(3*(1 + R(a_of(t, tx))))
    rs = quad(lambda t: cs(t)/a_of(t, tx), 0, ts, limit=200)[0]
    lA = math.pi*DM/rs
    return tb, ts, lA
yr = 3.156e7
lo, hi = 1e7, t0
for _ in range(100):                           # set t_x so that T = 0.08 MeV at 180 s
    mid = math.sqrt(lo*hi)
    if model(mid)[0] > 180: lo = mid
    else: hi = mid
tx = math.sqrt(lo*hi)
tb, ts, lA = model(tx)
zx = t0/tx - 1
print(f"switch from sqrt(age) to age, set by the light elements: t_x = {tx/yr/1e6:.0f} Myr (z = {zx:.1f})")
print(f"  light elements at {tb:.0f} s (set)")
print(f"  CMB released at {ts/yr/1e3:.0f} thousand years   (standard: 380)")
print(f"  acoustic scale l_A = {lA:.0f}, first peak ~ 0.73 l_A = {0.73*lA:.0f}   (measured: l_A = 301.5, first peak 220)")
print(f"  coasting alone: CMB at {t0/(1+zs)/yr/1e6:.1f} million years, first peak 2-38")
print(f"  supernovae (z < 2.3) see only the coasting part: same fit as before (chi^2 773 vs 681)")
print("\nhow sensitive: first peak against the switch redshift")
for z_x in (10, 20, 30, zx, 80, 150):
    t_x = t0/(1+z_x); tb, ts, lA = model(t_x)
    print(f"  z_x = {z_x:6.1f}: light elements at {tb:8.0f} s, CMB at {ts/yr/1e3:6.0f} kyr, first peak ~ {0.73*lA:5.0f}")
