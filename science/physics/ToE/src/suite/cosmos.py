"""Cosmology and the frontier: what Pedro's universe (infinite, no large-scale thinning) faces.

(1) Olbers: an infinite, unchanging, uniformly lit universe has a sky as bright as a star's surface.
(2) Seeliger: in an infinite uniform universe the total 1/r^2 pull is not defined; it depends on the
    shape you sum over. The theory must say how the whole universe pulls.
(3) A cutoff length L for the whole-universe pull would set two scales at once:
    dark energy Lambda ~ 3/L^2 and an acceleration a0 = c^2/(2 pi L) below which the pull of the
    universe matters (the MOND scale). Test both against galaxies with L from the measured Lambda.
(4) Particle frontier: three wobble modes and CP violation; the Koide relation of lepton masses.
"""
import math, random

# (1) Olbers
T_sun = 5772.0
print(f"(1) Olbers: infinite, unchanging, uniform universe -> sky at a star's surface, ~{T_sun:.0f} K;"
      f" measured: dark sky, background 2.7255 K")

# (2) Seeliger: pull at the origin from a uniform cloud, summed over a ball vs a cube both centred
#     slightly off the point. Units G = density = 1.
random.seed(2)
def pull(shape, N=400000, R=1.0, off=0.3):
    s = 0.0
    for _ in range(N):
        if shape == "ball":
            while True:
                x, y, z = (random.uniform(-R, R) for _ in range(3))
                if x*x + y*y + z*z <= R*R: break
            vol = 4/3*math.pi*R**3
        else:
            x, y, z = (random.uniform(-R, R) for _ in range(3)); vol = 8*R**3
        x += off                                  # the point sits 'off' from the centre
        r = math.sqrt(x*x + y*y + z*z)
        if r > 1e-3: s += x/r**3
    return s*vol/N
b, c = pull("ball"), pull("cube")
print(f"(2) Seeliger: pull on a point 0.3 from the centre of a uniform ball {b:+.2f}, of a cube {c:+.2f}"
      f" (exact for the ball: {4/3*math.pi*0.3:+.2f}); always toward the centre of whatever region is summed -> not defined")

# (3) one length for dark energy and the galaxy scale
cl = 2.998e8; G = 6.674e-11; Msun = 1.989e30; kpc = 3.086e19
Lam = 1.1056e-52                                  # m^-2 (Planck 2018)
L = 1/math.sqrt(Lam/3); a0 = cl**2/(2*math.pi*L)
print(f"(3) from the measured Lambda: L = {L:.2e} m;  a0 = c^2/(2 pi L) = {a0:.2e} m/s^2 (galaxy fits: 1.2e-10)")
Mb = 6e10*Msun
def v_rot(r, a0):
    aN = G*Mb/r**2
    a = aN/2 + math.sqrt(aN**2/4 + aN*a0)      # 'simple' interpolation: a = aN where aN >> a0, sqrt(aN a0) where aN << a0
    return math.sqrt(a*r)/1e3
for rk, obs in ((10, 230), (20, 215), (25, 200)):
    print(f"    Milky Way at {rk:2d} kpc: Newton {math.sqrt(G*Mb/(rk*kpc))/1e3:5.0f} km/s,"
          f" with a0 from Lambda {v_rot(rk*kpc, a0):5.0f}, with a0 = 1.2e-10 {v_rot(rk*kpc, 1.2e-10):5.0f};  measured ~{obs}")
btf = 1/(G*a0*Msun)*1e12
print(f"    flat speed v and visible mass M: M = v^4/(G a0) = {btf:.0f} Msun per (km/s)^4; measured (McGaugh) ~47")

# (4) particle frontier
n_phase = lambda n: (n - 1)*(n - 2)//2
print(f"(4) CP violation needs an irreducible phase among mixing modes: 2 modes -> {n_phase(2)}, 3 modes -> {n_phase(3)}"
      " (measured: CP violation exists, 3 generations; Jarlskog J = 3.1e-5)")
me, mm, mt = 0.51099895, 105.6583755, 1776.93
Q = (me + mm + mt)/(math.sqrt(me) + math.sqrt(mm) + math.sqrt(mt))**2
print(f"    Koide: (me+mmu+mtau)/(sqrt me + sqrt mmu + sqrt mtau)^2 = {Q:.6f}  (2/3 = {2/3:.6f})")
