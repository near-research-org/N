"""The force as one integral over every spin within reach (MODEL §3, Pedro): three tests.

The force on a spin is the sum over every spin in its reach sphere (centred on itself: each observer is its own
centre) of the spin force, weighted by the sphere's 1/r^2.
1. The whole sky: an even background cancels for every spin, because each one's reach is centred on itself.
   Its outward average is the pull to the edge: c^2 ~ 2 pi G rho R^2 (Mach, O4b').
2. Two clumps in that background: what is left is the uncancelled part, and it falls as 1/d^2.
3. The switch is locking: two spins pull through their arrows' projection only while locked to the same
   rhythm. Locking holds while the coupling beats their rhythm difference (Adler 1946); past that distance the
   arrows turn against each other and the projection averages to zero.
"""
import math
import numpy as np
rng = np.random.default_rng(7)
# ---- 1 ----
def background(n, R):
    u = rng.normal(size=(n, 3)); u /= np.linalg.norm(u, axis=1)[:, None]
    r = R*rng.random(n)**(1/3); return u*r[:, None]
def pull_on_origin(pts, m=1.0):
    r = np.linalg.norm(pts, axis=1); return (m*pts/r[:, None]**3).sum(axis=0)
R, n = 1.0, 400000
bg = background(n, R); bg = np.concatenate([bg, -bg])     # antipodal pairs: an even sky
F_bg = pull_on_origin(bg, 1/len(bg))
print(f"1. even background ({len(bg)} spins) on a spin at the centre of its own reach: net {np.linalg.norm(F_bg):.1e} (exactly cancels)")
G, rho, c, age = 6.6743e-11, 8.53e-27, 299792458, 13.787e9*3.156e7
print(f"   outward average (the pull to the edge): 2 pi G rho (c age)^2 = {2*math.pi*G*rho*(c*age)**2:.2e} vs c^2 = {c*c:.2e} (ratio {2*math.pi*G*rho*(c*age)**2/c**2:.2f})")
# ---- 2 ----
print("2. a clump at distance d, the background around the spin still centred on it:")
ds = [0.1, 0.2, 0.4]; Fs = []
for d in ds:
    clump = rng.normal(scale=0.01, size=(2000, 3)) + np.array([d, 0, 0])
    Fc = pull_on_origin(clump, 1/2000)
    Fs.append(np.linalg.norm(Fc + F_bg))
    print(f"   d = {d}: pull {Fs[-1]:.3f}")
sl = np.polyfit(np.log(ds), np.log(Fs), 1)[0]
print(f"   falls as d^{sl:.3f} (1/d^2 is -2)")
# ---- 3 ----
print("3. the switch: two spins' rhythms differ by D; their coupling falls as (r0/r)^3 (the magnet rule).")
D, K0, r0 = 1.0, 4.0, 1.0
for r in (0.8, 1.0, 1.2, 1.4, 1.5, 1.6, 1.8, 2.2, 3.0):
    K = K0*(r0/r)**3
    # phase difference obeys dphi/dt = D - 2K sin(phi); time-average of cos(phi) (the projection)
    phi, dt, acc = 0.0, 0.01, 0.0
    for t in range(60000):
        phi += (D - 2*K*math.sin(phi))*dt
        if t > 20000: acc += math.cos(phi)
    avg = acc/40000
    locked = 2*K >= D
    print(f"   r = {r:.1f}: coupling {K:.2f}, {'locked  ' if locked else 'unlocked'}, averaged projection {avg:+.3f}")
rc = r0*(2*K0/D)**(1/3)
print(f"   the force switches off at r = r0 (2 K0/D)^(1/3) = {rc:.2f}: a step, not a slow fade")
# ---- 3b: with the universe's jiggle (noise on the rhythm difference), the step smooths into a tail ----
print("3b. with the far universe's jiggle shaking the phase (noise strength T):")
T = 0.25
rs = [1.6, 1.8, 2.0, 2.2, 2.4, 2.7, 3.0, 3.5]; avgs = []
for r in rs:
    K = K0*(r0/r)**3
    phi, dt, acc, N = 0.0, 0.01, 0.0, 0
    noise = rng.normal(size=400000)*math.sqrt(2*T*dt)
    for t in range(400000):
        phi += (D - 2*K*math.sin(phi))*dt + noise[t]
        if t > 50000: acc += math.cos(phi); N += 1
    avgs.append(acc/N)
    print(f"   r = {r:.1f}: averaged projection {acc/N:+.4f}")
tail = [(r, a) for r, a in zip(rs, avgs) if r >= 2.0 and a > 0]
sl = np.polyfit([r for r, _ in tail], np.log([a for _, a in tail]), 1)[0]
print(f"   beyond the switch the projection falls roughly as e^(-r/{-1/sl:.2f}) (in units of r0): a smooth tail, like the measured one")
