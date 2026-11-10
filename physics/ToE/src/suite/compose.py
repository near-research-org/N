"""Spins compose (Pedro, 2026-11-05): spins multiply rather than add; aligned spins (a magnet) are strong.

A spin is a turn (a frame). Composing turns = multiplying unit quaternions.
 (1) stability: a product of unit quaternions stays a unit quaternion; nothing explodes, angles just add.
 (2) aligned turns add their angles in step (N times one); turns pointing every way add like a random walk
     (sqrt(N) times one). So an aligned crowd beats a random crowd by sqrt(N).
 (3) gravity as the random composition of every spin in the universe: weaker than the electric force by
     sqrt(N_universe)? (the Eddington-Dirac large-number coincidence, here with a reason)
"""
import numpy as np, math
rng = np.random.default_rng(0)
def mul(p, q):
    w1, v1, w2, v2 = p[..., :1], p[..., 1:], q[..., :1], q[..., 1:]
    return np.concatenate([w1*w2 - np.sum(v1*v2, -1, keepdims=True), w1*v2 + w2*v1 + np.cross(v1, v2)], -1)
q = np.array([1.0, 0, 0, 0])
for i in range(10**5):
    a = rng.normal(size=3); a /= np.linalg.norm(a); th = rng.uniform(0, 2*np.pi)
    q = mul(q, np.concatenate([[math.cos(th/2)], math.sin(th/2)*a]))
print(f"(1) after 100000 compositions of arbitrary turns the result has length {np.linalg.norm(q):.12f}: nothing blows up")
eps = 1e-3
print("(2) N small turns (each 0.001 rad): resulting turn angle, aligned vs pointing every way")
for N in (100, 10**4, 10**6):
    trials = 200 if N < 10**6 else 40
    ang = []
    for _ in range(trials):
        axes = rng.normal(size=(N, 3)); axes /= np.linalg.norm(axes, axis=1)[:, None]
        v = (eps*axes).sum(0)                      # small turns: the composed rotation vector is the sum (to first order)
        ang.append(np.linalg.norm(v))
    print(f"    N = {N:>8}: aligned {N*eps:10.4f}   every way {np.mean(ang):8.4f}   ratio {N*eps/np.mean(ang):9.1f}   sqrt(N) {math.sqrt(N):8.1f}")
G, c, mp, me, H0 = 6.6743e-11, 2.998e8, 1.67262e-27, 9.10938e-31, 70.0*1e3/3.0857e22
ke2 = 8.98755e9*(1.602177e-19)**2
rho_b = 0.0224*1.878e-26
Nb = rho_b*(4*math.pi/3)*(c/H0)**3/mp
print(f"(3) baryons within the Hubble distance c/H0: N = {Nb:.2e}, sqrt(N) = {math.sqrt(Nb):.2e}")
print(f"    electric / gravitational pull, proton on electron: {ke2/(G*mp*me):.2e}   (ratio to sqrt N: {ke2/(G*mp*me)/math.sqrt(Nb):.2f})")
print(f"    electric / gravitational pull, proton on proton:   {ke2/(G*mp*mp):.2e}   (ratio to sqrt N: {ke2/(G*mp*mp)/math.sqrt(Nb):.4f})")
t = 13.8e9
print(f"    if this held at every age with N growing like the age, G would drift by {0.5/t:.1e} per year;"
      f" lunar laser ranging allows |dG/dt|/G < 1e-13 per year")
