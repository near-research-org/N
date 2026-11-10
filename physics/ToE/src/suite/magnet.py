"""Pedro's arrow rule, with the arrow the particle's own spin (like a magnet).

Spins are full frames (several axes); the interaction depends on the two frames and the line between
them. Lowest order, keeping toward/away of both arrows (not one projection), and rotation-invariant:
    U = kappa [ s_i . s_j - 3 (s_i . n)(s_j . n) ] / r^3      (the magnet / dipole form)
Checks:
 (1) on the line: the other arrow pointing at you pulls, pointing away pushes (Pedro).
 (2) side by side: parallel push, antiparallel pull.
 (3) ordinary matter (spins every which way): the force on a body averages to zero, so orbits feel nothing.
 (4) the nuclear force's spin part has exactly this shape (the tensor operator S12); the lower energy for
     spins along the line makes the deuteron prolate: measured quadrupole +0.286 fm^2 (prolate).
"""
import numpy as np
rng = np.random.default_rng(0)
def force(si, sj, r):                      # force on i from j, kappa = 1; r = x_i - x_j
    d = np.linalg.norm(r); n = r/d
    a, b, ab = si @ n, sj @ n, si @ sj
    # F = -grad_x U for U = (ab - 3 a b)/d^3
    return 3/d**4*((ab - 5*a*b)*n + a*sj + b*si)
z = np.array([0, 0, 1.0]); x = np.array([1.0, 0, 0])
F = force(z, z, z)[2];   print(f"(1) on the line, the other arrow pointing at you: force along the line {F:+.1f} -> {'pull' if F < 0 else 'push'}")
F = force(z, -z, z)[2];  print(f"    on the line, the other arrow pointing away from you: force along the line {F:+.1f} -> {'pull' if F < 0 else 'push'}")
F = force(z, z, x)[0];   print(f"(2) side by side, parallel: {F:+.1f} -> {'pull' if F < 0 else 'push'};", end=" ")
F = force(z, -z, x)[0];  print(f"antiparallel: {F:+.1f} -> {'pull' if F < 0 else 'push'}")
S = rng.normal(size=(200000, 3)); S /= np.linalg.norm(S, axis=1)[:, None]
T = rng.normal(size=(200000, 3)); T /= np.linalg.norm(T, axis=1)[:, None]
Fm = np.mean([force(S[k], T[k], x) for k in range(0, 200000, 4)], axis=0)
print(f"(3) spins every which way: mean force {np.linalg.norm(Fm):.4f} (one aligned pair: {np.linalg.norm(force(z, z, z)):.1f})")
U = lambda si, sj, n: si @ sj - 3*(si @ n)*(sj @ n)
print(f"(4) energy, spins along the line {U(z, z, z):+.0f} vs across it {U(z, z, x):+.0f}: along is lower -> prolate (deuteron: +0.286 fm^2, prolate)")
