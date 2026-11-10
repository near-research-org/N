"""Orbits only tighten: energy flowing from the orbit into the universe's field (Pedro: 'two groups just
coming together; it sounds like a theorem').

Toy: one oscillator (the orbit, frequency 1) coupled weakly to N field modes spread around its frequency.
Every force here runs the same forward and backward in time. Count how much of the orbit's energy is
still in the orbit late on: with few modes it comes back (recurrence); with many it leaves and stays out.
"""
import numpy as np
from scipy.linalg import eigh
def run(N, g=0.02, T=4000.0, steps=4000):
    w = np.linspace(0.8, 1.2, N) if N > 1 else np.array([1.0])
    K = np.diag(np.concatenate([[1.0], w**2]))
    K[0, 1:] = K[1:, 0] = g*np.sqrt(w)*np.sqrt(0.4/N)      # coupling strength fixed per unit of frequency
    lam, V = eigh(K); om = np.sqrt(lam)
    x0 = np.zeros(N + 1); x0[0] = 1.0                      # all energy starts in the orbit
    a = V.T @ x0
    ts = np.linspace(0, T, steps)
    x = (V*a) @ np.cos(np.outer(om, ts)); v = -(V*(a*om)) @ np.sin(np.outer(om, ts))
    E0 = 0.5*(v[0]**2 + x[0]**2)
    late = E0[ts > T/2]
    return E0[0], late.mean(), late.max()
print(" field modes   orbit energy late on (mean / largest), started at 0.5")
for N in (1, 3, 10, 100, 1000):
    e0, m, mx = run(N)
    print(f"   {N:6d}      {m:.4f} / {mx:.4f}")
