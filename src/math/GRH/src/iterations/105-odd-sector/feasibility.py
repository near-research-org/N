"""Feasibility (floating point) of the rigorous route for (i'), the odd sector at L^2 = 3.

M(h) = (1/2pi) int |H|^2 Psi,  Psi(t) = Re psi(1/4 + it/2) - log pi - sqrt2 log2 cos(t log2).
Lower form: Psi_T = Psi on |t| <= T, c_T = Re psi(1/4 + iT/2) - log pi - sqrt2 log2 beyond (<= Psi there).
M_T = c_T + K_T,  (K_T)_mn = (1/pi) int_0^T (Psi - c_T) Re(Phi_m conj Phi_n) dt,
Phi_n(t) = sqrt((2n+1)/(2a)) 2a i^n j_n(a t)  (orthonormal Legendre on [-a, a])."""
import sys
import numpy as np
from scipy.special import spherical_jn, psi

a = np.log(3) / 2
beta = np.sqrt(2) * np.log(2)
Psi = lambda t: psi(0.25 + 0.5j * t).real - np.log(np.pi) - beta * np.cos(t * np.log(2))

def MT_odd(T, N, panels_per_unit=2, nodes=24):
    xg, wg = np.polynomial.legendre.leggauss(nodes)
    P = int(np.ceil(T * panels_per_unit))
    e = np.linspace(0, T, P + 1)
    t = ((e[:-1, None] + e[1:, None]) / 2 + (e[1:, None] - e[:-1, None]) / 2 * xg).ravel()
    wt = ((e[1:, None] - e[:-1, None]) / 2 * wg).ravel()
    cT = psi(0.25 + 0.5j * T).real - np.log(np.pi) - beta
    odd = np.arange(1, N, 2)
    c = np.sqrt((2 * odd + 1) / (2 * a)) * 2 * a
    J = np.array([spherical_jn(n, a * t) for n in odd]) * c[:, None]   # |Phi_n| up to the i^n phase
    sign = np.array([(-1.0) ** ((m - n) // 2) for m in odd for n in odd]).reshape(len(odd), len(odd))
    K = sign * ((J * ((Psi(t) - cT) * wt)) @ J.T) / np.pi
    return cT, cT + np.linalg.eigvalsh(K)[0]

for T in [100, 200, 400, 800]:
    for N in [int(1.6 * a * T) + 40, int(2.0 * a * T) + 60]:
        cT, lam = MT_odd(T, N)
        print(f"T = {T:4d}  N = {N:4d}  c_T = {cT:.4f}  lowest eigenvalue of M_T (odd) = {lam:+.6f}", flush=True)
