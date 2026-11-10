"""Feasibility (floating point) of the lower-form route for (i) and (ii').
(i):   lambda_2 of the even part of M_T = c_T + K_T (needs > 0; true lambda_2(M_e) ~ 9.46e-4).
(ii'): 2 <a, M_T^{-1} a> on the odd part (needs <= 1; true value 0.99933), using M >= M_T => M^{-1} <= M_T^{-1}."""
import numpy as np
from scipy.special import spherical_jn, spherical_in, psi

a = np.log(3) / 2
beta = np.sqrt(2) * np.log(2)
Psi = lambda t: psi(0.25 + 0.5j * t).real - np.log(np.pi) - beta * np.cos(t * np.log(2))

def block(T, N, parity, ppu=2, nodes=24):
    xg, wg = np.polynomial.legendre.leggauss(nodes)
    P = int(np.ceil(T * ppu)); e = np.linspace(0, T, P + 1)
    t = ((e[:-1, None] + e[1:, None]) / 2 + (e[1:, None] - e[:-1, None]) / 2 * xg).ravel()
    wt = ((e[1:, None] - e[:-1, None]) / 2 * wg).ravel()
    cT = psi(0.25 + 0.5j * T).real - np.log(np.pi) - beta
    ns = np.arange(parity, N, 2)
    c = np.sqrt((2 * ns + 1) / (2 * a)) * 2 * a
    J = np.array([spherical_jn(n, a * t) for n in ns]) * c[:, None]
    s = np.array([(-1.0) ** ((n - parity) // 2) for n in ns])
    J = J * s[:, None]
    K = (J * ((Psi(t) - cT) * wt)) @ J.T / np.pi
    A = (-1.0) ** ns * np.sqrt(a) * np.sqrt((2 * ns + 1) / 2) * 2 * spherical_in(ns, a / 2)
    return cT, cT * np.eye(len(ns)) + K, A

if __name__ == "__main__":
  for T in [100, 200, 400, 800, 1600]:
      N = int(1.6 * a * T) + 40
      cT, Me, Ae = block(T, N, 0)
      ev = np.linalg.eigvalsh(Me)
      cT, Mo, Ao = block(T, N, 1)
      s_o = 2 * Ao @ np.linalg.solve(Mo, Ao)
      print(f"T = {T:5d} N = {N:5d}: (i) even M_T lowest two {ev[0]:+.6f} {ev[1]:+.4e}   (ii') 2<a,M_T^-1 a> = {s_o:.6f}", flush=True)
