"""Floating-point feasibility of the 106 method at larger reach (exploratory).
Reach a: test functions supported in [-a, a] (log scale); every prime power n < e^{2a} enters
Psi(t) = Re psi(1/4+it/2) - log pi - sum_{n < e^{2a}} 2 Lambda(n) n^{-1/2} cos(t log n).
Lower form beyond T: c_T = Re psi(1/4+iT/2) - log pi - sum 2 Lambda(n)/sqrt(n).
Reports, for the lower form M_T: even (i) lowest two eigenvalues, even (ii) 1 + 2<a,M^-1 a>, odd (i') lowest, odd (ii')."""
import numpy as np
from scipy.special import spherical_jn, spherical_in, psi
from sympy import factorint

def Lam(n):
    f = factorint(n)
    return np.log(list(f)[0]) if len(f) == 1 else 0.0

def run(L2, T=100, extra=40):
    a = np.log(L2) / 2
    pps = [(n, Lam(n)) for n in range(2, int(np.ceil(L2))) if Lam(n) > 0 and n < L2]
    coef = sum(2 * l / np.sqrt(n) for n, l in pps)
    Psi = lambda t: psi(0.25 + 0.5j * t).real - np.log(np.pi) - sum(2 * l / np.sqrt(n) * np.cos(t * np.log(n)) for n, l in pps)
    cT = psi(0.25 + 0.5j * T).real - np.log(np.pi) - coef
    N = int(1.6 * a * T) + extra
    xg, wg = np.polynomial.legendre.leggauss(24); P = 2 * T
    e = np.linspace(0, T, P + 1)
    t = ((e[:-1, None] + e[1:, None]) / 2 + (e[1:, None] - e[:-1, None]) / 2 * xg).ravel()
    wt = ((e[1:, None] - e[:-1, None]) / 2 * wg).ravel()
    out = {}
    for par in (0, 1):
        ns = np.arange(par, N, 2)
        c = np.sqrt((2 * ns + 1) / (2 * a)) * 2 * a
        J = np.array([spherical_jn(n, a * t) for n in ns]) * c[:, None] * np.array([(-1.0) ** ((n - par) // 2) for n in ns])[:, None]
        M = cT * np.eye(len(ns)) + (J * ((Psi(t) - cT) * wt)) @ J.T / np.pi
        A = (-1.0) ** ns * np.sqrt(a) * np.sqrt((2 * ns + 1) / 2) * 2 * spherical_in(ns, a / 2)
        ev = np.linalg.eigvalsh(M)
        s = A @ np.linalg.solve(M, A)
        out[par] = (ev[0], ev[1], 1 + 2 * s, 2 * s)
    return pps, cT, out

for L2 in [3.0, 4.0, 5.0, 7.0, 8.0, 9.0]:
    pps, cT, o = run(L2)
    e0, e1, sec_e, _ = o[0]; o0, o1, _, sec_o = o[1]
    print(f"L^2 = {L2:4.1f} prime powers {[n for n, _ in pps]}: c_T = {cT:.3f} | even: lowest {e0:+.4f}, next {e1:+.3e}, "
          f"1+2<a,M^-1a> {sec_e:+.3e} | odd: lowest {o0:+.3e}, 2<a,M^-1a> {sec_o:.6f}", flush=True)
