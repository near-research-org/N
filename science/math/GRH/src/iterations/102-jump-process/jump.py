"""Weil's form at the first birth as a killed jump process (084 Lemma 1), in position space.

h on I = [-a, a] (log scale). Exactly (084, Lemma 1 and the killing split):
  Q(h) = 2AB + J(h) + K(h) - C_inf ||h||^2 - sqrt2 log2 <tau h, h>,
  J(h) = int_0^{2a} w(s) int_{-a}^{a-s} (h(u+s) - h(u))^2 du ds      (jumps inside the reach)
  K(h) = int_I h^2 k_I,  k_I(u) = F(a-u) + F(a+u),  F(d) = artanh(e^{-d/2}) + arctan(e^{-d/2})   (killing)
  w(s) = e^{-s/2}/(1 - e^{-2s}),  C_inf = gamma + pi/2 + log 8pi,
  <tau h, h> = int_{-a}^{a-log2} h(v) h(v + log2) dv   (the birth's jump, only when 2a > log 2),
  A = int h e^{-u/2}, B = int h e^{u/2}  (mirror and home).
Galerkin on Legendre polynomials (even and odd sectors separately). Exploratory, double precision."""
import sys
import numpy as np
from numpy.polynomial import legendre as Lg

Cinf = np.euler_gamma + np.pi / 2 + np.log(8 * np.pi)
w = lambda s: np.exp(-s / 2) / (1 - np.exp(-2 * s))
F = lambda d: np.arctanh(np.exp(-d / 2)) + np.arctan(np.exp(-d / 2))

def forms(a, K, ns=240, nu=240):
    def P(k, u):  # orthonormal Legendre on [-a, a]
        c = np.zeros(k + 1); c[k] = 1
        return Lg.legval(u / a, c) * np.sqrt((2 * k + 1) / (2 * a))
    xu, wu = Lg.leggauss(nu)
    xs, ws = Lg.leggauss(ns)
    s = a * (xs + 1); dws = a * ws                       # s in [0, 2a]
    J = np.zeros((K, K))
    for si, wsi in zip(s, dws):
        lo, hi = -a, a - si
        u = (hi - lo) / 2 * xu + (hi + lo) / 2; du = (hi - lo) / 2 * wu
        D = np.array([P(k, u + si) - P(k, u) for k in range(K)])
        J += w(si) * wsi * (D * du) @ D.T
    u = a * xu; du = a * wu
    Pu = np.array([P(k, u) for k in range(K)])
    Kmat = (Pu * (F(a - u) + F(a + u)) * du) @ Pu.T
    G = (Pu * du) @ Pu.T
    Avec = (Pu * np.exp(-u / 2) * du).sum(1); Bvec = (Pu * np.exp(u / 2) * du).sum(1)
    T = np.zeros((K, K))
    if 2 * a > np.log(2):
        lo, hi = -a, a - np.log(2)
        v = (hi - lo) / 2 * xu + (hi + lo) / 2; dv = (hi - lo) / 2 * wu
        T = (np.array([P(k, v) for k in range(K)]) * dv) @ np.array([P(k, v + np.log(2)) for k in range(K)]).T
        T = (T + T.T) / 2
    return J, Kmat, G, Avec, Bvec, T

def mins(a, K):
    J, Km, G, A, B, T = forms(a, K)
    base = J + Km - Cinf * G
    full = base + np.outer(A, B) + np.outer(B, A) - np.sqrt(2) * np.log(2) * T
    space = base + np.outer(A, B) + np.outer(B, A)
    out = {}
    for name, M in [("full", full), ("space only", space)]:
        for par in (0, 1):
            idx = [k for k in range(K) if k % 2 == par]
            out[(name, "even" if par == 0 else "odd")] = np.linalg.eigvalsh(M[np.ix_(idx, idx)])[0]
    # V00: A = B = 0, even sector (A = B there)
    idx = [k for k in range(K) if k % 2 == 0]
    c = (A + B)[idx] / 2
    Pc = np.eye(len(idx)) - np.outer(c, c) / (c @ c)
    Mv = Pc @ full[np.ix_(idx, idx)] @ Pc
    ev = np.linalg.eigvalsh(Mv)
    out[("full", "V00 even")] = ev[np.argsort(np.abs(ev))][1] if abs(ev).min() < 1e-12 else ev[0]
    out[("full", "V00 even")] = sorted(e for e in ev if abs(e) > 1e-10)[0]
    return out

if __name__ == "__main__":
    for K in (int(x) for x in sys.argv[1:]):
        print(f"K = {K} Legendre functions")
        for L2 in [1.8, 2.0, 2.2, 2.27, 2.4, 2.6, 2.8, 2.95, 3.0]:
            a = np.log(L2) / 2
            m = mins(a, K)
            print(f"  L^2 = {L2:5.2f} (support {np.log(L2):.3f}): " + "  ".join(f"{k[0]} {k[1]}: {v:+.3e}" for k, v in m.items()), flush=True)
