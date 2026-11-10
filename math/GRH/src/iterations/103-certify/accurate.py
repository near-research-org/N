"""High-accuracy matrices for the first birth's jump-process form (102), for certification.

Same form as 102/jump.py. Changes: the killing integral (log singularities at both ends of the reach)
uses tanh-sinh quadrature; Gram, birth overlap and the u-integrals of jumps are exact Gauss rules for
polynomials; the s-integral of jumps (analytic on [0, 2a]) uses Gauss-Legendre with many nodes; home
and mirror use the exact modified spherical Bessel formula. Bases up to K = 80."""
import sys
import numpy as np
from numpy.polynomial import legendre as Lg
from scipy.special import spherical_in

Cinf = np.euler_gamma + np.pi / 2 + np.log(8 * np.pi)
w = lambda s: np.exp(-s / 2) / (-np.expm1(-2 * s))
F = lambda d: 0.5 * np.log((1 + np.exp(-d / 2)) / (-np.expm1(-d / 2))) + np.arctan(np.exp(-d / 2))  # artanh without cancellation

def legP(K, x):
    """Orthonormal Legendre on [-1,1] (times 1/sqrt(a) later), rows k = 0..K-1, by recurrence."""
    P = np.zeros((K, len(x))); P[0] = 1
    if K > 1: P[1] = x
    for k in range(2, K): P[k] = ((2 * k - 1) * x * P[k - 1] - (k - 1) * P[k - 2]) / k
    return P * np.sqrt((2 * np.arange(K) + 1) / 2)[:, None]

def tanh_sinh(n, h):
    """Nodes x, weights, and the exact distances 1 - x and 1 + x (no cancellation near the ends)."""
    k = np.arange(-n, n + 1) * h
    y = np.pi / 2 * np.sinh(k)
    x = np.tanh(y)
    one_minus = 2 / (1 + np.exp(2 * y))       # 1 - tanh(y)
    one_plus = 2 / (1 + np.exp(-2 * y))       # 1 + tanh(y)
    wt = h * np.pi / 2 * np.cosh(k) / np.cosh(y) ** 2
    m = (one_minus > 0) & (one_plus > 0) & (wt > 0)
    return x[m], wt[m], one_minus[m], one_plus[m]

def matrices(a, K, ns=400, nts=(120, 1 / 24)):
    s_ = 1 / np.sqrt(a)
    xg, wg = Lg.leggauss(K + 8)                       # exact for degree <= 2K+15 polynomials
    G = np.eye(K)
    # jumps inside the reach: J_mn = int_0^{2a} w(s) int_{-a}^{a-s} D_m D_n du ds
    xs, ws = Lg.leggauss(ns); s = a * (xs + 1); dws = a * ws
    J = np.zeros((K, K))
    for si, wsi in zip(s, dws):
        u = (2 * a - si) / 2 * xg + (-si) / 2; du = (2 * a - si) / 2 * wg
        D = (legP(K, (u + si) / a) - legP(K, u / a)) * s_
        J += w(si) * wsi * (D * du) @ D.T
    # killing: tanh-sinh for the log singularities at u = -a and u = a
    xt, wt, om, op = tanh_sinh(*nts); du = a * wt
    Pu = legP(K, xt) * s_
    Km = (Pu * (F(a * om) + F(a * op)) * du) @ Pu.T
    # birth overlap <tau h, h> = int_{-a}^{a-log2} h(v) h(v+log2) dv (polynomials: exact Gauss)
    T = np.zeros((K, K))
    if 2 * a > np.log(2):
        lo, hi = -a, a - np.log(2)
        v = (hi - lo) / 2 * xg + (hi + lo) / 2; dv = (hi - lo) / 2 * wg
        T = (legP(K, v / a) * s_ * dv) @ (legP(K, (v + np.log(2)) / a) * s_).T
        T = (T + T.T) / 2
    # home B = int h e^{u/2} = sqrt(a) sqrt((2k+1)/2) * 2 i_k(a/2); mirror A = (-1)^k B
    k = np.arange(K)
    B = np.sqrt(a) * np.sqrt((2 * k + 1) / 2) * 2 * spherical_in(k, a / 2)
    A = (-1.0) ** k * B
    return G, J, Km, T, A, B

def analyse(L2, K, **kw):
    a = np.log(L2) / 2
    G, J, Km, T, A, B = matrices(a, K, **kw)
    idx = [k for k in range(K) if k % 2 == 0]
    M = (J + Km - Cinf * G - np.sqrt(2) * np.log(2) * T)[np.ix_(idx, idx)]
    av = A[idx]
    ev = np.linalg.eigvalsh(M)
    sec = 2 * av @ np.linalg.solve(M, av)
    full = np.linalg.eigvalsh(M + 2 * np.outer(av, av))[0]
    return ev[0], ev[1], sec, full

if __name__ == "__main__":
    for L2 in [2.27, 2.6, 3.0]:
        for K in [32, 48, 64, 80]:
            l0, l1, sec, full = analyse(L2, K)
            print(f"L^2 {L2}: K={K:3d}  M lowest {l0:+.10f}  gap (i) {l1:+.10e}  (ii) 2aM^-1a+1 = {sec + 1:+.6e}  "
                  f"full min {full:+.6e}", flush=True)
        l0, l1, sec, full = analyse(L2, 64, ns=800, nts=(240, 1 / 48))
        print(f"L^2 {L2}: K= 64 refined quadrature: gap (i) {l1:+.10e}  (ii) {sec + 1:+.6e}  full min {full:+.6e}", flush=True)
