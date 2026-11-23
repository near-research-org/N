"""Exact Gram matrices of the Nyman-Beurling system at an arbitrary abscissa, and the
'reflected' criterion below the critical line.

Hilbert space H_sigma = L^2((0,inf), x^{-1-2 sigma} dx), 0 < sigma < 1, s := 2 sigma.
Vectors r_n(x) = {x/n};  target chi'(x) = 1_{x>=1}.

Closed forms used (derived in the route text by Mellin continuation; checked here against
direct cell-by-cell integration):
  <chi',chi'>  = 1/s
  <chi',r_n>   = -1/(n(1-s)) - n^{-s} zeta(s)/s          (s != 1);   (log n + 1 - gamma)/n at s = 1
  for coprime m,n:
  <r_m,r_n>    = -(m^{1-s}/n + n^{1-s}/m) zeta(s-1)/(s(s-1))
                 - (mn)^{-s} [ T_n(m) + T_m(n) + zeta(s) ] / s ,
                 T_k(h) = sum_{r=1}^{k-1} {r h/k} zeta(s, r/k)          (Hurwitz zeta)
  at s = 1:    = (log 2pi/2)(1/m+1/n) + log m/(2m) + log n/(2n) + [P_n(m)+P_m(n)-gamma]/(mn),
                 P_k(h) = sum_{r=1}^{k-1} {r h/k} digamma(r/k)          (equivalent to Vasyunin's formula)
  <r_{dm},r_{dn}> = d^{-s} <r_m,r_n>.

d_N^2 (constrained: sum a_n/n = 0, i.e. functions supported on [1,inf)) is compared with
  c*(sigma) = (1 - (xi(2 sigma)/xi(0))^2) / (2 sigma)            for sigma < 1/2,
the value of the Beurling (real-dilate) distance if zeta has no zero with real part < sigma
(equivalently none with real part > 1 - sigma).  In general the distance is
  (1 - prod_{Re rho > sigma} |1 - 2 sigma/rho|^2)/(2 sigma)  >=  c*(sigma).
"""
import sys
import math
import time

import numpy as np
import mpmath as mp
from scipy.special import digamma

B2K = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510]


def hurwitz(s, a, J=24):
    """Hurwitz zeta(s, a) for real s != 1 and array a in (0, 1], Euler-Maclaurin."""
    a = np.asarray(a, dtype=np.float64)
    tot = np.zeros_like(a)
    for j in range(J):
        tot += (j + a) ** (-s)
    y = J + a
    tot += y ** (1 - s) / (s - 1) + 0.5 * y ** (-s)
    poch = s            # s(s+1)...(s+2k-2)
    fact = 2.0          # (2k)!
    for k in range(1, len(B2K) + 1):
        tot += B2K[k - 1] / fact * poch * y ** (-s - 2 * k + 1)
        poch *= (s + 2 * k - 1) * (s + 2 * k)
        fact *= (2 * k + 1) * (2 * k + 2)
    return tot


def T_tables(N, s):
    """T[k][h] for 1 <= k <= N, 0 <= h < k."""
    out = [None, np.zeros(1)]
    for k in range(2, N + 1):
        r = np.arange(1, k)
        z = digamma(r / k) if abs(s - 1) < 1e-12 else hurwitz(s, r / k)
        h = np.arange(k)
        fr = (np.outer(h, r) % k) / k        # {r h / k}
        out.append(fr @ z)
    return out


def gram(N, sigma):
    s = 2 * sigma
    T = T_tables(N, s)
    G = np.zeros((N, N))
    one = abs(s - 1) < 1e-12
    if not one:
        z_s = float(mp.zeta(s))
        z_sm1 = float(mp.zeta(s - 1))
    for m in range(1, N + 1):
        for n in range(m, N + 1):
            d = math.gcd(m, n)
            a, b = m // d, n // d
            if one:
                val = (math.log(2 * math.pi) / 2) * (1 / a + 1 / b) + math.log(a) / (2 * a) + math.log(b) / (2 * b) \
                    + (T[b][a % b] + T[a][b % a] - float(mp.euler)) / (a * b)
            else:
                val = -(a ** (1 - s) / b + b ** (1 - s) / a) * z_sm1 / (s * (s - 1)) \
                    - (a * b) ** (-s) * (T[b][a % b] + T[a][b % a] + z_s) / s
            val *= d ** (-s)
            G[m - 1, n - 1] = G[n - 1, m - 1] = val
    n = np.arange(1, N + 1, dtype=np.float64)
    if one:
        bvec = (np.log(n) + 1 - float(mp.euler)) / n
        chi2 = 1.0
    else:
        bvec = -1 / (n * (1 - s)) - n ** (-s) * z_s / s
        chi2 = 1 / s
    return G, bvec, chi2


def direct_gram_entry(m, n, sigma, X=4 * 10 ** 6):
    """int_0^inf {x/m}{x/n} x^{-1-2 sigma} dx by exact integration on unit cells + mean tail."""
    s = 2 * sigma
    k = np.arange(1, X, dtype=np.float64)
    l1p = np.log1p(1 / k)

    def w(a):
        return l1p.copy() if abs(a) < 1e-14 else k ** a * np.expm1(a * l1p) / a
    w0, w1, w2 = w(-s), w(1 - s), w(2 - s)
    ki = np.arange(1, X, dtype=np.int64)
    p = (ki // m).astype(np.float64)
    q = (ki // n).astype(np.float64)
    val = np.sum(w2 / (m * n) - w1 * (q / m + p / n) + w0 * p * q)
    val += 1 / ((2 - s) * m * n)                         # cell [0,1)
    g = math.gcd(m, n)
    mean = 0.25 + g * g / (12 * m * n)
    val += mean * X ** (-s) / s                          # tail by the period mean
    return float(val)


def direct_b_entry(n, sigma, X=4 * 10 ** 6):
    s = 2 * sigma
    k = np.arange(1, X, dtype=np.float64)
    l1p = np.log1p(1 / k)

    def w(a):
        return l1p.copy() if abs(a) < 1e-14 else k ** a * np.expm1(a * l1p) / a
    ki = np.arange(1, X, dtype=np.int64)
    p = (ki // n).astype(np.float64)
    return float(np.sum(w(1 - s) / n - w(-s) * p) + 0.5 * X ** (-s) / s)


def xi(s):
    s = mp.mpf(s)
    if s == 0 or s == 1:
        return mp.mpf(1) / 2          # xi(0) = xi(1) = 1/2
    return mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def c_star(sigma):
    return float((1 - (xi(2 * sigma) / xi(0)) ** 2) / (2 * sigma))


def distances(G, bvec, chi2):
    N = len(bvec)
    c = 1 / np.arange(1, N + 1, dtype=np.float64)
    sol = np.linalg.solve(G, np.column_stack([bvec, c]))
    gb, gc = sol[:, 0], sol[:, 1]
    unc = chi2 - bvec @ gb
    con = unc + (c @ gb) ** 2 / (c @ gc)
    a_con = -(gb - (c @ gb) / (c @ gc) * gc)
    return unc, con, a_con


if __name__ == "__main__":
    mp.mp.dps = 30
    # 1. Hurwitz implementation vs mpmath
    worst = 0.0
    for s in (0.2, 1 / 3, 0.5, 0.8, 1.2, 5 / 3, 1.75):
        for a in (1 / 7, 0.5, 13 / 17, 1.0):
            worst = max(worst, abs(hurwitz(s, np.array([a]))[0] - float(mp.zeta(s, a))) / abs(float(mp.zeta(s, a))))
    print(f"Hurwitz Euler-Maclaurin vs mpmath: max rel. error = {worst:.2e}")

    # 2. closed-form Gram entries vs direct integration
    print("closed form vs direct integration of <r_m,r_n>_sigma and <chi',r_n>_sigma:")
    for sigma in (0.25, 0.5, 0.75, 5 / 6):
        G, bvec, chi2 = gram(12, sigma)
        errs = []
        for (m, n) in ((1, 1), (1, 2), (2, 3), (3, 7), (4, 6), (5, 12), (9, 12), (11, 11)):
            errs.append(abs(G[m - 1, n - 1] - direct_gram_entry(m, n, sigma)))
        eb = max(abs(bvec[n - 1] - direct_b_entry(n, sigma)) for n in (1, 2, 5, 12))
        print(f"  sigma={sigma:.4f}: max |closed - direct| Gram = {max(errs):.2e},  b = {eb:.2e}   "
              f"(G11 = {G[0,0]:.10f})")
    print(f"  reference: <r_1,r_1> at sigma=1/2 is log(2 pi) - gamma = {math.log(2*math.pi) - float(mp.euler):.10f}")

    # 3. distances
    Ns = [25, 50, 100, 200, 400]
    Nmax = max(Ns)
    print("\nconstrained distance d_N^2 (sum a_n/n = 0), integer dilates n <= N:")
    for sigma in (0.05, 0.1, 1 / 6, 0.25, 0.4, 0.5, 0.6, 0.7, 5 / 6, 0.875):
        t0 = time.time()
        G, bvec, chi2 = gram(Nmax, sigma)
        line = []
        conds = []
        for N in Ns:
            unc, con, a_con = distances(G[:N, :N], bvec[:N], chi2)
            line.append((unc, con))
            conds.append(np.linalg.cond(G[:N, :N]))
        target = c_star(sigma) if sigma < 0.5 else 0.0
        print(f"  sigma={sigma:.4f}  c*(sigma)={target:.6f}  (1/(2 sigma)={chi2:.4f})  cond(G_{Nmax})={conds[-1]:.1e}  [{time.time()-t0:.0f}s]")
        print("     N:        " + "  ".join(f"{N:>10d}" for N in Ns))
        print("     d_con^2:  " + "  ".join(f"{v[1]:>10.6f}" for v in line))
        print("     d_unc^2:  " + "  ".join(f"{v[0]:>10.6f}" for v in line))
        if sigma < 0.5:
            print("     d_con^2 - c*: " + "  ".join(f"{v[1]-target:>10.2e}" for v in line))
        else:
            print("     d_con^2 * N^(2s-1): " + "  ".join(f"{v[1]*N**(2*sigma-1):>10.5f}" for v, N in zip(line, Ns))
                  + ("   d^2*log N: " + "  ".join(f"{v[1]*math.log(N):.5f}" for v, N in zip(line, Ns)) if sigma == 0.5 else ""))
    print(f"\nBaez-Duarte/Burnol constant 2 + gamma - log(4 pi) = {2 + float(mp.euler) - math.log(4*math.pi):.7f}"
          f"  (= limit of c*(sigma) as sigma -> 0+)")
