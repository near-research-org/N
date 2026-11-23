"""071 records: finite turned trains against zeta on a disc.

A finite turned train: prime centers p <= P, each given a turn theta_p; merging adds turns.
Its state on a disc is F(s) = prod_{p<=P} (1 - e^{i theta_p} p^{-s})^{-1}  (never zero).
Fit the turns so F matches zeta on the disc's boundary circle (largest error is on the boundary).

Rouche: if |F - zeta| < |zeta| on the circle, F and zeta have the same number of zeros inside.
F has none, so on a disc holding a zero of zeta the error can never drop below min|zeta| on the circle.
On a zero-free disc nothing stops it (Bagchi/Voronin: the error can be made as small as wanted).
RH  <=>  every disc in 1/2 < Re s < 1 is of the second kind.
"""
import numpy as np, mpmath as mp
from scipy.optimize import least_squares
mp.mp.dps = 20

def primes_upto(P):
    s = np.ones(P+1, bool); s[:2] = False
    for i in range(2, int(P**.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

def fit(center, rad, P, M=40, starts=4, seed=0):
    ang = 2*np.pi*np.arange(M)/M
    S = center + rad*np.exp(1j*ang)
    Z = np.array([complex(mp.zeta(complex(s))) for s in S])
    ps = primes_upto(P).astype(float)
    W = np.exp(-np.outer(np.log(ps), S))                     # p^{-s}, shape (primes, M)
    def F(th):
        return np.exp(-np.sum(np.log(1 - np.exp(1j*th)[:, None]*W), axis=0))
    def res(th):
        r = (F(th) - Z)/np.abs(Z).max(); return np.concatenate([r.real, r.imag])
    rng = np.random.default_rng(seed); best = None
    for k in range(starts):
        # start from a time turn theta_p = -tau log p, tau random: a point the time line passes
        tau = rng.uniform(0, 5000); th0 = (-tau*np.log(ps)) % (2*np.pi)
        sol = least_squares(res, th0, method="lm" if len(ps) <= 2*M else "trf", max_nfev=4000)
        err = np.abs(F(sol.x) - Z).max()
        if best is None or err < best: best, best_th = err, sol.x % (2*np.pi)
    fit.turns = best_th
    return best, np.abs(Z).min(), np.abs(Z).max()

if __name__ == "__main__":
    rho1 = 0.5 + 14.134725141734693j
    discs = [("zero-free, right of 1/2   (0.75 + 50i, r 0.05)", 0.75 + 50j, 0.05),
             ("holds the zero 1/2 + 14.1347i (r 0.05)      ", rho1, 0.05)]
    for name, c, r in discs:
        print(name)
        for P in (30, 100, 300, 1000):
            err, zmin, zmax = fit(c, r, P)
            print(f"    primes <= {P:4d}: best largest error {err:.2e}   (Rouche floor min|zeta| on circle {zmin:.2e}; max {zmax:.2e})")
