"""076 records: summing the whole universe of arrows.

R1 thermal sum: weight tick n by e^(-n/T) (a temperature T) and add every arrow of the universe.
   Mellin: sum mu(n) e^(-n/T) = 1/zeta(0) + sum over zeros Gamma(rho) T^rho / zeta'(rho) + ...
   1/zeta(0) = -2. The zero waves are suppressed by Gamma(rho) (~1e-9 at the first zero).
R2 the sharp walk is the whole-universe value plus one wave per zero:
   M(x) = -2 + sum_rho x^rho/(rho zeta'(rho)) + (tiny trivial-zero terms).
R3 energy in scale-time u = log x: if every zero wave is a pure oscillation (RH), the mean of
   (M(e^u) e^(-u/2))^2 is the sum of the waves' energies, sum 1/|rho zeta'(rho)|^2 over all zeros
   (the energy law of 065: different frequencies average out).
"""
import numpy as np, mpmath as mp
mp.mp.dps = 20
X = 10**8
mu = np.ones(X+1, np.int8); isp = np.ones(X+1, bool); isp[:2] = False
for p in range(2, X+1):
    if isp[p]:
        if p*p <= X: isp[p*p::p] = False
        mu[p::p] *= -1
        if p*p <= X: mu[p*p::p*p] = 0
mu[0] = 0
del isp
K = 100
zs = [mp.zetazero(k) for k in range(1, K+1)]
c = [1/(r*mp.zeta(r, derivative=1)) for r in zs]

print("R1: thermal sum of every arrow, sum_n mu(n) e^(-n/T)")
for T in (10, 100, 10**3, 10**4, 10**5, 10**6):
    n = np.arange(1, min(X, 60*T) + 1, dtype=np.float64)
    S = float(np.sum(mu[1:len(n)+1]*np.exp(-n/T)))
    wave = 2*abs(mp.gamma(zs[0])*mp.power(T, zs[0])/mp.zeta(zs[0], derivative=1))
    print(f"    T = {T:>8}: {S:+.6f}   (1/zeta(0) = {float(1/mp.zeta(0)):+.1f}; first zero's wave {float(wave):.1e})")

M = np.cumsum(mu[1:].astype(np.int64))                       # M[x-1] = M(x)
print("\nR2: the sharp walk against -2 plus 100 zero waves")
for x in (100, 1000, 7000, 10**4, 10**5):
    rec = -2 + sum(2*mp.re(ci*mp.power(x, r)) for ci, r in zip(c, zs))
    print(f"    x = {x:>6}: M(x) = {int(M[x-1]):+5d}   -2 + waves = {float(rec):+8.2f}")

u = np.linspace(np.log(1e2), np.log(X), 200000)
xs = np.exp(u).astype(np.int64)
E = np.mean((M[xs-1]/np.exp(u/2))**2)
Ez = float(sum(2*abs(ci)**2 for ci in c))
print(f"\nR3: mean energy of the walk in scale-time, x from 1e2 to 1e8: {E:.5f}")
print(f"    sum of the first {K} zero waves' energies (both rho and its conjugate): {Ez:.5f}")
print("    mean energy over growing windows of scale-time (stays level if no wave grows):")
for top in (1e4, 1e5, 1e6, 1e7, 1e8):
    uu = np.linspace(np.log(1e2), np.log(top), 100000); xx = np.exp(uu).astype(np.int64)
    print(f"      x up to {top:.0e}: {np.mean((M[xx-1]/np.exp(uu/2))**2):.5f}")
