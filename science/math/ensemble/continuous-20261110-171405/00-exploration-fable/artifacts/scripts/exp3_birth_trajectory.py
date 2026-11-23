"""Exp 3: the birth dynamics is closed on the hyperbola lattice D_N = {floor(N/k)} (dimension ~2 sqrt N):
g_{S+p}(x) = g_S(x) - 2 g_S(x//p) + g_S(x//p^2), g_empty(x) = x.  Track G_y(N) and an energy
mean_{x in D_N} G_y(x)^2/x as births y proceed, to test for monotone (Lyapunov-like) behaviour. Deterministic."""
import math, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from common import *
N = 100000
spf = spf_sieve(N)
primes = [p for p in range(2, N + 1) if spf[p] == p]
D = sorted(set(N // k for k in range(1, N + 1)))
g = {x: x for x in D}; g[0] = 0
Ddesc = D[::-1]
def stats():
    en = sum(g[x] ** 2 / x for x in D) / len(D)
    top = sum(g[x] ** 2 / x for x in D if x >= math.isqrt(N)) / sum(1 for x in D if x >= math.isqrt(N))
    return g[N], g[N] / math.sqrt(N), en, top
print("N=%d dim(D_N)=%d" % (N, len(D)))
print("%8s %12s %12s %16s %18s" % ("births<=", "G_y(N)", "G/sqrtN", "mean G(x)^2/x", "same, x>=sqrtN"))
print("%8d %12d %12.4f %16.4f %18.4f" % ((1,) + stats()))
cps = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 71, 101, 211, 313, 317, 499, 997, 1999, 4999, 9973, 19997, 49999, 99991}
prevabs = abs(g[N]); ups = 0; steps = 0; maxup = 0; eprev = stats()[2]; eups = 0
for p in primes:
    p2 = p * p
    for x in Ddesc:
        if x < p: break
        g[x] = g[x] - 2 * g[x // p] + (g[x // p2] if x >= p2 else 0)
    steps += 1
    a = abs(g[N])
    if a > prevabs: ups += 1; maxup = max(maxup, a - prevabs)
    prevabs = a
    if p <= 2000 or p in cps:
        e = stats()[2]
        if e > eprev: eups += 1
        eprev = e
    if p in cps:
        print("%8d %12d %12.4f %16.4f %18.4f" % ((p,) + stats()))
# final check against Mertens
mu = [1] * (N + 1)
for n in range(2, N + 1):
    p = spf[n]; m = n // p
    mu[n] = 0 if m % p == 0 else -mu[m]
M = sum(mu[1:])
print("final G(N)=%d, Mertens M(N)=%d, equal=%s" % (g[N], M, g[N] == M))
print("births where |G_y(N)| increased: %d of %d (max increase %d)" % (ups, steps, maxup))
print("energy increases among tracked births (p<=2000 + checkpoints): %d" % eups)
