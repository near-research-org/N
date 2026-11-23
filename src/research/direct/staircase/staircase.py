"""The staircase of arrows around the circle, and its waves.

Arrows: the fractions a/n of a turn, 1 <= a <= n <= N, gcd(a, n) = 1  (K of them).
Staircase A(x) = number of arrows in (0, x].  Deviation from the straight line: D(x) = A(x) - K x.
"""
import math, random
from math import gcd, tau, floor, cos, sin, pi
from fractions import Fraction

def mobius_sieve(N):
    mu = [1]*(N+1); mu[0] = 0; comp = [False]*(N+1)
    for p in range(2, N+1):
        if not comp[p]:
            for m in range(p, N+1, p):
                if m > p: comp[m] = True
                mu[m] = -mu[m]
            for m in range(p*p, N+1, p*p): mu[m] = 0
    return mu
NMAX = 20000
mu = mobius_sieve(NMAX); walk = [0]*(NMAX+1)
for n in range(1, NMAX+1): walk[n] = walk[n-1] + mu[n]

def farey(N):  # ascending, from 0/1 (not an arrow) to 1/1
    a, b, c, d = 0, 1, 1, N
    yield a, b
    while c <= N:
        k = (N + b)//d
        a, b, c, d = c, d, k*c - a, k*d - b
        yield a, b

print("1. the staircase's deviation is a sum of sawtooth waves:  D(x) = - sum_m walk(N/m) * frac(m x)")
rng = random.Random(3)
for N in (50, 200):
    arrows = [Fraction(a, n) for n in range(1, N+1) for a in range(1, n+1) if gcd(a, n) == 1]
    K = len(arrows); worst = 0
    xs = [Fraction(rng.randrange(1, 10**6), 10**6) for _ in range(200)] + arrows[:200]
    for x in xs:
        D = sum(1 for r in arrows if r <= x) - K*x
        S = -sum(walk[N//m]*(m*x - floor(m*x)) for m in range(1, N+1))
        worst = max(worst, abs(D - S))
    print(f"   reach {N}: {K} arrows, {len(xs)} test points, largest difference {worst} (exact arithmetic)")

print("2. its sine waves: wave k has amplitude c_k/(pi k), c_k = sum over arrows of cos(tau k r) = sum_{d|k} d*walk(N/d)")
N = 300
arr = [a/n for n in range(1, N+1) for a in range(1, n+1) if gcd(a, n) == 1]
for k in (1, 2, 3, 4, 6, 12, 30):
    lhs = sum(cos(tau*k*r) for r in arr)
    rhs = sum(d*walk[N//d] for d in range(1, k+1) if k % d == 0)
    print(f"   reach {N}, wave {k}: total projection {lhs:+.6f}, from the walk {rhs:+d}")

print("3. size of the deviation, and the walk as its first sine wave")
print("   reach      arrows   walk   tau*int (D+1/2) sin   mean square of D+1/2   /reach   bound on |walk|   wave-1 share")
for N in (100, 300, 1000, 3000, 10000, 20000):
    K = sum(1 for _ in farey(N)) - 1
    I2 = 0.0; I1 = 0.0; j = 0; prev = 0.0
    it = farey(N); next(it)
    for a, b in it:
        r = a/b; c = j + 0.5
        u0 = c - K*prev; u1 = c - K*r
        I2 += (u0**3 - u1**3)/(3*K)
        F = lambda x: -(c - K*x)*cos(tau*x)/tau - K*sin(tau*x)/tau**2
        I1 += F(r) - F(prev)
        prev = r; j += 1
    print(f"   {N:6d} {K:10d} {walk[N]:6d} {tau*I1:18.6f} {I2:22.4f} {I2/N:8.4f} {tau/math.sqrt(2)*math.sqrt(I2):14.2f} {walk[N]**2/(2*pi*pi*I2):12.4f}")

print("4. cross-check of the mean square by Franel's sum (1/12) sum_{a,b} walk(N/a) walk(N/b) gcd(a,b)^2/(a b)")
for N in (100, 300):
    F = sum(walk[N//a]*walk[N//b]*gcd(a, b)**2/(a*b) for a in range(1, N+1) for b in range(1, N+1))/12
    print(f"   reach {N}: {F:.4f}")
