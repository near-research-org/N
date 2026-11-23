"""Exact finite-level counts for the two-time square (099). Not numerics: integer counts.

Level M of time: the clocks of M, states Z/M. Growing by lam acts by x -> lam*x.
(a) points: states of Z/M.             Gamma_lam . Delta = #{x : lam x = x}       = gcd(lam-1, M)
(b) points: states up to growing by    classes = divisors d of M (x ~ u x, u a unit mod M);
    fractions (units mod M).           Gamma_lam . Delta = #{d | M : gcd(lam d, M) = d}
Compare with Weil's intersection number Lambda(lam) = log p if lam = p^k, else 0.
"""
from math import gcd, log

def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def Lam(n):
    f = factor(n)
    return log(next(iter(f))) if len(f) == 1 else 0.0

def divisors(M):
    ds = [1]
    for p, e in factor(M).items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return ds

def fix_states(lam, M): return sum(1 for x in range(M) if (lam * x - x) % M == 0)
def fix_classes(lam, M): return sum(1 for d in divisors(M) if gcd(lam * d, M) == d)

levels = [2*3*5*7, 2**3*3**2*5*7, 2**4*3**3*5**2*7*11]
print("lam  Lambda   (a) states fixed at each level      (b) classes fixed at each level")
for lam in range(2, 13):
    a = [fix_states(lam, M) for M in levels]
    b = [fix_classes(lam, M) for M in levels]
    assert a == [gcd(lam - 1, M) for M in levels]
    print(f"{lam:>3}  {Lam(lam):6.3f}   {str(a):<34} {b}")
