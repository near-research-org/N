"""Test: is the product (all lifts multiplied) built from the spin force?
Candidate, exact:  product(N) = prod over ticks m <= N of  m ^ force(N // m),
where force(k) is the sum of the spins up to k. Checked in exact integers."""
from math import gcd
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
NMAX = 3000; mu = mobius_sieve(NMAX); force = [0]*(NMAX+1)
for n in range(1, NMAX+1): force[n] = force[n-1] + mu[n]
bad = 0; lcm = 1
for N in range(1, NMAX+1):
    lcm = lcm*N//gcd(lcm, N)
    if N <= 400 or N % 100 == 0:
        num = den = 1
        for m in range(1, N+1):
            k = force[N//m]
            if k > 0: num *= m**k
            elif k < 0: den *= m**(-k)
        if Fraction(num, den) != lcm: bad += 1
    if N in (4, 10, 30): 
        parts = [f"{m}^{force[N//m]}" for m in range(2, N+1) if force[N//m]]
        print(f"N = {N}: product = {lcm} = " + " * ".join(parts))
print(f"exact check for N = 1..400 and every 100th N up to {NMAX}: mismatches = {bad}")
