"""Deterministic bounded remainder experiment; Python standard library only."""
import json
import math
import resource
import time

LIMIT_NOTES = []
try:
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
except (ValueError, OSError) as exc:
    LIMIT_NOTES.append('RLIMIT_AS unavailable: '+str(exc))
resource.setrlimit(resource.RLIMIT_CPU, (50, 50))
START = time.monotonic()
FIT_K = 10000
CERT_K = 100000
SCALE = 10**6
Q = 10**18


def solve(a, b):
    a = [row[:] + [v] for row, v in zip(a, b)]
    for j in range(len(b)):
        pivot = max(range(j, len(b)), key=lambda i: abs(a[i][j]))
        a[j], a[pivot] = a[pivot], a[j]
        assert abs(a[j][j]) > 1e-14
        d = a[j][j]
        a[j] = [v / d for v in a[j]]
        for i in range(len(b)):
            if i != j:
                d = a[i][j]
                a[i] = [u - d*v for u, v in zip(a[i], a[j])]
    return [row[-1] for row in a]


def run(nmax):
    ns = list(range(2, nmax+1))
    size = len(ns)
    gram = [[0.0]*size for _ in ns]
    rhs = [0.0]*size
    for k in range(1, FIT_K+1):
        h = [(k % n)/n for n in ns]
        w = 1/(k*(k+1))
        for i in range(size):
            rhs[i] += w*h[i]
            for j in range(i+1):
                gram[i][j] += w*h[i]*h[j]
    for i in range(size):
        for j in range(i):
            gram[j][i] = gram[i][j]
    coeff = [round(SCALE*v) for v in solve(gram, rhs)]
    common = math.lcm(*ns)*SCALE
    multipliers = [c*(common//(SCALE*n)) for c, n in zip(coeff, ns)]
    upper_units = 0
    partial_float = 0.0
    for k in range(1, CERT_K+1):
        r = common - sum(m*(k % n) for m, n in zip(multipliers, ns))
        numerator = r*r*Q
        denominator = common*common*k*(k+1)
        upper_units += (numerator+denominator-1)//denominator
        partial_float += (r/common)**2/(k*(k+1))
    # |1 - sum a_n h_n| <= 1 + sum |a_n|, since 0 <= h_n < 1.
    tail_num = (SCALE+sum(abs(c) for c in coeff))**2
    tail_den = SCALE*SCALE*(CERT_K+1)
    bound_num = upper_units*tail_den + tail_num*Q
    bound_den = Q*tail_den
    return dict(nmax=nmax, coefficient_numerators=coeff,
                coefficient_denominator=SCALE,
                partial_energy_float=partial_float,
                partial_energy_upper_numerator=upper_units,
                partial_energy_upper_denominator=Q,
                tail_energy_upper=tail_num/tail_den,
                certified_energy_upper_numerator=bound_num,
                certified_energy_upper_denominator=bound_den,
                certified_energy_upper_float=bound_num/bound_den)


def moebius(n):
    sign = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


# Exact checks of the arithmetic identity supporting the proposed baseline.
from fractions import Fraction
checks = 0
for nmax in range(2, 41):
    mu = [0]+[moebius(n) for n in range(1, nmax+1)]
    A = sum((Fraction(mu[n], n) for n in range(1, nmax+1)), Fraction(0))
    for k in range(1, nmax+1):
        residual = 1 + sum((mu[n]*Fraction(k % n, n)
                            for n in range(2, nmax+1)), Fraction(0))
        assert residual == k*A
        checks += 1

result = dict(seed=None, randomness="none", fit_k=FIT_K, certificate_k=CERT_K,
              exact_baseline_checks=checks, rows=[run(n) for n in (4, 8, 16, 24)])
def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n)+1))
result['prime_leaf_obstruction'] = [
    dict(X=X, prime_leaves=sum(prime(n) for n in range(X//2+1, X+1)))
    for X in (100, 1000, 10000)]
arrows = [0]+[1]*100
energy_counterexample = None
for p in (2, 3, 5, 7, 11):
    old = list(arrows)
    for n in range(1, 101):
        arrows[n] *= 0 if n % (p*p) == 0 else (-1 if n % p == 0 else 1)
    before = after = 0
    for n in range(1, 101):
        before += old[n]
        after += arrows[n]
        if after*after > before*before and energy_counterexample is None:
            energy_counterexample = dict(new_prime=p, reach=n, before=before, after=after)
result['pointwise_birth_energy_increase'] = energy_counterexample
result['elapsed_seconds'] = time.monotonic()-START
result['resource_limit_notes'] = LIMIT_NOTES
result['max_rss_platform_units'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
with open('results.json', 'w') as f:
    json.dump(result, f, indent=2)
print(json.dumps(result, indent=2))
