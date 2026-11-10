"""Deterministic, stdlib-only checks for the FTN translation ensemble.

Run: python3 experiment.py > experiment-output.json
No random seed: every calculation is deterministic. No accepted theory is touched.
"""
import json
import math
import signal
import time
from fractions import Fraction

signal.alarm(55)
started = time.monotonic()


def primes_to(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p:n + 1:p] = b"\x00" * ((n - p * p) // p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def arrow(p, n):
    return 0 if n % (p * p) == 0 else (-1 if n % p == 0 else 1)


def local_correlation(p, h):
    return (Fraction(1) - Fraction(4, p) + Fraction(2, p*p)
            + (Fraction(4, p) - Fraction(4, p*p)) * (h % p == 0)
            + Fraction(h % (p*p) == 0, p*p))


checks = 0
for p in [2, 3, 5, 7, 11]:
    for h in range(p*p):
        direct = Fraction(sum(arrow(p, n) * arrow(p, n+h)
                              for n in range(p*p)), p*p)
        assert direct == local_correlation(p, h)
        checks += 1

# Full-period exact check, including wraparound, for Q=(2*3*5)^2=900.
small_primes = [2, 3, 5]
period = math.prod(p*p for p in small_primes)
values = [math.prod(arrow(p, n) for p in small_primes)
          for n in range(period)]
mean = math.prod((Fraction(p-1, p))**2 for p in small_primes)
exact_windows = []
for hlen in [1, 16, 64]:
    sums = [sum(values[(t+n) % period] for n in range(1, hlen+1))
            for t in range(period)]
    direct = sum((Fraction(s) - hlen*mean)**2 for s in sums) / period
    formula = hlen * math.prod(local_correlation(p, 0) for p in small_primes)
    formula += 2*sum((hlen-h) * math.prod(local_correlation(p, h)
                                        for p in small_primes)
                     for h in range(1, hlen))
    formula -= hlen*hlen*mean*mean
    assert direct == formula
    exact_windows.append({"H": hlen, "variance": str(direct)})

cutoffs = [7, 31, 127, 509, 2053, 8191, 32749]
lengths = [32, 128, 512, 2048]
all_primes = primes_to(max(cutoffs))
rows = []
for y in cutoffs:
    ps = [p for p in all_primes if p <= y]
    mean_float = math.prod((1 - 1/p)**2 for p in ps)
    c = [1.0] * max(lengths)
    for p in ps:
        base = 1 - 4/p + 2/(p*p)
        bump = 4/p - 4/(p*p)
        for h in range(max(lengths)):
            c[h] *= base + bump*(h % p == 0) + (h % (p*p) == 0)/(p*p)
    origin = [1] * (max(lengths)+1)
    for p in ps:
        for n in range(p, len(origin), p):
            origin[n] *= -1
        for n in range(p*p, len(origin), p*p):
            origin[n] = 0
    for hlen in lengths:
        variance = (hlen*c[0] + 2*math.fsum((hlen-h)*c[h]
                                           for h in range(1, hlen))
                    - (hlen*mean_float)**2)
        assert variance >= 0
        rows.append({"y": y, "prime_count": len(ps), "H": hlen,
                     "G_origin": sum(origin[1:hlen+1]),
                     "ensemble_mean": hlen*mean_float,
                     "variance_over_H": variance/hlen,
                     "origin_centered_in_sd":
                         (sum(origin[1:hlen+1])-hlen*mean_float)/math.sqrt(variance)})

# Demonstrate the generic transfer obstruction using ONLY primes above H.
hlen = 128
tail_ps = [p for p in all_primes if p > hlen]
tail_mean = math.prod((1 - 1/p)**2 for p in tail_ps)
tail_c0 = math.prod(1 - 1/(p*p) for p in tail_ps)
# Since 0<h<H<p, every off-diagonal local factor is the same base.
tail_off = math.prod(1 - 4/p + 2/(p*p) for p in tail_ps)
tail_var = hlen*tail_c0 + hlen*(hlen-1)*tail_off - (hlen*tail_mean)**2
tail_example = {"H": hlen, "prime_lower_exclusive": hlen,
                "prime_upper": max(cutoffs), "prime_count": len(tail_ps),
                "G_origin_exact": hlen, "ensemble_mean": hlen*tail_mean,
                "variance_over_H": tail_var/hlen,
                "status": "arbitrary finite prime set, not actual FTN births"}

print(json.dumps({"arithmetic": "Fraction for exhaustive checks; binary64 for table",
                  "seed": None, "local_exact_checks": checks,
                  "full_period": period, "exact_windows": exact_windows,
                  "rows": rows, "tail_example": tail_example,
                  "elapsed_seconds": time.monotonic()-started}, indent=2))
