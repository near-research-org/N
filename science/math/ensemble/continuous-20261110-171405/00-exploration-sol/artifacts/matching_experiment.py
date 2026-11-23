"""Finite sign-reversing prime-toggle matching; deterministic, stdlib only.
Run: python3 matching_experiment.py > matching-output.json
"""
import json
import math
import signal
import time

signal.alarm(55)
started = time.monotonic()
rows = []
for limit in [32, 128, 512, 2048, 8192, 32768]:
    mu = [1] * (limit+1)
    sieve = bytearray(b"\x01") * (limit+1)
    sieve[:2] = b"\x00\x00"
    primes = []
    for p in range(2, limit+1):
        if not sieve[p]:
            continue
        primes.append(p)
        for n in range(p, limit+1, p):
            mu[n] *= -1
        for n in range(p*p, limit+1, p*p):
            mu[n] = 0
        for n in range(p*p, limit+1, p):
            sieve[n] = 0
    unmatched = bytearray(int(mu[n] != 0) for n in range(limit+1))
    unmatched[0] = 0
    pairs = 0
    for p in primes:
        for m in range(1, limit//p+1):
            if m % p and unmatched[m] and unmatched[p*m]:
                assert mu[m] == -mu[p*m]
                unmatched[m] = unmatched[p*m] = 0
                pairs += 1
    critical = [n for n in range(1, limit+1) if unmatched[n]]
    positive = sum(mu[n] == 1 for n in critical)
    negative = sum(mu[n] == -1 for n in critical)
    mertens = sum(mu[1:])
    assert positive-negative == mertens
    assert len(critical)+2*pairs == sum(v != 0 for v in mu[1:])
    # Check maximality among allowed prime-toggle edges.
    assert all(not (unmatched[m] and unmatched[p*m])
               for p in primes for m in range(1, limit//p+1) if m % p)
    assert critical == [n for n in range(limit//2+1, limit+1)
                        if n % 2 and mu[n] != 0]
    leaf_bound = max(0, sum(p > limit//2 for p in primes)-1)
    assert negative >= leaf_bound
    rows.append({"N": limit, "M": mertens, "unmatched": len(critical),
                 "positive": positive, "negative": negative, "pairs": pairs,
                 "unmatched_negative_leaf_lower_bound": leaf_bound,
                 "unmatched_over_sqrt_N": len(critical)/math.sqrt(limit),
                 "unmatched_first_20": critical[:20]})
print(json.dumps({"seed": None, "order": "primes increasing, m increasing",
                  "rows": rows, "elapsed_seconds": time.monotonic()-started}, indent=2))
