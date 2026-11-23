"""BSD one gear at a time: the product over prime rings τp of (points on τp) / p.

Curves y² + y = x³ + a2·x² + a4·x + a6 (classic Cremona examples):
  11a  rank 0,  37a  rank 1,  389a rank 2,  5077a rank 3.
On ring p (odd, good reduction), points = p + 1 + Σ_x legendre(4f(x) + 1).
"""
import math, sys

CURVES = {"11a (rank 0)": (-1, -10, -20, 11), "37a (rank 1)": (0, -1, 0, 37),
          "389a (rank 2)": (1, -2, 0, 389), "5077a (rank 3)": (0, -7, 6, 5077)}
X = int(sys.argv[1]) if len(sys.argv) > 1 else 20000

sieve = bytearray([1]) * (X + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(X ** .5) + 1):
    if sieve[i]: sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
primes = [p for p in range(3, X + 1) if sieve[p]]

checkpoints = [1000, 3000, 10000, 20000, 50000]
for name, (a2, a4, a6, cond) in CURVES.items():
    logprod, row = 0.0, []
    for p in primes:
        if cond % p == 0: continue
        sq = bytearray(p)
        for y in range(p): sq[y * y % p] = 1
        s = 0
        for x in range(p):
            v = (4 * (x * x * x + a2 * x * x + a4 * x + a6) + 1) % p
            s += 0 if v == 0 else (1 if sq[v] else -1)
        logprod += math.log((p + 1 + s) / p)
        if p in checkpoints or (checkpoints and p > checkpoints[0] and not row or False):
            pass
        for c in checkpoints:
            if p <= c < (primes[primes.index(p) + 1] if primes.index(p) + 1 < len(primes) else X + 1):
                row.append((c, logprod / math.log(math.log(c))))
    print(f"{name:15} " + "  ".join(f"x={c}: slope {s:5.2f}" for c, s in row))
