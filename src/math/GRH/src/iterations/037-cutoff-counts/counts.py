"""Exact counts up to a cutoff N, against the one-gear-at-a-time prediction."""
from math import prod, log, exp, floor
from itertools import combinations

def primes_upto(x):
    s = bytearray([1]) * (x + 1); s[0] = s[1] = 0
    for i in range(2, int(x ** .5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [p for p in range(2, x + 1) if s[p]], s

# 1. one gear, same p, same N
worst = max(abs(sum(1 for n in range(1, N + 1) if n % p == 0) - N / p) for p in (2, 3, 5, 7) for N in range(1, 300))
print("1. #{n<=N : p|n} = floor(N/p); largest |count - N/p| over p in 2,3,5,7, N < 300:", round(worst, 3))

# 2. two gears: the four classes (both, p only, q only, neither)
p, q = 3, 5
worst2 = 0
for N in range(1, 3000):
    c = [0, 0, 0, 0]
    for n in range(1, N + 1):
        c[(n % p == 0) * 2 + (n % q == 0)] += 1
    exp_ = [N * (1 - 1/p) * (1 - 1/q), N * (1 - 1/p) / q, N / p * (1 - 1/q), N / (p * q)]
    worst2 = max(worst2, max(abs(a - b) for a, b in zip(c, exp_)))
print(f"2. gears {p},{q}: largest error over the 4 classes, N < 3000: {worst2:.3f}")

# 3. k gears: numbers up to N avoiding the first k gears (Legendre), error vs 2^k
P, sieve = primes_upto(10 ** 6)
print("3. numbers <= N with none of the first k gears: largest error over N <= 10^5, against 2^k")
for k in (2, 4, 6, 8, 10, 12):
    ps = P[:k]; dens = prod(1 - 1 / x for x in ps)
    alive = [1] * (10 ** 5 + 1); alive[0] = 0
    for x in ps:
        for m in range(x, 10 ** 5 + 1, x): alive[m] = 0
    run = worst3 = 0
    for N in range(1, 10 ** 5 + 1):
        run += alive[N]; worst3 = max(worst3, abs(run - N * dens))
    print(f"   k={k:>2} (gears up to {ps[-1]:>2}, full turn {prod(ps):>15}): largest error {worst3:7.2f}   2^k = {2 ** k}")

# 4. push the gears up to sqrt(N): the survivors are the primes, and the gear product mispredicts them
print("4. gears up to sqrt(N): survivors = 1 + primes in (sqrt N, N]; gear product predicts N·Π(1-1/p)")
for N in (10 ** 4, 10 ** 5, 10 ** 6):
    y = int(N ** .5)
    ps = [x for x in P if x <= y]
    actual = 1 + sum(1 for x in P if y < x <= N)
    predicted = N * prod(1 - 1 / x for x in ps)
    print(f"   N={N:>8}: actual {actual:>6}  gear product {predicted:9.0f}  ratio {actual / predicted:.4f}")
print("   (limit of the ratio as N grows: e^γ / 2 =", round(exp(0.5772156649) / 2, 4), ")")
