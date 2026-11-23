"""Two orders on the same flowers (066): how many 𝒩 they use, and their place on the chain.

size(n) = number of 𝒩 in n's flower.  From the shape: size(mn) = size(m) + size(n) − 1 and
size(p_k) = 1 + size(k), so t = size − 1 is completely additive with t(p_k) = 1 + t(k).
arrow(n) = (−1)^(things around the center) = λ(n).

1. flowers per size: rooted trees (1, 1, 2, 4, 9, 20, 48, …).
2. arrow sum per size, exactly: x·Π_m (1 + x^m)^(−a_m)  (each petal type m, with sign per copy).
3. the chain order against the size order: where each size class sits on the chain.
"""
import numpy as np
from math import comb, log

K = 26
# a[m] = number of rooted trees with m nodes (Euler transform recurrence)
a = [0, 1]
for n in range(1, K):
    s = 0
    for k in range(1, n + 1):
        d_sum = sum(d * a[d] for d in range(1, k + 1) if k % d == 0)
        s += d_sum * a[n - k + 1]
    a.append(s // n)
# signed: S(x) = x · Π_m (1 + x^m)^(−a_m), truncated
poly = np.zeros(K + 1, dtype=object); poly[0] = 1
for m in range(1, K):
    # multiply by (1 + x^m)^(−a_m) = Σ_j C(a_m + j − 1, j) (−x^m)^j
    f = np.zeros(K + 1, dtype=object)
    for j in range(0, K // m + 1):
        f[m * j] = comb(a[m] + j - 1, j) * (-1) ** j
    poly = np.array([sum(poly[i] * f[n - i] for i in range(n + 1)) for n in range(K + 1)], dtype=object)
signed = [0] + list(poly[:K])          # coefficient of x^k in x·Π…
print("size k | flowers | arrow sum | running arrow walk (in size order)")
run = 0
for k in range(1, K):
    run += signed[k]
    print(f"{k:>6} | {a[k]:>12} | {signed[k]:>10} | {run:>10}")

# the chain order: t(n) for n ≤ N, via the additive rule
N = 2_000_000
spf = np.zeros(N + 1, dtype=np.int64)
for p in range(2, int(N ** 0.5) + 1):
    if spf[p] == 0:
        spf[p * p::p][spf[p * p::p] == 0] = p
primes = np.flatnonzero((spf == 0) & (np.arange(N + 1) >= 2))
index = np.zeros(N + 1, dtype=np.int64); index[primes] = np.arange(1, len(primes) + 1)
t = np.zeros(N + 1, dtype=np.int64)
lam = np.ones(N + 1, dtype=np.int64); lam[0] = 0
for n in range(2, N + 1):
    p = spf[n] if spf[n] else n
    if p == n:
        t[n] = 1 + t[index[n]]; lam[n] = -1
    else:
        t[n] = t[p] + t[n // p]; lam[n] = -lam[n // p]
size = t + 1
print("\nchain order vs size: mean size of n ≤ x, and its ratio to log x")
for x in [10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 2 * 10 ** 6]:
    ms = size[1:x + 1].mean()
    print(f"  x = {x:>8}: mean size {ms:6.3f}   max size {size[1:x+1].max():>3}   mean/log x {ms / log(x):.4f}")
print("\nfirst n where the size order breaks: n with size(n) > size(n + 1)")
breaks = [n for n in range(1, 200) if size[n] > size[n + 1]]
print("  ", breaks[:20])
