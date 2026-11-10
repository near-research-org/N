"""075 records: one rule of space, with physics' ingredients, generates the flowers.

The rule (candidate):
  time is ticks; at every tick every center advances one click, all at once (instantaneous);
  a center born at tick b comes home every b ticks (and deeper: every b^2, b^3, ... ticks);
  at a tick where no center comes home, a new center is born there, drawn around the flower of the
  number of births so far;
  the flower at a tick is the merge of the drawings of the centers that came home (with depth).
Check: the flower at tick n is n's 066 flower (Matula-Goebel), built independently from factoring.
Then: the arrow is the product of the home centers' flips; its tally is the walk of RH.
"""
import numpy as np

def by_rule(N):
    centers = []                         # [period b, counter, drawing]
    births = 0; flowers = {1: "()"}
    for n in range(2, N + 1):
        home = []
        for c in centers:
            c[1] += 1
            if c[1] == c[0]:
                c[1] = 0
                depth, m = 0, n                    # how deep: how many powers of b come home
                while m % c[0] == 0: m //= c[0]; depth += 1
                home += [c[2]]*depth
        if not home:                               # nothing home: a new center is born here
            births += 1
            drawing = flowers[births]                   # the new center's petal: the flower of its birth count
            centers.append([n, 0, drawing]); home = [drawing]
        flowers[n] = "(" + "".join(sorted(home)) + ")"
    return flowers

def by_factoring(N):
    spf = list(range(N + 1))
    for i in range(2, int(N**.5) + 1):
        if spf[i] == i:
            for j in range(i*i, N + 1, i):
                if spf[j] == j: spf[j] = i
    index = {}; k = 0
    for i in range(2, N + 1):
        if spf[i] == i: k += 1; index[i] = k
    memo = {1: "()"}
    def fl(n):
        if n in memo: return memo[n]
        parts = []; m = n
        while m > 1:
            p = spf[m]; m //= p; parts.append(fl(index[p]))
        memo[n] = "(" + "".join(sorted(parts)) + ")"; return memo[n]
    return {n: fl(n) for n in range(1, N + 1)}

N = 20000
a, b = by_rule(N), by_factoring(N)
bad = [n for n in range(1, N + 1) if a[n] != b[n]]
print(f"R1: flowers by the birth rule vs by factoring, ticks 1..{N}: {N - len(bad)} agree, {len(bad)} differ")
print(f"    e.g. tick 12: {a[12]}   tick 13: {a[13]}   tick 30: {a[30]}")

# R2: the flips of the centers born up to y, over the first N ticks, against exact independence (CRT)
N2 = 10**6
lam_y = np.ones(N2 + 1, np.int8); lam_y[0] = 0
isp = np.ones(N2 + 1, bool); isp[:2] = False
for i in range(2, int(N2**.5) + 1):
    if isp[i]: isp[i*i::i] = False
primes = np.nonzero(isp)[0]
expect = 1.0; logprim = 0.0
print(f"\nR2: tally of the product of flips of centers born up to y, first {N2} ticks")
print("    y        log10 joint period   tally      independent expectation   (tally - expectation)/sqrt(N)")
marks = {2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 53, 101, 307, 1009, 3001, 10007, 30011, 100003, 300007, int(primes[-1])}
for p in primes:
    q = int(p)
    while q <= N2:
        lam_y[q::q] *= -1; q *= int(p)
    expect *= (p - 1)/(p + 1); logprim += np.log10(p)
    if int(p) in marks:
        tally = int(lam_y[1:].astype(np.int64).sum())
        print(f"    {int(p):7d}   {logprim:10.1f}        {tally:9d}     {N2*expect:12.1f}              {(tally - N2*expect)/N2**.5:+8.2f}")
print(f"    all centers (y = N): tally {int(lam_y[1:].astype(np.int64).sum())}, against 0: {int(lam_y[1:].astype(np.int64).sum())/N2**.5:+.2f} sqrt(N)")
