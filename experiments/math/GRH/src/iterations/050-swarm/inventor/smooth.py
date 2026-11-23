# Construct 8: the walk as a signed lattice-point count in glyph-count space, truncated to y-smooth words.
import math
def smooth_walk(N, primes):
    # sum over y-smooth n <= N of (-1)^Omega(n), and the count of such n
    tot = [0, 0]
    def rec(i, n, s):
        if i == len(primes):
            tot[0] += s; tot[1] += 1; return
        p = primes[i]
        while n <= N:
            rec(i+1, n, s); n *= p; s = -s
    rec(0, 1, 1); return tot
ps = [2, 3, 5, 7, 11, 13, 17, 19, 23]
for k in range(1, len(ps)+1):
    row = []
    for N in (10**4, 10**6, 10**8):
        w, c = smooth_walk(N, ps[:k]); row.append(f"N=1e{round(math.log10(N))}: walk {w:+5d} of {c:7d} words")
    print(f"y={ps[k-1]:2d}: " + " | ".join(row))
