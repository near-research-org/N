"""077 records: the birth rule's reaches as the universe ages.

At tick n, v = log(largest center coming home) / log(n). Its distribution (Dickman) has
  mean -> 0.6243 (Golomb-Dickman), share with v > 1/2 -> ln 2, share with v <= 1/2 -> rho(2) = 1 - ln 2.
Question from the cosmology fit: does it change with age (eras), or is it the same at every age (scale-free)?
"""
import numpy as np, math
X = 10**8
spf = np.zeros(X+1, np.int32)                      # largest prime factor by sieve
lpf = np.arange(X+1, dtype=np.int64)
big = np.zeros(X+1, np.int64)
isp = np.ones(X+1, bool); isp[:2] = False
for p in range(2, int(X**.5)+1):
    if isp[p]: isp[p*p::p] = False
for p in np.nonzero(isp)[0]:
    big[p::p] = p                                  # later (larger) primes overwrite: largest prime factor
print("ticks around n     mean v      share v > 1/2     share v <= 1/3")
for k in range(2, 9):
    lo, hi = 10**k // 2, 10**k
    n = np.arange(lo, hi+1); P = big[lo:hi+1].astype(float)
    v = np.log(P)/np.log(n)
    print(f"  {10**k:>10.0e}       {v.mean():.4f}      {np.mean(v > 0.5):.4f}           {np.mean(v <= 1/3):.4f}")
print(f"  limit             {0.6243:.4f}      {math.log(2):.4f}           {0.0486:.4f}  (Dickman rho(3))")
