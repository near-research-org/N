"""Energy in the new terms: force^2 = count + 2*pairs. Where does each part sit, and what do births do?"""
import math
N = 10**7
mu = bytearray([1])*(N+1)   # store mu+1 : 0,1,2
mu = [1]*(N+1); mu[0] = 0
comp = bytearray(N+1)
for p in range(2, N+1):
    if not comp[p]:
        for m in range(p, N+1, p):
            if m > p: comp[m] = 1
            mu[m] = -mu[m]
        pp = p*p
        for m in range(pp, N+1, pp): mu[m] = 0
walk = 0; count = 0; births = 0; composites = 0
worst_ratio = 0.0; worst_at = 0; amin = 9; amax = -9; amin_at = amax_at = 0
marks = {10**k for k in range(2, 8)}
print("   time      force   count      pairs    pairs/time  force^2/count |  births  composites")
for n in range(1, N+1):
    s = mu[n]; walk += s; count += s*s
    if n > 1 and not comp[n]: births += 1
    else: composites += s
    if n >= 100:
        r = walk*walk/count
        if r > worst_ratio: worst_ratio, worst_at = r, n
        a = (walk*walk - count)/(2*n)
        if a < amin: amin, amin_at = a, n
        if a > amax: amax, amax_at = a, n
    if n in marks:
        pairs = (walk*walk - count)//2
        print(f"{n:9d} {walk:8d} {count:8d} {pairs:11d} {pairs/n:10.5f} {walk*walk/count:12.5f} | {births:7d} {composites:8d}")
print(f"pairs/time over times 100..{N}: lowest {amin:.5f} (at {amin_at}), highest {amax:.5f} (at {amax_at}); -3/pi^2 = {-3/math.pi**2:.5f}")
print(f"largest force^2/count: {worst_ratio:.5f} at time {worst_at}  (attraction is positive only when this exceeds 1)")
