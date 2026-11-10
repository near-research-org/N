"""Numerical evidence (not proof) for the failing theorem:
   total over time from 1 of (births' height - t)^2 / t^(2 + 2 delta)  is finite, for every delta > 0.
Partial totals up to T. If the theorem holds they level off for each delta > 0; at delta = 0 they may keep growing."""
import math
N = 10**7
comp = bytearray(N+1); first = [0.0]*(N+1)
for p in range(2, N+1):
    if not comp[p]:
        for m in range(p*p, N+1, p): comp[m] = 1
        first[p] = math.log(p)
deltas = (0.0, 0.01, 0.05, 0.1, 0.25)
tot = [0.0]*len(deltas); h = 0.0
marks = [10**k for k in range(1, 8)]; rows = []
for n in range(1, N):
    h += first[n]
    a, m, b = float(n), n + 0.5, n + 1.0
    fa, fm, fb = (h-a)**2, (h-m)**2, (h-b)**2
    la, lm, lb = math.log(a), math.log(m), math.log(b)
    for i, d in enumerate(deltas):
        p = 2 + 2*d
        tot[i] += (fa*math.exp(-p*la) + 4*fm*math.exp(-p*lm) + fb*math.exp(-p*lb))/6
    if n + 1 in marks: rows.append((n + 1, list(tot)))
print("   up to T     " + "  ".join(f"delta={d:<5}" for d in deltas))
for T, r in rows: print(f"{T:10d}   " + "  ".join(f"{x:11.5f}" for x in r))
print("growth over the last factor of 10 in T:")
print("             " + "  ".join(f"{rows[-1][1][i]-rows[-2][1][i]:11.5f}" for i in range(len(deltas))))
