"""The total of the error over continuous time: integral from 1 to x of (power(t) - t) dt, over x^(3/2).
'product' counts every lift; 'births' counts first lifts only."""
import math
N = 10**7
comp = bytearray(N+1); lam = [0.0]*(N+1); first = [0.0]*(N+1)
for p in range(2, N+1):
    if not comp[p]:
        for m in range(p*p, N+1, p): comp[m] = 1
        lp = math.log(p); first[p] = lp; q = p
        while q <= N: lam[q] = lp; q *= p
psi = th = 0.0; Apsi = Ath = 0.0
lo = [9, 9]; hi = [-9, -9]
marks = {10**k for k in range(2, 8)}
for n in range(1, N):
    psi += lam[n]; th += first[n]
    # on [n, n+1): the power is constant, t runs: integral of (h - t) = h - (n + 1/2)
    Apsi += psi - (n + 0.5); Ath += th - (n + 0.5)
    x = n + 1
    if x >= 100:
        r = (Apsi/x**1.5, Ath/x**1.5)
        for i in (0, 1):
            lo[i] = min(lo[i], r[i]); hi[i] = max(hi[i], r[i])
    if x in marks:
        print(f"x = {x:9d}: product {Apsi/x**1.5:+.4f}   births {Ath/x**1.5:+.4f}")
print(f"over 100..{N}: product between {lo[0]:+.4f} and {hi[0]:+.4f}; births between {lo[1]:+.4f} and {hi[1]:+.4f}")
