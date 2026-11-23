"""The t-th root of FTN's product (every lift up to t, multiplied) against 2.718281828..."""
import math
N = 10**7
comp = bytearray(N+1); psi = 0.0; marks = {10, 100, 1000, 10**4, 10**5, 10**6, 10**7}; out = {}
lam = [0.0]*(N+1)
for p in range(2, N+1):
    if not comp[p]:
        for m in range(p*p, N+1, p): comp[m] = 1
        q = p; lp = math.log(p)
        while q <= N: lam[q] = lp; q *= p
for t in range(1, N+1):
    psi += lam[t]
    if t in marks: print(f"t = {t:8d}: root of product = {math.exp(psi/t):.6f}")
print(f"e = {math.e:.6f}")
