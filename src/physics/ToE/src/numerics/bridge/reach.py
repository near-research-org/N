"""009: the births' pairing as the reach shrinks (the deciding reach is sqrt N).

Pair sum with reach U:  Q_U(N) = sum_{a,b <= U} mu(a) mu(b) floor(N/(ab)).
For U >= sqrt N the pairing closes exactly: Q_U = 2 M(U) - M(N)  (so above sqrt N the leftover is just the walk).
Below sqrt N it does not: the gap  D_U = Q_U - (2 M(U) - M(N))  is the pairs of centers both beyond the reach
whose merge still fits under N. How fast does the pairing break as the reach shrinks?
"""
import math, numpy as np
X = 10**8
mu = np.ones(X + 1, np.int8); isp = np.ones(X + 1, bool); isp[:2] = False
for p in range(2, X + 1):
    if isp[p]:
        if p*p <= X: isp[p*p::p] = False
        mu[p::p] *= -1
        if p*p <= X: mu[p*p::p*p] = 0
mu[0] = 0
M = np.concatenate([[0], np.cumsum(mu[1:].astype(np.int64))])
def Q(N, U):
    m = mu[1:U + 1].astype(np.int64); idx = np.arange(1, U + 1, dtype=np.int64)
    tot = 0
    for a in range(1, U + 1):                      # row by row to save memory
        if m[a - 1] == 0: continue
        tot += int(m[a - 1])*int(np.sum(m*(N//(a*idx))))
    return tot
for N in (10**6, 10**8):
    r = math.isqrt(N)
    print(f"N = {N:.0e} (sqrt N = {r}), M(N) = {M[N]}")
    print("    reach U     U/sqrtN    Q_U          2M(U)-M(N)    gap D_U      |gap|/sqrt(N)")
    for f in (1.0, 0.8, 0.6, 0.4, 0.2, 0.1, 0.05):
        U = max(1, int(f*r)); q = Q(N, U); id_ = 2*int(M[U]) - int(M[N])
        print(f"    {U:7d}     {U/r:5.2f}    {q:10d}    {id_:10d}    {q - id_:10d}    {abs(q - id_)/math.sqrt(N):10.3f}")
    print("    above sqrt N (identity, exact): leftover 2M(U)-M(N)/sqrt(N) at U/sqrtN = 2, 10, 100:",
          ", ".join(f"{(2*int(M[min(X, int(k*r))]) - int(M[N]))/math.sqrt(N):+.3f}" for k in (2, 10, 100) if int(k*r) <= N))
