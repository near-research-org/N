"""007: gravity as the square of composed spins, and RH's pair floor (Pedro: compose with your own spins).

At each tick n, the centers d <= U = sqrt(N) that come home compose their arrows: a(n) = sum_{d | n, d <= U} mu(d).
  J(N) = sum_{n <= N} a(n)^2 = sum_{a,b <= U} mu(a) mu(b) floor(N / lcm(a,b))   (a square: never negative)
  Q(N) = sum_{a,b <= U} mu(a) mu(b) floor(N / (a b))                           (RH's pair floor, 079)
They differ only for pairs that share a center (gcd > 1): Q counts the shared part twice (it composes with
itself), J once. RH needs Q(N) >= -N^(1/2 + eps).
"""
import math, numpy as np
X = 10**6
mu = np.ones(X + 1, np.int64); isp = np.ones(X + 1, bool); isp[:2] = False
for p in range(2, X + 1):
    if isp[p]:
        if p*p <= X: isp[p*p::p] = False
        mu[p::p] *= -1
        if p*p <= X: mu[p*p::p*p] = 0
def JQ(N):
    U = math.isqrt(N); m = mu[1:U + 1]; idx = np.arange(1, U + 1)
    A, B = np.meshgrid(idx, idx, indexing="ij"); W = np.outer(m, m)
    g = np.gcd(A, B); lcm = A*B//g
    J = int(np.sum(W*(N//lcm))); Q = int(np.sum(W*(N//(A*B)))); S = int(np.sum(W*((N//lcm) - (N//(A*B)))*(g > 1)))
    return J, Q, S
print("     N          J (square)    Q (RH pair floor)   Q/sqrt(N)   shared-pair part S = J - Q")
minq = (0, None)
for N in [10, 100, 1000, 10**4, 10**5, 2*10**5, 5*10**5, 10**6]:
    J, Q, S = JQ(N)
    print(f"  {N:>8}   {J:>12}   {Q:>12}        {Q/math.sqrt(N):+8.3f}      {S:>12}")
qs = [(N, JQ(N)[1]) for N in range(10, 20001)]
worst = min(qs, key=lambda t: t[1]/math.sqrt(t[0]))
print(f"most negative Q/sqrt(N) for N <= 20000: {worst[1]/math.sqrt(worst[0]):+.3f} at N = {worst[0]} (Q = {worst[1]})")
