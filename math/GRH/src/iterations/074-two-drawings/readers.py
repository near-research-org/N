"""074 records: the class arrow mu against readers of the two drawings.

A reader looks at a counting number through one drawing and gives a turn.
  chain-cheap: depends on the +1 steps (digits, periods, rotations)
  flower-cheap: depends on the petals (mu, lambda)
  both-cheap: adds under merging AND changes slowly or periodically under +1: chi(n), n^(-i tau)
Measure the walk W(N) = sum_{n<=N} mu(n) R(n): square-root size (exponent 1/2) means mu does not see R.
"""
import numpy as np
X = 10**7
mu = np.ones(X+2, np.int8); isp = np.ones(X+2, bool); isp[:2] = False
for p in range(2, X+2):
    if isp[p]:
        isp[2*p::p] = False
        mu[p::p] *= -1
        if p*p < X+2: mu[p*p::p*p] = 0
mu[0] = 0
n = np.arange(X+2, dtype=np.float64)
lam_sign = None
# lambda via Omega parity: recompute with a smallest-prime-factor sieve would be slow; use lambda = sum_{d^2|n} mu(n/d^2)
lam = np.zeros(X+2, np.int64)
d = 1
while d*d <= X+1:
    lam[d*d::d*d] += mu[1:(X+1)//(d*d)+1][:len(lam[d*d::d*d])]
    d += 1
tm = np.zeros(X+2, np.int8)                                   # Thue-Morse: parity of binary digit sum
k = np.arange(X+2); bits = np.zeros(X+2, np.int64)
while k.any(): bits += k & 1; k >>= 1
tm = 1 - 2*(bits % 2)
chi4 = np.zeros(X+2); chi4[1::4] = 1; chi4[3::4] = -1
readers = {
    "1 (constant)                      both  ": np.ones(X+2),
    "chi_4 (character mod 4)            both  ": chi4,
    "n^(-20 i) (time turn)              both  ": np.exp(-20j*np.log(np.maximum(n, 1))),
    "e(n/3) (period 3, not multiplic.)  chain ": np.exp(2j*np.pi*n/3),
    "e(n sqrt2) (rotation)              chain ": np.exp(2j*np.pi*n*np.sqrt(2)),
    "Thue-Morse (binary digit parity)   chain ": tm.astype(float),
    "mu(n+1) (the neighbour's arrow)    +1    ": np.append(mu[1:], 0).astype(float),
    "lambda(n) (petal parity)           flower": lam.astype(float),
    "mu(n) itself                       flower": mu.astype(float),
}
checks = [10**5, 10**6, 10**7]
print("reader                                    drawing   max|W| to 1e5, 1e6, 1e7          exponent")
for name, R in readers.items():
    W = np.cumsum(mu[1:X+1]*R[1:X+1])
    m = [np.abs(W[:c]).max() for c in checks]
    e = np.polyfit(np.log10(checks), np.log10(m), 1)[0]
    print(f"{name}   {m[0]:10.4g} {m[1]:10.4g} {m[2]:10.4g}      {e:.3f}")
