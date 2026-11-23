import numpy as np, os
def primes_upto(n):
    s = np.ones(n+1, bool); s[:2] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
def omega_big(N, cache=True):
    """Omega(n) for 0..N as int8 (Omega(0)=0)."""
    fn = f"/tmp/claude-501/omega_{N}.npy" if False else None
    om = np.zeros(N+1, np.int8)
    P = primes_upto(N)
    for p in P:
        p = int(p); pk = p
        while pk <= N:
            om[pk::pk] += 1
            pk *= p
    return om, P
