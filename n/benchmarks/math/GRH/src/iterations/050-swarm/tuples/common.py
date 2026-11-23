"""Shared sieves for the tuples experiments."""
import numpy as np


def omega_big(N):
    """Omega(n) (glyph count with multiplicity) for 0..N; Omega(0)=0 unused."""
    Om = np.zeros(N + 1, dtype=np.int16)
    rem = np.arange(N + 1, dtype=np.int64)
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    primes = np.nonzero(sieve)[0]
    for p in primes:
        if p * p > N:
            break
        pk = p
        while pk <= N:
            Om[pk::pk] += 1
            rem[pk::pk] //= p
            pk *= p
    Om[2:] += (rem[2:] > 1)  # one large prime left over
    return Om, primes


def liouville(N):
    Om, primes = omega_big(N)
    lam = np.where(Om % 2 == 0, 1, -1).astype(np.int8)
    lam[0] = 0
    return lam, primes


def walk(lam):
    return np.cumsum(lam.astype(np.int64))
