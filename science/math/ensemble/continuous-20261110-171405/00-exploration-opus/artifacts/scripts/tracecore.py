"""Shared exact-arithmetic helpers for trace-family experiments (pure Python, no numpy).

Trace family (from the audited TraceBirth definitions):
    a_c(p, n) = 1 - c_p [p | n] + [p^2 | n],   f_c(n) = prod_p a_c(p, n).
On a prime power p^k || n this is 1 - c_p for k = 1 and 2 - c_p for k >= 2.
c_p = 2 for all p gives the FTN spin (Mobius).
"""


def decompose(N):
    """For 2 <= n <= N return arrays P, K, M with n = P[n]^K[n] * M[n], P = least prime, gcd(P, M) = 1."""
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    P = [0] * (N + 1)
    K = [0] * (N + 1)
    M = [1] * (N + 1)
    for n in range(2, N + 1):
        p = spf[n]
        m = n // p
        if m % p == 0:  # p^2 | n: reuse decomposition of m
            P[n], K[n], M[n] = p, K[m] + 1, M[m]
        else:
            P[n], K[n], M[n] = p, 1, m
    primes = [p for p in range(2, N + 1) if spf[p] == p]
    return P, K, M, primes


def spin_values(N, dec, cfun):
    """f_c(n) for 1 <= n <= N, where cfun(p) gives the real trace c_p."""
    P, K, M, primes = dec
    c = {p: cfun(p) for p in primes}
    f = [0.0] * (N + 1)
    f[1] = 1.0
    for n in range(2, N + 1):
        cp = c[P[n]]
        f[n] = f[M[n]] * ((1.0 - cp) if K[n] == 1 else (2.0 - cp))
    return f


def tallies(f, checkpoints):
    out = {}
    s = 0.0
    cps = sorted(checkpoints)
    j = 0
    for n in range(1, len(f)):
        s += f[n]
        while j < len(cps) and cps[j] == n:
            out[n] = s
            j += 1
    return out
