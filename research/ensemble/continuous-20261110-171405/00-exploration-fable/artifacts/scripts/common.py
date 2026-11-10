"""Shared pure-Python sieve helpers (no numpy available in this environment)."""
def spf_sieve(N):
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf

def decomp(N, spf):
    """For n>=2: rest[n]=n/p^k (p=spf), pr[n]=p, deep[n]=(k>=2)."""
    rest = [0] * (N + 1); pr = [0] * (N + 1); deep = [False] * (N + 1)
    for n in range(2, N + 1):
        p = spf[n]; m = n // p; k = 1
        while m % p == 0:
            m //= p; k += 1
        rest[n] = m; pr[n] = p; deep[n] = k >= 2
    return rest, pr, deep

def tally_values(N, rest, pr, deep, simple, deepv, checkpoints):
    """f multiplicative, f(p)=simple[p], f(p^k)=deepv[p] (k>=2). Returns {N_i: sum_{n<=N_i} f(n)}."""
    f = [0.0] * (N + 1); f[1] = 1.0
    out = {}; s = 0.0; cps = set(checkpoints)
    if 1 in cps: out[1] = 1.0
    s = 1.0
    for n in range(2, N + 1):
        p = pr[n]
        v = f[rest[n]] * (deepv[p] if deep[n] else simple[p])
        f[n] = v; s += v
        if n in cps: out[n] = s
    return out
