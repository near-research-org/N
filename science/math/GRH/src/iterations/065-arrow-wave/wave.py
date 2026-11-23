"""Arrow wave checks for 065 (finite records, read back numerically).

arrow(n) = +1 if n's train has an even number of gears (comes out ↻), −1 if odd (↺).
The wave at click speed α: W(α) = Σ_{n ≤ N} arrow(n)·e(nα), each click turning a full gear by α.

1. energy:   ∫_0^1 |W(α)|² dα = N exactly (each arrow squared is ↻).
2. rings:    at α = a/q, W reads the walk split over the q positions of ring q.
3. pairs:    the arrowed pair wave B(α) = Σ_{m≤M, n≤K} arrow(m) arrow(n) e(mnα) satisfies
             |B|² ≤ M · Σ_{n,n'≤K} min(M, 1/(2‖(n−n')α‖)), and at α = 0 the bound is M²K², trivial.
"""
import numpy as np

def arrows(N):
    """arrow(n) = (−1)^(number of gears of n, with repeats); arrow(0) = 0."""
    a = np.ones(N + 1, dtype=np.int64)
    a[0] = 0
    sieve = np.ones(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            q = p
            while q <= N:
                a[q::q] *= -1
                q *= p
    return a

N = 2 ** 17
a = arrows(N)
# 1. energy: sample α on the N-point grid, which is exact for |W|² (a trig polynomial of degree N)
W = np.fft.fft(a[1:], n=2 * N)          # W at α = k/(2N)
print(f"N = {N}: mean |W|² over α = {np.mean(np.abs(W) ** 2):.6f}  (expect N = {N})")
print(f"   walk L(N) = W(0) = {a[1:].sum()},  |W(0)|²/N = {a[1:].sum() ** 2 / N:.3f}")
# 2. rings: W(a/q) = Σ_r e(ra/q) · (walk on position r of ring q)
for q in [2, 3, 6]:
    n = np.arange(1, N + 1)
    for aa in range(1, q):
        if np.gcd(aa, q) != 1:
            continue
        direct = np.sum(a[1:] * np.exp(2j * np.pi * n * aa / q))
        split = sum(np.exp(2j * np.pi * r * aa / q) * a[1:][(n % q) == r].sum() for r in range(q))
        print(f"   ring {q}, speed {aa}/{q}: W = {direct.real:+.1f}{direct.imag:+.1f}i, by ring positions {split.real:+.1f}{split.imag:+.1f}i")
# 3. arrowed pairs
M, K = 300, 300
m = np.arange(1, M + 1)[:, None]
k = np.arange(1, K + 1)[None, :]
am, ak = a[1:M + 1][:, None], a[1:K + 1][None, :]
d = (np.arange(1, K + 1)[:, None] - np.arange(1, K + 1)[None, :])
for alpha in [0.0, 1 / 3, (5 ** 0.5 - 1) / 2, np.sqrt(2) - 1, 1e-4]:
    B = np.sum(am * ak * np.exp(2j * np.pi * m * k * alpha))
    x = np.abs(((d * alpha) + 0.5) % 1 - 0.5)
    geo = np.minimum(M, 1 / (2 * np.maximum(x, 1e-300)))
    bound = M * geo.sum()
    print(f"   pairs at α = {alpha:.6f}: |B|² = {abs(B) ** 2:12.1f}   pair-square bound {bound:14.1f}   trivial {M*M*K*K:.3g}")
