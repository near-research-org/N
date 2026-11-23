"""Does the exact law need the critical line? Stick length p^(-σ) instead of p^(-1/2).
For σ > 1/2 the spread Σ p^(-2σ) stays finite, so the sums never become Gaussian, and the
ratio cannot reach the exact limit. For σ ≤ 1/2 it diverges and the limit is exact."""
import numpy as np
from sympy import primerange
from all_primes import best

ps = np.array(list(primerange(2, 20001)), dtype=float)
rng = np.random.default_rng(3)
t = rng.uniform(0, 1e9, 400_000)
def sums(q, sigma):
    acc = np.zeros(len(t), complex)
    step = max(1, int(2e7 // len(t)))
    for i in range(0, len(q), step):
        r = q[i:i + step]
        acc += ((r ** -sigma)[None, :] * np.exp(-1j * np.outer(t, np.log(r)))).sum(1)
    return acc
for sigma in [0.5, 0.6, 0.75, 1.0]:
    A, B = sums(ps[0::2], sigma).real, np.abs(sums(ps[1::2], sigma))
    X = (A / np.sqrt(np.mean(A ** 2))) / (B / np.sqrt(np.mean(B ** 2)))
    a, e = best(X)
    spread = np.sum(ps ** (-2 * sigma))
    print(f"σ = {sigma:4.2f}: Σ p^(-2σ) over these primes = {spread:6.3f}, best α {a:5.2f}°, max error {e:.4f}", flush=True)
