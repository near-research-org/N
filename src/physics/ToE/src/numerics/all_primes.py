"""All the primes at once: push the ratio of prime-stick sums (and the Euler product version)
to many more primes, and measure the sampling-noise floor so convergence is not confused with noise.

Sum version:     X = Re S1(t) / |S2(t)|,  S_i = Σ p^(-1/2) e^(i t log p) over alternate primes.
Product version: X = Re E1(t) / |E2(t)|,  E_i = Π (1 − p^(-1/2) e^(-i t log p))^(-1)  (Euler products).
Each X is normalized by its root mean square (the sum) or by its median magnitude (the product,
whose moments are dominated by rare spikes). Error = max |share − cos²(θ/2)| at the best α.
"""
import numpy as np
from scipy.optimize import minimize_scalar
from sympy import primerange

thetas = np.linspace(1, 179, 89) * np.pi / 180
quantum = np.cos(thetas / 2) ** 2

def share(X, alpha):
    c, s = np.cos(alpha), np.sin(alpha)
    Xs = np.sort(X)
    thr = -c * np.cos(thetas) / (s * np.sin(thetas))
    return 1 - np.searchsorted(Xs, thr) / len(Xs)

def best(X):
    r = minimize_scalar(lambda a: np.max(np.abs(share(X, a) - quantum)), bounds=(0.01, np.pi / 2 - 0.01), method="bounded")
    return np.degrees(r.x), r.fun

def sticks(t, ps, product):
    """Complex sum (or Euler product) over primes ps at times t, in chunks."""
    acc = np.zeros(len(t), complex)
    step = max(1, int(2e7 // len(t)))          # keep each chunk near 20 million entries
    for i in range(0, len(ps), step):
        q = ps[i:i + step]
        z = (q ** -0.5)[None, :] * np.exp(-1j * np.outer(t, np.log(q)))
        acc += (-np.log1p(-z)).sum(1) if product else z.sum(1)
    return np.exp(acc) if product else acc

def run(P, n, product, seed=0):
    rng = np.random.default_rng(seed)
    ps = np.array(list(primerange(2, P + 1)), dtype=float)
    t = rng.uniform(0, 1e9, n)
    A = sticks(t, ps[0::2], product)
    B = np.abs(sticks(t, ps[1::2], product))
    num = A.real
    if product:
        X = (num / np.median(np.abs(num))) / (B / np.median(B))
    else:
        X = (num / np.sqrt(np.mean(num ** 2))) / (B / np.sqrt(np.mean(B ** 2)))
    return best(X), len(ps)

if __name__ == "__main__":
  for n in [200_000, 1_000_000]:
      y = np.random.default_rng(7).standard_t(2, n)
      a, e = best(y)
      print(f"noise floor at {n:>9} samples (exact limit distribution): max error {e:.4f}")
  print()
  for product in [False, True]:
      name = "product (Euler)" if product else "sum           "
      for P, n in [(2000, 1_000_000), (20000, 400_000), (100000, 200_000)]:
          (a, e), k = run(P, n, product)
          print(f"{name}  primes ≤ {P:>6} ({k:>5} sticks), {n:>9} samples: best α {a:5.2f}°, max error {e:.4f}", flush=True)
