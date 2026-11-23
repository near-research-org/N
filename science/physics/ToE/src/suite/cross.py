"""Cross products: which numbers of directions allow one? (the turning part of forces: magnetism v x B,
spin precession, frame dragging all need an axis at right angles to two directions)

Search: a bilinear product a x b in n directions with (a x b).a = 0, (a x b).b = 0 and
|a x b|^2 = |a|^2|b|^2 - (a.b)^2. Least squares over the n^3 coefficients from random starts.
Theorem (Massey 1983, from Hurwitz): only n = 3 and 7 (besides trivial 0, 1).
"""
import numpy as np
from scipy.optimize import least_squares
rng = np.random.default_rng(5)
def residual(c, n, A, B):
    C = c.reshape(n, n, n)
    X = np.einsum('ijk,si,sj->sk', C, A, B)
    return np.concatenate([np.einsum('sk,sk->s', X, A), np.einsum('sk,sk->s', X, B),
                           np.einsum('sk,sk->s', X, X) - np.einsum('si,si->s', A, A)*np.einsum('si,si->s', B, B) + np.einsum('si,si->s', A, B)**2])
for n in range(2, 9):
    A, B = rng.normal(size=(2, 4*n*n, n))
    best = min(np.sqrt(np.mean(least_squares(residual, rng.normal(size=n**3)*0.3, args=(n, A, B), max_nfev=4000).fun**2)) for _ in range(6))
    print(f"  {n} directions: best mismatch {best:.1e}" + ("   <- a cross product exists" if best < 1e-6 else ""))
