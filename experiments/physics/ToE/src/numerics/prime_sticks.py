"""Prime sticks against quantum spin.

One stick per prime p ≤ P: length p^(-1/2), turning at speed log p (the Euler factor of ζ on the
critical line). Their sum W(t) is a vector in the plane perpendicular to a spin axis a. The
combined stick is V(t) = cos α · a + sin α · W(t)/rms(W). Heads when V(t)·m > 0, with m at
angle θ from a. The share of heads is the share of time t (equidistributed, since the log p are
independent over ℚ) spent nearer heads. Compare with quantum spin, cos²(θ/2), at the best α.
Also: the single cone (one stick on a circle), and the hidden distribution an exact match needs.
"""
import numpy as np
from scipy.optimize import minimize_scalar
from sympy import primerange

rng = np.random.default_rng(0)
thetas = np.linspace(1, 179, 89) * np.pi / 180
quantum = np.cos(thetas / 2) ** 2

def prime_X(P, n=200_000):
    """Samples of Re W(t)/rms over a long stretch of time t."""
    ps = np.array(list(primerange(2, P + 1)), dtype=float)
    t = rng.uniform(0, 1e7, n)
    W = (ps ** -0.5)[None, :] * np.cos(np.outer(t, np.log(ps)))
    X = W.sum(1)
    return X / np.sqrt(np.mean(X ** 2)), len(ps)

def share_from_samples(X, alpha):
    # V·m = cos α cos θ + sin α sin θ X  > 0
    c, s = np.cos(alpha), np.sin(alpha)
    Xs = np.sort(X)
    out = []
    for th in thetas:
        thr = -c * np.cos(th) / (s * np.sin(th))      # X > thr
        out.append(1 - np.searchsorted(Xs, thr) / len(Xs))
    return np.array(out)

def best(fn):
    r = minimize_scalar(lambda a: np.max(np.abs(fn(a) - quantum)), bounds=(0.01, np.pi / 2 - 0.01), method="bounded")
    return r.x, r.fun

def single_cone(alpha):
    A = np.cos(alpha) * np.cos(thetas); B = np.sin(alpha) * np.sin(thetas)
    return np.arccos(np.clip(-A / B, -1, 1)) / np.pi

a, err = best(single_cone)
print(f"single cone (one stick on a circle): best stick angle {np.degrees(a):.1f}°, max error vs cos²(θ/2) = {err:.3f}")
for P in [2, 5, 30, 200, 2000]:
    X, k = prime_X(P)
    a, err = best(lambda al: share_from_samples(X, al))
    kurt = np.mean(X ** 4) / np.mean(X ** 2) ** 2
    print(f"prime sticks, primes ≤ {P:>4} ({k:>3} sticks): best α {np.degrees(a):5.1f}°, max error {err:.3f}, kurtosis of X {kurt:.2f} (Gaussian 3)")
# what an exact match needs: P(X > -y) = (1 + y/sqrt(y^2+k^2))/2  ⇒  density k^2 / (2 (y^2+k^2)^(3/2))
y = np.random.default_rng(1).standard_t(2, 400_000)        # Student t with 2 degrees of freedom has exactly this density (k = sqrt 2)
a, err = best(lambda al: share_from_samples(y / np.sqrt(np.mean(np.clip(y, -50, 50) ** 2)), al))
print(f"heavy-tailed hidden variable (density ∝ (y²+k²)^(-3/2)): best α {np.degrees(a):5.1f}°, max error {err:.3f}  (exact in the limit)")

# A ratio of two prime-stick sums over disjoint primes: Re S1(t) / |S2(t)|.
# If each sum is near Gaussian (Bohr–Jessen), the ratio has the heavy t(2) shape needed.
def ratio_X(P, n=200_000):
    ps = np.array(list(primerange(2, P + 1)), dtype=float)
    p1, p2 = ps[0::2], ps[1::2]
    t = rng.uniform(0, 1e7, n)
    S1 = ((p1 ** -0.5)[None, :] * np.cos(np.outer(t, np.log(p1)))).sum(1)
    S2 = (p2 ** -0.5)[None, :] * np.exp(1j * np.outer(t, np.log(p2)))
    S2 = np.abs(S2.sum(1))
    X = S1 / np.sqrt(np.mean(S1 ** 2)) / (S2 / np.sqrt(np.mean(S2 ** 2)))
    return X, len(ps)
for P in [30, 200, 2000]:
    X, k = ratio_X(P)
    a, err = best(lambda al: share_from_samples(X, al))
    print(f"ratio of two prime-stick sums, primes ≤ {P:>4} ({k:>3} sticks): best α {np.degrees(a):5.1f}°, max error {err:.3f}")
