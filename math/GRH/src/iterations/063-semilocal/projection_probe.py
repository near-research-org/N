"""Finite-box diagnostic of the exact Gram identity in CODEX-OPERATOR.md.

This does not certify the Sonin approximation or Weil positivity. Shift overlaps
use polynomial-exact Gauss quadrature; Fourier vectors use spherical Bessel functions.
"""
import argparse
from itertools import product
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import spherical_jn
from scipy.linalg import cho_factor, cho_solve
from boxsonin import legbasis, sonin_box


def compressed_shift(box, states, shift):
    U, N = box["U"], box["N"]
    if shift >= U:
        return np.zeros((states.shape[1], states.shape[1]))
    q, w = leggauss(N + 4)
    u = shift + (q + 1) * (U - shift) / 2
    w = w * (U - shift) / 2
    left = states.T @ legbasis(U, N, u)
    right = states.T @ legbasis(U, N, u - shift)
    return (left * w) @ right.T


def fourier_vectors(box, states, t):
    n = np.arange(box["N"])[:, None]
    z = box["U"] * t[None, :] / 2
    basis = (np.sqrt((2 * n + 1) * box["U"]) * (-1j) ** n
             * spherical_jn(n, z) * np.exp(-1j * z))
    return states.T @ basis


def product_density(box, glyphs=(), states=None):
    """Compile the finite-basis Gram matrix once; return its Fourier density.

    Glyphs must be distinct primes. This is still the chosen approximate
    subspace, not a certified Sonin trace.
    """
    if states is None:
        states = box["W"]
    logs = np.log(np.asarray(glyphs, dtype=float))
    rs = np.asarray(glyphs, dtype=float) ** -0.5
    G = np.prod(1 + rs**2) * np.eye(states.shape[1])
    for choices in product([-1, 0, 1], repeat=len(glyphs)):
        shift = np.dot(choices, logs)
        if shift <= 0:
            continue
        coefficient = np.prod([1+r*r if j == 0 else -r
                               for j, r in zip(choices, rs)])
        A = compressed_shift(box, states, shift)
        G += coefficient * (A + A.T)
    factor = cho_factor(G)
    def density(t):
        t = np.asarray(t)
        v = fourier_vectors(box, states, t)
        multiplier = np.prod(1-rs[:, None]*np.exp(-1j*logs[:, None]*t), axis=0)
        return abs(multiplier)**2 * np.sum(v.conj()*cho_solve(factor, v), axis=0).real
    return density


def form_check(box, comparison=None):
    from hashlib import sha256
    from pathlib import Path
    from scipy.special import psi
    from sonin import basis, restrict, tgrid
    t, wt = tgrid(250., 1000)
    saved = None
    if comparison:
        saved = np.load(comparison)
        if not np.allclose(t, saved['t']) or not np.allclose(wt, saved['wt']):
            raise ValueError("Comparison frequency grids differ")
        print(f"comparison_sha256={sha256(Path(comparison).read_bytes()).hexdigest()}")
    print(f"Exploratory form check T=250 J=12; no tail or infinite-space certificate")
    for threshold in [.5, .9999]:
        states = box["eigenvectors"][:, box["c"] > threshold]
        density = product_density(box, (2,), states)
        k = np.concatenate([density(t[i:i+400]) for i in range(0, len(t), 400)])
        print(f"threshold={threshold} rank={states.shape[1]}", flush=True)
        for support in [.6, .75, .8, 1., 1.0986]:
            L = support / 2
            x, w, Phi = basis(L, 12, 768)
            F = (Phi * (L*w)) @ np.cos(L*np.outer(x, t))
            Fi = (Phi * (L*w)) @ np.exp(-L*x/2)
            F0 = (Phi * (L*w)).sum(1)
            tf = lambda symbol: (F * (symbol*wt)) @ F.T / np.pi
            glyph = (2*np.log(2)/np.sqrt(2)*np.cos(t*np.log(2))
                     if support > np.log(2) else 0)
            Q = 2*np.outer(Fi, Fi) + tf(psi(.25+.5j*t).real - np.log(np.pi) - glyph)
            result = np.linalg.eigvalsh(restrict(Q-tf(k), [Fi, F0]))[0]
            old = (f" old_sampling={np.linalg.eigvalsh(restrict(Q-tf(saved['k_2']), [Fi, F0]))[0]:.9g}"
                   if saved is not None else "")
            print(f"support={support} remainder_min_exact_overlap={result:.9g}{old}", flush=True)


def direct_transformed(box, states, shift, r, t):
    U, N = box["U"], box["N"]
    q, w = leggauss(N + 80)
    breaks = sorted(set([0., U, shift, U + shift]))
    G = np.zeros((states.shape[1], states.shape[1]))
    F = np.zeros((states.shape[1], len(t)), dtype=complex)
    for left, right in zip(breaks, breaks[1:]):
        u = left + (q + 1) * (right - left) / 2
        weights = w * (right - left) / 2
        vals = np.zeros((states.shape[1], len(u)))
        if (left + right) / 2 < U:
            vals += states.T @ legbasis(U, N, u)
        if shift < (left + right) / 2 < U + shift:
            vals -= r * states.T @ legbasis(U, N, u - shift)
        G += (vals * weights) @ vals.T
        F += (vals * weights) @ np.exp(-1j * np.outer(u, t))
    return G, F


def interval_delta(d, ell, r, t):
    m = int(d // ell)
    beta = d - m * ell
    z = r * np.exp(1j * t * ell)
    def fiber(n):
        return 1 - abs(sum(z ** j for j in range(n + 1))) ** 2 / sum(
            r ** (2*j) for j in range(n + 1))
    return beta * fiber(m + 1) + (ell - beta) * fiber(m)


def diagnose(box, threshold, prime, t):
    states = box["eigenvectors"][:, box["c"] > threshold]
    if states.shape[1] == 0:
        raise ValueError("No states pass the threshold")
    r, ell = prime ** -0.5, np.log(prime)
    shift = compressed_shift(box, states, ell)
    C = shift + shift.T
    I = np.eye(C.shape[0])
    G = (1 + r * r) * I - r * C
    v = fourier_vectors(box, states, t)
    inv_v = np.linalg.solve(G, v)
    c = np.cos(ell * t)
    k0 = np.sum(abs(v) ** 2, axis=0)
    kp = (1 + r * r - 2 * r * c) * np.sum(v.conj() * inv_v, axis=0).real
    linear = r * np.sum(v.conj() * (C @ v - 2 * c * v), axis=0).real
    residual = r * r * np.sum(v.conj() *
        (C @ ((C - r * I) @ inv_v) - 2 * c * ((C - r * I) @ inv_v)), axis=0).real
    direct_G, direct_F = direct_transformed(box, states, ell, r, t)
    gram_error = np.max(abs(G - direct_G))
    fourier_error = np.max(abs((1-r*np.exp(-1j*ell*t))*v - direct_F))
    if gram_error > 1e-8 or fourier_error > 1e-8:
        raise ArithmeticError(f"Independent piecewise quadrature mismatch: {gram_error}, {fourier_error}")
    print(f"threshold={threshold} rank={states.shape[1]} "
          f"c_min={box['c'][box['c'] > threshold].min():.9g} "
          f"Gram_min={np.linalg.eigvalsh(G)[0]:.9g} "
          f"identity_error={np.max(abs(kp-k0-linear-residual)):.3g}")
    print(f"independent_piecewise_Gram_error={gram_error:.3g} Fourier_error={fourier_error:.3g}")
    print("t kappa0 delta linear quadratic first_prime_harmonic toy_interval_delta")
    for j, tt in enumerate(t):
        d = max(0, np.log(tt / (2*np.pi))) if tt > 0 else 0.
        toy = interval_delta(d, ell, r, tt)
        print(f"{tt:.1f} {k0[j]:.9g} {kp[j]-k0[j]:.9g} {linear[j]:.9g} "
              f"{residual[j]:.9g} {-2*ell*r*c[j]:.9g} {toy:.9g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--X", type=float, default=40)
    parser.add_argument("--N", type=int, default=300)
    parser.add_argument("--prime", type=int, default=2)
    parser.add_argument("--quadrature", type=int, default=1200)
    parser.add_argument("--forms", action="store_true")
    parser.add_argument("--comparison")
    args = parser.parse_args()
    box = sonin_box(args.X, args.N, nu=args.quadrature, npq=400, thresh=-np.inf)
    box["eigenvectors"] = box["W"]
    print(f"Exploratory finite box: X={args.X}, N={args.N}, p={args.prime}, "
          f"quadrature={args.quadrature}; no interval or infinite-space certificate")
    if args.forms:
        form_check(box, args.comparison)
    else:
        for threshold in [0.5, 0.99, 0.9999]:
            diagnose(box, threshold, args.prime, np.array([0, 2, 5, 10, 15, 20, 40, 80, 100, 140.]))
