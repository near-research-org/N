"""Test of (b): Weil's form for a function with off-line zeros goes unboundedly negative.

Davenport–Heilbronn: f(s) = Σ a(n) n^(−s), a periodic mod 5 = [0, 1, κ, −κ, −1],
κ = (√(10 − 2√5) − 2)/(√5 − 1). Same kind of functional equation as ζ (Γ-factor
(5/π)^(s/2) Γ((s+1)/2)), no Euler product, a zero at 0.808517 + 85.699348 i (δ = 0.3085).

u-space form (Zhu normalisation, Q(f) = Σ_ρ F(γ_ρ)²), with g = f * f:
  Q = [pole: 2F(i/2)², ζ only] + c0·g(0) + Arch_a(g) − Σ_n 2 b(n) n^(−1/2) g(log n),
  Arch_a(g) = ∫_0^{2L} [g(0)e^(−2y) − 2y g(y) e^(−2ay)/(1 − e^(−2y))]/y dy + g(0) E1(4L),
  ζ: c0 = −log π, a = 1/4, b = Λ;   DH: c0 = log(5/π), a = 3/4, b = coefficients of −f′/f.
Basis: even functions w(x)P_2j(x), w(x)P_2j(x)cos(γ0 u), w(x)P_2j+1(x)sin(γ0 u), x = u/L,
w = (1 − x²)^4, modulated at γ0 = 85.699 so the form can see that zero."""
import numpy as np
from numpy.polynomial import legendre as Leg
from scipy.special import exp1
from scipy.linalg import eigh

def dirichlet_log_deriv(a, N):
    """b with −f′/f = Σ b(n) n^(−s), for f = Σ a(n) n^(−s), a(1) = 1."""
    acc = np.zeros(N + 1); acc[1] = 1.0; inv = np.zeros(N + 1)
    for d in range(1, N + 1):                 # inv(n) = −Σ_{d | n, d < n} a(n/d) inv(d)
        inv[d] = acc[d]
        if inv[d] != 0 and 2 * d <= N:
            acc[2 * d::d] -= a[2: N // d + 1] * inv[d]
    al = a * np.log(np.maximum(np.arange(N + 1), 1))
    b = np.zeros(N + 1)
    for d in range(1, N + 1):
        if al[d] == 0: continue
        b[d::d] += al[d] * inv[1: N // d + 1]
    return b

def build(L, kind, J0=10, g0=85.699348, h=4e-4):
    u = np.arange(-L, L + h / 2, h); x = u / L; w = (1 - x ** 2) ** 4
    fs = []
    for j in range(J0):
        P2 = Leg.legval(x, [0] * (2 * j) + [1]); P3 = Leg.legval(x, [0] * (2 * j + 1) + [1])
        fs += [w * P2, w * P2 * np.cos(g0 * u), w * P3 * np.sin(g0 * u)]
    Fm = np.array(fs); n_f = len(fs)
    G = Fm @ Fm.T * h                                    # Gram matrix
    nfft = 1 << int(np.ceil(np.log2(2 * len(u))))
    R = np.fft.rfft(Fm, nfft, axis=1)
    m_max = len(u) - 1                                   # lags 0 … 2L/h
    gl = np.empty((n_f, n_f, m_max + 1))
    for i in range(n_f):
        c = np.fft.irfft(R[i][None, :] * np.conj(R), nfft, axis=1)[:, : m_max + 1] * h
        gl[i] = c                                        # g_ij(m h) = h Σ_k f_i[k] f_j[k − m]
    gl = (gl + gl.transpose(1, 0, 2)) / 2
    y = np.arange(m_max + 1) * h
    a, c0 = (0.25, -np.log(np.pi)) if kind == "zeta" else (0.75, np.log(5 / np.pi))
    g00 = gl[:, :, 0]
    with np.errstate(divide="ignore", invalid="ignore"):
        k1 = np.exp(-2 * y) / y; k2 = 2 * np.exp(-2 * a * y) / (1 - np.exp(-2 * y))
    integ = g00[:, :, None] * k1[None, None, 1:] - gl[:, :, 1:] * k2[None, None, 1:]
    i0 = 2 * integ[:, :, 0] - integ[:, :, 1]             # extrapolated value at y = 0
    arch = np.trapezoid(np.concatenate([i0[:, :, None], integ], axis=2), dx=h, axis=2)
    Q = c0 * g00 + arch + g00 * exp1(4 * L)
    if kind == "zeta":
        Fi = Fm @ np.exp(-u / 2) * h
        Q += 2 * np.outer(Fi, Fi)
    N = int(np.exp(2 * L))
    bb = BZ if kind == "zeta" else BDH
    for n in range(2, N + 1):
        if bb[n] == 0: continue
        pos = np.log(n) / h; m = int(pos); t = pos - m
        if m + 1 > m_max: continue
        gx = (1 - t) * gl[:, :, m] + t * gl[:, :, m + 1]
        Q -= 2 * bb[n] / np.sqrt(n) * gx
    return eigh(Q, G, eigvals_only=True)[0]

import sys
LMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 5.0
NMAX = int(np.exp(2 * LMAX)) + 2
kap = (np.sqrt(10 - 2 * np.sqrt(5)) - 2) / (np.sqrt(5) - 1)
per = np.array([0, 1, kap, -kap, -1.0])
aDH = np.array([per[n % 5] for n in range(NMAX + 1)]); aDH[0] = 0
aZ = np.ones(NMAX + 1); aZ[0] = 0
BZ = dirichlet_log_deriv(aZ, NMAX); BDH = dirichlet_log_deriv(aDH, NMAX)

if __name__ == "__main__":
    lam_ = np.zeros(NMAX + 1)
    for p in range(2, 60):
        if all(p % q for q in range(2, p)):
            q = p
            while q <= 60: lam_[q] = np.log(p); q *= p
    print("check b = Λ for ζ (n ≤ 60):", np.abs(BZ[:61] - lam_[:61]).max())
    print(f"κ = {kap:.6f};  predicted slope of log(−λ_min) vs L: 2δ = {2 * 0.308517:.4f}")
    print(f"{'L':>4} {'λ_min ζ':>12} {'λ_min DH':>12}")
    Ls = [float(v) for v in sys.argv[2].split(",")] if len(sys.argv) > 2 else [1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0]
    J0 = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    prev = None
    for L in Ls:
        lz, ld = build(L, "zeta", J0=J0, h=6e-4), build(L, "dh", J0=J0, h=6e-4)
        slope = f"{np.log(ld / prev[1]) / (L - prev[0]):.3f}" if prev and ld < 0 and prev[1] < 0 else ""
        print(f"{L:4.1f} J0={J0} {lz:12.4e} {ld:12.4e}  {slope}", flush=True); prev = (L, ld)
