"""Does Connes–Consani's mechanism survive the first glyph?

On even tests f on [−L, L] (Zhu basis, as in sonin.py), with S = 2L < log 3 so that Weil's
form is exactly the semilocal form W_{∞,2}:

  Son_S = (1/π)∫_0^∞ F² κ_S(t) dt ≥ 0   (semilocal Sonin trace, κ_S from boxsonin),
  R_S   = Q − Son_S = 2F(i/2)² − E_S,   E_S = symbol κ_S − (2θ' − glyph-2 terms).

Archimedean analogue: R_∞ = −E ≥ 0 on {F(i/2) = F(0) = 0} for S ≤ log 2 (Connes–Consani).
Question: is R_S ≥ 0 on the same ideal for log 2 < S < log 3?"""
import sys
import numpy as np
from scipy.special import psi
from boxsonin import sonin_box, kappa, eps_hat
from sonin import basis, restrict

X = float(sys.argv[1]) if len(sys.argv) > 1 else 80.0
N = int(sys.argv[2]) if len(sys.argv) > 2 else 450
T = float(sys.argv[3]) if len(sys.argv) > 3 else 200.0
J = 12
box = sonin_box(X, N)
xg, wg = np.polynomial.legendre.leggauss(16)
e = np.linspace(0, T, int(4 * T) + 1)
t = ((e[:-1, None] + e[1:, None]) / 2 + (e[1:, None] - e[:-1, None]) / 2 * xg).ravel()
wt = ((e[1:, None] - e[:-1, None]) / 2 * wg).ravel()
chunks = lambda f, a: np.concatenate([f(a[i:i + 800]) for i in range(0, len(a), 800)])
k_inf = chunks(lambda s: kappa(box, s), t)
k_2 = chunks(lambda s: kappa(box, s, (2,)), t)
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
ex = th2 + eps_hat(t)
print(f"X={X} N={N} T={T}: {box['W'].shape[1]} states; max |κ_∞ − exact| on t ≤ T/2: "
      f"{np.abs(k_inf - ex)[t < T / 2].max():.2e}", flush=True)
np.savez("kappa.npz", t=t, wt=wt, k_inf=k_inf, k_2=k_2, ex=ex)

for S in [0.4, 0.6, 0.6931, 0.75, 0.8, 0.9, 1.0, 1.0986, 1.2]:
    L = S / 2
    xs, ws, Phi = basis(L, J, 768)
    F = (Phi * (L * ws)) @ np.cos(L * np.outer(xs, t))
    Fi = (Phi * (L * ws)) @ np.exp(-L * xs / 2)
    F0 = (Phi * (L * ws)).sum(1)
    tf = lambda wgt: (F * (wgt * wt)) @ F.T / np.pi
    g2 = sum(2 * np.log(2) * 2 ** (-k / 2) * np.cos(k * t * np.log(2)) for k in range(1, 40) if k * np.log(2) < S)
    pole = 2 * np.outer(Fi, Fi)
    Q = pole + tf(th2 - g2)
    Son_inf, Son_2 = tf(k_inf), tf(k_2)
    Son_ex = tf(ex)
    c2 = [Fi, F0]
    lm = lambda M: np.linalg.eigvalsh(restrict(M, c2))[0]
    print(f"S={S:.4f}  Weil {lm(Q):10.3e} | Son_∞ {lm(Son_inf):10.3e} Son_S {lm(Son_2):10.3e} | "
          f"Q−Son_∞ {lm(Q - Son_inf):10.3e} (exact {lm(Q - Son_ex):10.3e})  Q−Son_S {lm(Q - Son_2):10.3e}",
          flush=True)
