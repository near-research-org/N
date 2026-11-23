"""Two checks on provable joint mechanisms.

(1) Convolution cancellation. M*S has coefficients c(n) = sum_{ab=n, a in (N1,2N1], b in (N2,2N2]} mu(a).
    The diagonal of the mixed second moment is sum c(n)^2; independence would give
    sum_{a} mu(a)^2 * N2 (pairs). Ratio < 1 means mu*1 cancels inside the restricted window.

(2) Cauchy-Schwarz on the product inside the count.py model. joint count <= sum|MS|^2/(V1 V2),
    and sum_chi |MS|^2 <~ (U + U^s) for s = r + m, so the count exponent is s(1 - delta) for s >= 1
    (no prime-sum saving). The zero may pick any detector length s >= t, so the short count becomes
    sup_{s >= t} min(separate(s), mixed(s)).
"""
import numpy as np
from scipy.optimize import minimize_scalar
from joint import mobius

# ---- (1)
mu, _ = mobius(4_000_000)
print("(1) diagonal of the mixed second moment: sum c(n)^2 / (N2 * sum_{a~N1} mu(a)^2)")
for N1, N2 in [(1000, 30), (10000, 100), (20000, 283), (100000, 100), (1000000, 3), (200000, 30), (3000, 3000), (300, 300)]:
    a = np.arange(N1 + 1, 2 * N1 + 1)
    ma = mu[a].astype(np.int32)
    c = np.zeros(4 * N1 * N2 + 1, dtype=np.int32)
    for b in range(N2 + 1, 2 * N2 + 1):
        c[a * b] += ma          # a*b distinct for fixed b
    diag = (c.astype(float) ** 2).sum()
    print(f"   N1={N1:8d} N2={N2:5d}: ratio = {diag / (N2 * (ma != 0).sum()):.4f}")

# ---- (2)
alpha = 5 / 6
def sep(s, d, x, kappa):
    FI = lambda r: r + x * (1 - r)
    FS = lambda m: 2 * m + 2 * x * (1 - 2 * m) / (6 * kappa)
    rs = np.linspace(s - 0.5, min(s, 1.0), 4001)
    return 1 - d * np.minimum(FI(rs), FS(s - rs)).max()

def mix(s, d):
    return max(s, 1.0) - d * s

def R(d, x, kappa, use_mix):
    def short(t):
        if not use_mix:
            return sep(t, d, x, kappa)
        ss = np.linspace(t, 1.5, 301)
        return max(min(sep(s, d, x, kappa), mix(s, d)) for s in ss)
    worst = lambda t: max(short(t), 1 - alpha + (alpha - d) * t)
    return minimize_scalar(worst, bounds=(1, 1.5), method="bounded", options={"xatol": 1e-7}).fun

k = 0.74991
print("\n(2) count exponent R(delta, x): separate moments vs adding the mixed second moment")
print("   delta   x   | separate | +mixed  | gain")
for d, x in [(0.38858, 0.5), (0.38858, 0.4), (0.38858, 0.25), (0.38858, 0.0), (0.3, 0.5), (0.5, 0.5), (0.2, 0.0)]:
    r0, r1 = R(d, x, k, False), R(d, x, k, True)
    print(f"   {d:.4f} {x:.2f} | {r0:.5f} | {r1:.5f} | {r0 - r1:+.5f}")

# ---- (3) a mixed moment that beats the large sieve by U^-eta at every length s in [1, 1.5]:
#      sum|MS|^2 <~ (U + U^s) U^-eta  ->  mixed count exponent max(s,1) - delta*s - eta
print("\n(3) critical class: R with a mixed second moment saving U^-eta over the large sieve")
print("   eta   | R(0.38858, 1/2) | record theta via 049 slope -0.153 per unit of R? (dB ~ 0.153*dR)")
d, x = 0.38858, 0.5
R0 = R(d, x, k, False)
for eta in [0.0, 0.01, 0.02, 0.025, 0.03, 0.05, 0.1, 1.0]:
    def short(t, eta=eta):
        ss = np.linspace(t, 1.5, 301)
        return max(min(sep(s, d, x, k), mix(s, d) - eta) for s in ss)
    worst = lambda t: max(short(t), 1 - alpha + (alpha - d) * t)
    Rn = minimize_scalar(worst, bounds=(1, 1.5), method="bounded", options={"xatol": 1e-7}).fun
    print(f"   {eta:5.3f} | {Rn:.5f} (dR = {Rn - R0:+.5f})")
