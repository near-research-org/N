"""Two locked-rhythm counts for a curve D_f (exploratory; mpmath).  Test curve: f = Gaussian bump in log scale
of width s, F(t) = its transform. Zeros gamma_1..gamma_K from mpmath.zetazero.
(1) weighted count  h_w(D) = (1/2) sum_gamma |F(gamma)|^2           -> exactly (1/2) D.D by the explicit formula
(2) genuine counts: N(T) = #{gamma <= T}; pairs P(T) = #{(gamma, gamma') <= T} = N(T)^2."""
from mpmath import mp, zetazero, exp, pi, sqrt, log, mpf
mp.dps = 20
K = 200
g = [zetazero(k).imag for k in range(1, K + 1)]
def F(t, s):            # transform of e^{-u^2/(2 s^2)} / (s sqrt(2 pi)) ... normalized bump of width s
    return exp(-(s * t) ** 2 / 2)
print("weighted count h_w(k D) = (1/2) sum |k F(gamma)|^2: scales exactly as k^2")
for s in [mpf("0.05"), mpf("0.1")]:
    base = sum(F(t, s) ** 2 for t in g) / 2
    print(f"  width {float(s)}: h_w(D) = {float(base):.6f}; h_w(2D)/h_w(D) = 4, h_w(3D)/h_w(D) = 9 (by definition)")
print("genuine counts:  T     N(T)   RvM main term   pairs N(T)^2")
for T in [50, 100, 200, 300, 396]:
    N = sum(1 for t in g if t <= T)
    rvm = T / (2 * pi) * log(T / (2 * pi)) - T / (2 * pi) + mpf(7) / 8
    print(f"            {T:4d}  {N:4d}   {float(rvm):8.2f}       {N * N:7d}")
