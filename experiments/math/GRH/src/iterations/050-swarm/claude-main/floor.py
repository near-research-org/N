"""Why the 7/8 method stops at 13/15 even with the density hypothesis.
With R = 1 − δ (density hypothesis), the nonprincipal exponent becomes
  E = −1/4 + b/6 + 5ℓ/4 + δ(ℓx − ℓ/2 − b/2),
so for x ≤ 1/2 the worst class is δ → 0 (zeros just right of 1/2), giving
  −1/4 + b/6 + 5ℓ/4 ≤ 0  ⇒  ℓ ≤ 1/5 (b → 0⁺)  ⇒  B = 11/12 − ℓ/4 ≥ 13/15.
Check it symbolically and numerically, and locate which classes bind today."""
import sympy as sp
import numpy as np

b, l, d, x = sp.symbols("b l delta x")
h = (1 + b + 3 * l) / 2
E_dh = sp.expand(-sp.Rational(1, 4) + b / 6 + sp.Rational(5, 4) * l + (sp.Rational(1, 2) + l) * d
                 + l * x * d - h * d)
print("E under density hypothesis:", sp.collect(E_dh, d))
lmax = sp.solve(sp.Eq(E_dh.subs({d: 0, b: 0}), 0), l)[0]
print("ℓ cap at δ→0, b→0:", lmax, "  floor B =", sp.Rational(11, 12) - lmax / 4)

# Today (λ = 1, Liu's parameters): which classes are within 1e-3 of binding?
xi = 0.388583
kap = (18 * xi + 5) / (18 * xi + 9)
lv = (5 - 6 * xi) / (9 + 18 * xi)
bv = 8 * (3 * xi - 1) * (12 * xi**2 - 40 * xi + 15) / (9 * (2 * xi + 1) * (24 * xi**2 - 20 * xi + 5))
alpha = 5 / 6
D_ = np.linspace(1e-4, alpha, 800)[:, None]; X_ = np.linspace(0, 0.5, 101)[None, :]
c = 2 / (3 * kap); Dm = 3 - (1 + c) * X_; P = (2 - c * X_) * (1 - X_)
J = (alpha - D_) * Dm + D_ * P
R = 1 - D_ + (alpha - D_) * D_ * P / (2 * J)
hv = (1 + bv + 3 * lv) / 2
E = -0.25 + bv / 6 + 1.25 * lv + (0.5 + lv) * D_ + lv * X_ * D_ - hv * (1 - R)
print(f"Liu's point: b={bv:.5f} ℓ={lv:.5f} κ={kap:.5f}, max E = {E.max():.2e}")
for thr in [1e-4, 1e-3, 1e-2]:
    idx = np.argwhere(E > E.max() - thr)
    print(f"classes within {thr:g} of binding: δ ∈ [{D_[idx[:,0],0].min():.3f}, {D_[idx[:,0],0].max():.3f}],"
          f" x ∈ [{X_[0,idx[:,1]].min():.2f}, {X_[0,idx[:,1]].max():.2f}]")
print(f"low class δ→0 slack today: E(0) = {(-0.25 + bv/6 + 1.25*lv):.4f} (negative = slack)")
