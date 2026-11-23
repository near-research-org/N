# 105 — Condition (i′) proved: the odd sector at the first birth

**Theorem.** Let a = ½ log 3 (the end of the first step, L² = 3). For every odd real h supported in
[−a, a] (in the form domain),

    M(h) = (1/2π) ∫ |H(t)|² Ψ(t) dt ≥ 0.014 ‖h‖²,
    Ψ(t) = Re ψ(¼ + it/2) − log π − √2 log 2 · cos(t log 2),

that is, Weil's form without home and mirror is positive on odd functions. Since the form for a smaller
reach is the restriction of this one, the same holds for every a ≤ ½ log 3. This is condition **(i′)**
of the reduction theorem ([104](../104-reduction/README.md)).

## Proof

Computer-assisted, in Arb ball arithmetic (python-flint 0.9, 128 bits): every number is an interval
guaranteed to contain the true value. Script: `cert_odd.py`; output: `cert_odd.txt`.

1. **A lower form.** Re ψ(¼ + iy) increases in |y|: in ψ(z) = −γ + Σ_{k≥0} (1/(k+1) − 1/(k+z)), each
   −Re 1/(k + ¼ + iy) = −(k+¼)/((k+¼)² + y²) increases in y². With cos ≤ 1, Ψ(t) ≥ c_T for |t| ≥ T, where
   c_T = Re ψ(¼ + iT/2) − log π − √2 log 2. By Plancherel, M ≥ M_T := c_T + K_T, with
   K_T(h) = (1/2π) ∫_{−T}^{T} |H|² (Ψ − c_T) dt. Here T = 100 and c_T = 1.78703…
2. **The computed block.** In the odd orthonormal Legendre basis φ_n of L²(−a, a),
   Φ_n(t) = √((2n+1)/(2a)) · 2a · iⁿ j_n(at), and
   K_mn = (1/π) ∫_0^T (Ψ − c_T) v_m v_n dt with v_n = (−1)^((n−1)/2) √((2n+1)/(2a)) 2a j_n(at),
   j_n(x) = xⁿ/(2n+1)!! · ₀F₁(; n + 3/2; −x²/4). The 63 × 63 block (odd n < 127) is computed by
   40-point Gauss–Legendre on 100 unit panels, with Arb's rigorous nodes and weights. The error per panel
   is at most h·(64/15)·M·ρ^(−80)/(ρ² − 1) (Trefethen, *Approximation Theory and Approximation Practice*,
   Thm 19.3), with ρ = 2 and M ≥ sup |integrand| on the panel's Bernstein ellipse. That ellipse has
   |Im t| ≤ 0.375 < ½, so it misses the poles of ψ(¼ ± it/2), which sit at |Im t| ≥ ½.
   - M is bounded by covering each ellipse boundary with 64 balls, evaluating the continued Ψ − c_T there
     (maximum modulus: sup ≤ 18.0), and using |Φ_n(z)| ≤ √(2a) e^(a|Im z|) (Cauchy–Schwarz on
     ∫ φ_n e^(izu)).
   - Error per entry ≤ 5.6·10⁻²², added to every entry as a ball.
3. **The rest of the operator.** Using |j_n(x)| ≤ xⁿ/(2n+1)!!, |Φ_m| ≤ √(2a), and
   sup_{[0,T]} |Ψ − c_T| ≤ (Re ψ(¼ + iT/2) − ψ(¼)) + 2√2 log 2 ≤ 10.1, the entries with an order ≥ 127 have
   Hilbert–Schmidt norm ‖E‖ ≤ 8.8·10⁻²⁸. The infinite sum is bounded by a geometric tail.
4. **Positive definiteness, exactly.** A = c_T I + K_PP − 0.014 I is a box of balls. Its exact dyadic
   midpoint matrix, symmetrized, minus 2ρ I with ρ ≥ ‖A − mid‖₂ (Frobenius norm of the radii,
   ρ ≈ 1.6·10⁻¹⁵), is shown positive definite by Sylvester's criterion: all 63 leading principal minors
   are positive, computed exactly with fraction-free (Bareiss) integer elimination. By Weyl's inequality,
   every matrix in the box, in particular the true block, has λ_min > 0.014. (Cholesky in ball
   arithmetic was tried first and failed from radius blow-up; the exact check avoids it.)
5. **Conclusion.** For odd h with Legendre coefficients x:
   M(h) ≥ c_T‖x_Q‖² + x_Pᵀ(c_T + K_PP)x_P − ‖E‖‖x‖² ≥ (0.014 − ‖E‖)‖h‖², since c_T > 0.014. ∎

## Controls (`controls.txt`)

| T | odd orders | Gauss nodes | δ asked | result |
| --- | --- | --- | --- | --- |
| 100 | 63 | 40 | 0.014 | **certified** |
| 120 | 75 | 48 | 0.0142 | **certified** |
| 100 | 63 | 40 | 0.0145 (above λ_min(M_100) ≈ 0.01415) | fails: 6 of 63 minors positive |

The failing control shows the check is not vacuous. The certified bounds rise toward the unrestricted
value (≈ 0.0151, 103/104) as T grows.

## What it rests on

- Weil's form at the first step in the form 2AB + (1/2π)∫|H|²Ψ, as derived in 084 §1.1 (Weil's explicit
  formula in Bombieri's normalization; reproduced numerically in 102–103 against Connes–Consani's values).
- Standard theorems: monotonicity of Re ψ along vertical lines, Plancherel, Gauss-quadrature error in a
  Bernstein ellipse, the spherical-Bessel bound, Weyl's inequality, Sylvester's criterion.
- The correctness of Arb and its python-flint bindings.

```sh
uv run --with python-flint python -I src/iterations/105-odd-sector/cert_odd.py 100 127 40 0.014
```

## Status

**(i′) proved** (computer-assisted, rigorous ball arithmetic; about 3 seconds). The other three conditions,
and with them the whole first-birth rung, are proved in [106](../106-first-birth/README.md) with the same lower form. RH is not proved here.
