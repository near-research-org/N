# 106 — The first birth: Weil positivity across the prime 2 (proved)

**Theorem.** For every test function f supported in [3^(−1/2), 3^(1/2)], Weil's quadratic functional
is nonnegative:

    W(f ⋆ f̃) = 2 Re(A B̄) + (1/2π) ∫ |F(t)|² Ψ(t) dt ≥ 0,
    Ψ(t) = Re ψ(¼ + it/2) − log π − √2 log 2 · cos(t log 2),

with F(t) = ∫ f(u) e^(itu) du in log scale (f supported in [−a, a], a = ½ log 3), mirror A = F(i/2) and
home B = F(−i/2). This is the explicit formula's right-hand side for k = f ⋆ f̃ exactly as Zeta23 states
it (`EF.literatureRHS`: h(i/2) + h(−i/2) = 2Re(AB̄); the prime sum with only n = 2 inside the reach,
Λ(2)·2^(−½)(k(log 2) + k(−log 2)) = (1/2π)∫|F|² √2 log 2 cos(t log 2); the Gamma term = (1/2π)∫|F|²·2θ').
`NWeilBridge.pair_explicit_formula` (093, N1 package) equates it with the sum over ζ's zeros. So this
is the first rung of step 5 past the no-birth range (Yoshida, L ≤ √2): **positivity across the first
birth.**

## Proof

Reduction theorem (104) and rigorous Arb certificates (`cert_rung.py`; runs in `runs.txt`; about 10 s).

**Lower form.** Re ψ(¼ + iy) increases in |y|, so Ψ ≥ c_T := Re ψ(¼ + 50i) − log π − √2 log 2 for |t| ≥ 100,
and M ≥ M_T = c_T + K_T (105). In Legendre bases of orders < 127 (64 even, 63 odd functions), K_T's block
is computed by rigorous Gauss–Legendre with Bernstein-ellipse error bounds (≤ 6.5·10⁻²¹ per entry); the
rest of K_T has Hilbert–Schmidt norm ≤ 9·10⁻²⁸.

**Odd sector** (home–mirror term −2A²):
- **(i′)** c_T I + K_PP − 0.014 I is positive definite: exact Sylvester on the dyadic midpoints, all 63
  minors > 0. So M_o ≥ 0.014.
- **(ii′)** M_o ≥ M_T ≥ X − ‖E‖ with X ≥ 0.014, so ⟨a, M_o⁻¹a⟩ ≤ ⟨a, X⁻¹a⟩/(1 − ‖E‖/0.014). This gives
  2⟨a, M_o⁻¹a⟩ ≤ 0.99945 < 1 (interval solve, ‖a_odd‖² = sinh a − a exactly).
- By Lemma 2 (104), Weil's form is positive on odd functions.

**Even sector** (home–mirror term +2A²):
- Two exact Jacobi sign counts (Bareiss leading minors of c_T I + K_PP ∓ 0.0008 I) show the block has
  exactly one eigenvalue < −0.0007 and all others > 0.0007. With ‖E‖ (Weyl), the same holds for M_T,e:
  exactly one negative eigenvalue, and invertible.
- **(i)** λ₂(M_e) ≥ λ₂(M_T,e) ≥ 0.0008 − ‖E‖. Also M(1_I) = −2.3408… < 0 (closed form through χ₂ and
  Ti₂), so M_e has exactly one negative eigenvalue.
- **(ii) via the lower form.** Q_e = M_e + 2A² ≥ M_T,e + 2A² =: Q_T,e. By Lemma 1 (104) applied to M_T,e,
  Q_T,e ≥ 0 ⇔ 1 + 2⟨a, M_T,e⁻¹a⟩ ≤ 0. Certified: 1 + 2⟨a, M_T,e⁻¹a⟩ ∈ [−3.7229530992·10⁻⁸ ± 4.8·10⁻¹⁹]
  (interval solve; ‖a_even‖² = sinh a + a exactly; the tail's effect bounded through ‖X⁻¹‖, ‖(X+E)⁻¹‖).
- So Weil's form is positive on even functions.

The sectors are invariant and their cross terms vanish (the reflection preserves M, swaps A and B), so
Weil's form is ≥ 0 on all of L²(−a, a). In fact it is positive definite, since both margins are strict. ∎

## Checks (`runs.txt`)

| run | (i′) | (i) | (ii′) | even sector (ii) |
| --- | --- | --- | --- | --- |
| 192 bits, T = 100, orders < 127 | ✓ ≥ 0.014 | ✓ λ₂ ≥ 0.0008 | ✓ 0.99945 | ✓ −3.7230·10⁻⁸ |
| 256 bits, same | ✓ | ✓ | ✓ | ✓ −3.7230·10⁻⁸ |
| 192 bits, T = 120, orders < 151 | ✓ | ✓ | ✓ 0.99943 | ✓ −3.8573·10⁻⁸ |
| **control: birth removed** | **fails** (0/63) | ✓ | **fails** | **fails: +0.189** |

The control removes the birth's term: space alone is known not to be positive at L² = 3 (it stops at
L² ≈ 2.27), and the certificate correctly fails there. The tighter run moves the even value toward the
unrestricted −4.25·10⁻⁸ (103, 104).

## What it rests on

- The explicit formula's right-hand side as stated in Zeta23 (`EF.literatureRHS`), matched term by term
  above; its equality with the zero side is the Lean theorem `NWeilBridge.pair_explicit_formula`.
- Standard theorems: the series for ψ, Plancherel, Gauss quadrature in a Bernstein ellipse (Trefethen,
  ATAP 19.3), |j_n(x)| ≤ xⁿ/(2n+1)!! and |Φ_n(z)| ≤ √(2a) e^(a|Im z|), Weyl's inequality, Sylvester's
  criterion, Jacobi's sign rule, the min–max principle, operator monotonicity of the inverse, and Lemmas
  1–2 of 104.
- The correctness of Arb (python-flint 0.9) for ball arithmetic, Legendre roots, digamma, ₀F₁ and
  interval linear solves.

## Context

Connes–Consani observed this numerically (smallest eigenvalue below 6·10⁻⁸ at L² = 3, 084). Zhu (2026,
unrefereed, 084) claims a certified computation for a larger window (support up to 0.8, which includes
the births 3 and 4). This proof is independent and uses a different mechanism: a lower symbol beyond a
cutoff, plus the exact rank-one reduction of 104. The semilocal Sonin route fails at this birth (101).

```sh
uv run --with python-flint python -I src/iterations/106-first-birth/cert_rung.py 192 100 127 40 1
```

## Status

**Proved** (computer-assisted, rigorous): Weil positivity for all test functions supported in
[3^(−1/2), 3^(1/2)]: step 5's first rung past the no-birth range. Each further birth is a further rung;
all births together is RH. RH is not proved here.
