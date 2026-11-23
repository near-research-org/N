# 094 — Step 5: Hodge index on the square, by Grothendieck's proof

Map the proof of Hodge index, not the function: over finite fields Hodge index never uses the zeta
function. It is a theorem about surfaces (Hartshorne V.1.9), and RH follows only when it meets step
1's count (091, W7–W8). Read against [091](../091-weil-steps/README.md) and
[093](../093-square/README.md).

## N1 statement

`hodge.index` (`hodge.n1`): for a curve D on the square that meets home + mirror with total degree 0
(D·H = 0), D·D > 0 is impossible. On the square's pairing (093) that is Weil positivity for the
curves meeting neither fibre, which is step 5.

## N proof: Grothendieck's argument

Suppose D·H = 0 and D·D > 0. Put H' = D + nH. Then D·H' = D·D > 0, and H' is ample for large n.
Riemann–Roch makes some mD effective. An effective curve meets the ample H with positive degree, but
(mD)·H = m(D·H) = 0. Contradiction.

| law | over finite fields | birth universe square | status |
| --- | --- | --- | --- |
| Perp: D·H = 0 | D·(F₁ + F₂) = 0 | f̂(0) + f̂(1) = 0 on the pole terms; Connes–Consani's setting is both zero | **exists** (093, 084) |
| Twist: D·H' = D·D + n D·H | bilinearity | bilinearity of Weil's pairing, once the fibres are elements of it | **exists** for curves; fibres enter as the pole functionals |
| Scale: (mD)·H = m(D·H) | bilinearity | same | **exists** |
| 5.3 AmpleT: D + nH ample for large n | Nakai's criterion | H and D + nH (n large) numerically ample on the cone of graphs and fibres (`Ample.lean`, `Twist.lean`; the bound from Chebyshev) | **done on that cone** |
| 5.1 Grow: Riemann–Roch on the square | h⁰(mD) + h⁰(K − mD) ≥ m² D·D/2 − O(m) | on the line: h⁰ = log θ (van der Geer–Schoof, real-valued; 057 `seeTheta_self_dual`) and integer-valued dimensions (Connes–Consani, Riemann–Roch for Spec ℤ). On the square, with D·D Weil's pairing: none | **missing** |
| 5.2 Eff: effective ⇒ positive degree on ample | h⁰ is a dimension | h⁰ real-valued; no effective curves on the square | **missing** |
| Clash | arithmetic | arithmetic | **exists** |

The N1 kernel checks the argument (logic only): 5 theorems, `hodge.case.pos`, `hodge.case.neg`,
`hodge.index`.

```sh
N1_PATH=src/iterations/094-hodge-index python3 N/src/lang/n1.py check hodge
```

## What remains

Step 5 = 5.1 Riemann–Roch on the square ([095](../095-riemann-roch/README.md)), 5.2 effectivity,
5.3 ampleness.


Three laws, all about the square as a surface: ampleness (AmpleT), Riemann–Roch with D·D equal to
Weil's pairing (Grow), and effectivity (Eff). A θ-sum over pairs of ticks satisfies a 2D
Riemann–Roch by Poisson summation, but its intersection numbers are not Weil's pairing; supplying
that link is the open part. With the three laws, 094 gives step 5 and 091 gives the birth-universe
inequality.

## 5.3 and 5.2: the parts in hand

### 5.3 Ampleness: H is positive on itself and on every graph

The square's curves are D_f = ∫ f(λ) Ψ_λ d*λ, with Ψ_λ the graph of growing by λ (093; Connes–Consani,
arXiv:1805.10501, eq. (14)). The fibres are F₁ (home) and F₂ (mirror), and H = F₁ + F₂.

- **Graphs against the fibres:** Ψ_λ · F₁ = 1 (codegree) and Ψ_λ · F₂ = λ (degree), as Γ_F · F₁ = 1,
  Γ_F · F₂ = q on C × C. So D_f · F₁ = ∫ f d*λ and D_f · F₂ = ∫ f(λ) λ d*λ, and D_f · H = 0 is the pair of
  conditions in their eq. (12), our Perp.
- **H on every graph:** H · Ψ_λ = 1 + λ > 0 for every λ > 0.
- **H on itself:** the fibres are not of the form D_f, so Weil's pairing does not assign them
  intersections; extended as on C × C (F₁² = F₂² = 0, F₁ · F₂ = 1), H · H = 2 > 0. This is a
  definition of the extension, not a theorem about the pairing.

**Numerical ampleness, Lean-checked (`Ample.lean`, standard axioms).** Take the effective curves to be
the nonnegative combinations a F₁ + b F₂ + Σ cᵢ Ψ_{λᵢ} (λᵢ > 0), the curves Weil's argument uses.
Then H·E = a + b + Σ cᵢ (1 + λᵢ) (`dotH_eq`), H·E > 0 for every nonzero effective E (`dotH_pos`),
and H·H = 2 > 0 (`H_sq`): Nakai–Moishezon's numerical test holds on this cone.

What stays open: (i) that these are all the effective curves (5.2, which needs h⁰ on the square);
(ii) 094's AmpleT, D + nH ample for large n when D·H = 0, which needs a bound
|D_f · E| ≤ C_f (H·E) on effective E for the smooth curves D_f.

### 5.3 The twist: D + nH ample for large n

**The bound.** Conventions (Connes–Consani, arXiv:1805.10501 §3.1): D_f = ∫ f(μ) Ψ_μ d*μ with f smooth,
supported in [a, b] ⊂ (0, ∞); Ψ_μ ∗ Ψ_ν = Ψ_{μν}; D·D' = ⟨D ∗ D̃', Δ⟩, where ⟨Ψ_u, Δ⟩ is the
distribution N(h) = Σ_n Λ(n) h(n) + ∫_1^∞ (u² h(u) − h(1))/(u² − 1) d*u + c h(1), c = ½(log π + γ).
The transpose Ψ̃_λ = λ Ψ_{1/λ} swaps degree and codegree, as the transpose of Frobenius's graph does
on C × C (taken from that analogy). Then

    D_f · Ψ_λ = λ · N(h_λ),     h_λ(ν) = f(λν), supported in [a/λ, b/λ].

1. **Births.** Σ_n Λ(n) f(λn) runs over n ≤ b/λ, so |λ Σ| ≤ λ ‖f‖∞ ψ(b/λ) ≤ A b ‖f‖∞ by Chebyshev,
   ψ(x) ≤ A x: from set.mm `chtub` (θ(N) < log 2 · (2N − 3)) and `chpub` (ψ ≤ θ + √x log x), checked
   by N1's kernel (`chebyshev-receipt.json`: 7,683 theorems, 0 failed).
2. **Ruler.** For λ > b the support of h_λ lies below 1, so the integral and h_λ(1) vanish. For λ ≤ b:
   on u > 2 the integrand is at most (4/3)|h_λ(u)| + |f(λ)|/(u² − 1), and ∫ |h_λ| d*u = ∫ |f| d*u;
   on 1 ≤ u ≤ 2, |u² h(u) − h(1)| ≤ (u² − 1)‖f‖∞ + (u − 1) λ ‖f'‖∞. So |λ · ruler| ≤ λ (C₁ + C₂ b).
3. **Home.** |λ c f(λ)| ≤ |c| ‖f‖∞ λ.

So **|D_f · Ψ_λ| ≤ C_f (1 + λ)** with C_f depending on ‖f‖∞, ‖f'‖∞, ∫|f| d*u and the support. The
fibres: D_f · F₁ = ∫ f d*μ and D_f · F₂ = ∫ f μ d*μ, both bounded by C_f. Written proof (N steps
above, laws named); the Chebyshev input is kernel-checked.

**The ampleness test for D + nH, Lean-checked** (`Twist.lean`, built on `Ample.lean`, standard
axioms). With |D·F₁|, |D·F₂| ≤ C and |D·Ψ_λ| ≤ C(1 + λ):
- `twist_pos`: for n > C, (D + nH)·E > 0 for every nonzero effective E;
- `twist_sq`: with D·H = 0, (D + nH)² = D² + 2n² > 0 once n² > −D²/2.

**5.3 is done**, on the cone of graphs and fibres: H is ample there (`dotH_pos`, `H_sq`) and so is
D + nH for large n (`twist_pos`, `twist_sq`), for every smooth curve D_f. It still assumes that cone is
all the effective curves (5.2) and takes the transpose rule from the C × C analogy.

### 5.2 Effectivity: on the curves C_p it holds

On each periodic orbit C_p (step 1's birth p), Connes–Consani, "The Scaling Site" (arXiv:1507.05818):

- **Positive degree is effective.** Thm 6.7(i): deg D ≥ 0 gives Dim_R H⁰(D) = deg D. For deg D > 0,
  H⁰(D) has a nonzero section f, so D + (f) ≥ 0: D is equivalent to an effective divisor.
- **Degree 0.** Thm 6.5: (deg, χ) identifies divisor classes with R × ℤ/(p − 1)ℤ, so a degree-0
  divisor is equivalent to an effective one (the zero divisor) exactly when χ(D) = 0.
- **Toward the square:** their tropical descent (arXiv:1805.10501, Thms 3.1–3.2) is the proposed
  tool for lifting existence of sections to effectivity on the square.

What stays open: effectivity for curves on the square, which needs h⁰ there.

## Status

Grothendieck's argument, checked by the N1 kernel with AmpleT, Grow and Eff as named holes. Step 5
and RH remain unproved here.
