# nyman: the Nyman–Beurling / Báez-Duarte door

**Bottom line.** This is not progress on RH. Three things came out of it:

- **Lean.** Exact floor identities, standard axioms, no `sorry`. The main one says
  that a combination of chain cutoffs is the walk of the fold of its coefficients.
  It forces Möbius coefficients, and it pins down the sharp-Möbius error exactly.
- **Numerics.** The optimal distance d_N² for N ≤ 5000, checked two independent ways.
  d_N²·log N stays within about ±4% of Burnol's constant.
- **One clean negative.** No glyph-motivated coefficient choice (Liouville, stacking,
  see-through components, level weights) beats the Möbius mollifier. The one
  apparent gain is matched by random vectors with the same number of free parameters.

## Setup (conventions)

- ρ_k(x) = {1/(kx)} in L²(0,∞), and χ = 1_(0,1].
- We approximate χ by f_a = −Σ_{k≤N} a_k ρ_k. The minus sign makes a ≈ μ, because
  the Mellin transform of ρ_1 is −ζ(s)/s.
- d_N² = min_a ‖χ − f_a‖² = 1 − bᵀA⁻¹b, where:
  - b_k = ⟨χ, ρ_k⟩ = (log k + 1 − γ)/k;
  - A_{hk} = ⟨ρ_h, ρ_k⟩ is given by **Vasyunin's formula**: for coprime h, k,
    A = (log 2π − γ)/2·(1/h + 1/k) + (k − h)/(2hk)·log(h/k) − π/(2hk)·(V(h,k) + V(k,h)),
    with V(h,k) = Σ_{m<k} {mh/k} cot(πm/k), and A_{gh,gk} = A_{h,k}/g.
- **Check 1.** Vasyunin's formula matches exact piecewise quadrature to about 1e-9
  ([gram.py](gram.py)).
- **Check 2.** The Gram-matrix distances match, to every printed digit, an
  independent evaluation that uses the exact decomposition below summed over the
  integers up to 2–4·10⁶ ([split.py](split.py)).
- One Cholesky factorisation gives every d_N, N ≤ 5000, at once, because
  d_N² = 1 − Σ_{i≤N} y_i² with y = L⁻¹b. The smallest eigenvalue is 3.8e-7, so float64
  is adequate.
- Scripts: [dist.py](dist.py) (about 5.5 minutes for N = 5000; writes A_5000.npy
  (200 MB) and d2opt_5000.npy).
- Run with `uv run -q --with numpy --with scipy python -B <script>`.

## 1. Numerics: optimum vs Burnol

Burnol's constant is C = Σ_ρ m(ρ)²/|ρ|² = 2 + γ − log 4π = 0.046191 if all zeros are
simple. His theorem (unconditional) is liminf d_N² log N ≥ C. Bettin–Conrey–Farmer
(BCF, arXiv 1211.5191) prove, under RH plus Σ 1/|ζ'(ρ)|² ≪ T^(3/2−δ), that the
mollifier a_k = μ(k)(1 − log k/log N) achieves ~C/log N. Values below are
dist²·log N ([coeffs.out](coeffs.out), [optimum.out](optimum.out)).

| choice of a_k | N=100 | 500 | 1000 | 2000 | 5000 |
|---|---|---|---|---|---|
| optimum (least squares) | 0.0469 | 0.0461 | 0.0453 | 0.0465 | 0.0452 |
| μ(k), sharp | 0.678 | 0.471 | 0.374 | 0.506 | 0.356 |
| μ(k)(1−x), x = log k/log N [BCF] | 0.822 | 0.615 | 0.562 | 0.513 | 0.463 |
| μ(k)(1−x²) | 0.115 | 0.077 | 0.072 | 0.068 | 0.064 |
| μ(k)P(x), best P of degree 6 | 0.059 | 0.054 | 0.054 | 0.053 | 0.051 |

- **The optimum.** d_N²·log N stays in [0.0442, 0.0479] for 100 ≤ N ≤ 5000, and it is
  below C at 79% of N in [1000, 5000]. Burnol's bound is a liminf with an o(1), so
  values below C at finite N do not contradict it. The fitted second-order term is
  small and negative, about −0.009/log²N at N = 5000.
- **The BCF choice is about 10× worse than its asymptotic at these N.** Precisely,
  d²(BCF) = C/log N + K/log²N with **K = 3.55 ± 0.02**. This holds from N = 100 to
  5000: the value log N·(d² log N − C) is 3.572, 3.539, 3.560, 3.543, 3.547 at
  N = 100, 300, 1000, 3000, 5000 ([secondary.out](secondary.out)). This is consistent
  with Landreau–Richard's plots, which BCF cite.
- **Where K comes from.** It tracks V'(0). The family V_a = 1 − x + a·x(1 − x) has
  excess ≈ 0 at V'(0) = 0 (a = 1), and the leading term is consistent with
  C·∫V'². This is checked numerically; for general V it is a heuristic. Taking
  ∫V'² as the leading cost, the linear V only wins once log N ≳ 3K/C ≈ 210,
  that is N ≳ 10⁹¹. For every N one can compute with, a flat start (V'(0) = 0) is
  better.
- **Mechanism.** V'(0) ≠ 0 leaves a drift D = Σ a_k/k ≈ 1/log N (see §2). Moving
  a_1 alone to kill the drift halves the BCF excess ([drift.out](drift.out)).

## 2. Glyph reformulation (all exact, proved in Lean)

[Nyman.lean](Nyman.lean) is built by [build.sh](build.sh), which first compiles
041's `SquaresUnmatched` from source into ./build. It uses standard axioms only
(propext, Classical.choice, Quot.sound) and has no `sorry`.

| theorem | statement |
|---|---|
| `floor_comp_eq_fold_walk` | Σ_{k≤N} a_k ⌊n/k⌋ = Σ_{m≤n} Σ_{d∣m} a_d for n ≤ N: **a combination of chain cutoffs is the walk of the fold a∗1** |
| `floor_comp_eq_trunc_fold_walk` | the same for every n and any commutative ring, with the fold truncated at d ≤ N |
| `moebius_floor_eq_one` | Σ_{k≤N} μ(k)⌊n/k⌋ = 1 for 1 ≤ n ≤ N (also recoverable from Mathlib's `sum_Ioc_mul_zeta_eq_sum`) |
| `floor_comp_one_forces_moebius` | if Σ_{k≤N} a_k⌊n/k⌋ = 1 for all 1 ≤ n ≤ N, then a_k = μ(k) for all k ≤ N |
| `liouville_floor_eq_sqrt` | Σ_{k≤N} λ(k)⌊n/k⌋ = ⌊√n⌋ for n ≤ N: direction coefficients give the square scale, not the indicator |
| `moebius_floor_real`, `moebius_fract` | real y with 0 ≤ y < N+1: Σ μ(k)⌊y/k⌋ = [1 ≤ y], and Σ μ(k){y/k} = y·m_N − [1 ≤ y], where m_N = Σ_{k≤N} μ(k)/k |
| `sharp_moebius_error` | for x > 1/(N+1): χ(x) − f_μ(x) = m_N/x **exactly** |
| `fract_comp_eq_drift_sub_fold` | for any real a and y ≥ 0: Σ_{k≤N} a_k{y/k} = y·D_a − W_a(⌊y⌋), where D_a = Σ a_k/k and W_a is the truncated fold walk |

**What the criterion says in N.** Put y = 1/x. Then `fract_comp_eq_drift_sub_fold`
gives (the integration step is elementary and was not formalised):

  ‖χ − f_a‖² = D_a² + ∫_1^∞ (1 + D_a·y − W_a(y))² dy/y².

So RH ⇔ for every ε there are coefficient words a below some cutoff N such that two
things hold:

1. the net slope (drift) D_a is small;
2. the walk W_a of their fold stays near the blank (the value 1) along the whole
   chain, in the measure dy/y².

Read this way, the d of ⌊N/d⌋ is the composition and the cutoff is the chain.

**The cutoff wall, sharpened.**

- Being exact on the chain (W_a = 1 on [1, N]) *forces* a = μ
  (`floor_comp_one_forces_moebius`).
- Then the error on (1/(N+1), ∞) is exactly m_N/x (`sharp_moebius_error`). That
  gives ‖χ − f_μ‖² ≥ (N+1)·m_N², with equality on that range; the numerics confirm
  the integration.
- For this to tend to 0, the class walk's harmonic sum would need m_N = o(N^(−1/2)).
  That is stronger than RH, and it is not seen numerically: sharp dist² is 0.04–0.26
  and does not decrease.
- So exactness on the chain costs the class walk over the whole chain. Every
  convergent choice has to give up exactness and let the fold deviate.

**Where the optimal error lives** ([split_opt.out](split_opt.out)). Split at the
cutoff y = N+1 and scale by log N:

- on the chain, the error grows from 0.029 to 0.035;
- beyond the cutoff, it falls from 0.018 to 0.0097, roughly 0.083/log²N;
- the drift is −0.002.

So empirically (5 points, heuristic) the whole Burnol constant sits on the chain
below the cutoff, and the overshoot beyond the cutoff is lower order.

## 3. Glyph-motivated coefficients: none beat Möbius

All values are dist²·log N ([coeffs.out](coeffs.out), [seethrough.out](seethrough.out),
[controls.out](controls.out)).

| choice | N=1000 | N=5000 | verdict |
|---|---|---|---|
| λ(k)(1−x) (direction instead of class) | 1.69 | 3.08 | grows; this fails, as predicted (ζ·Σλ ≈ ζ(2s), not 1) |
| best multiple of λ(1−x) | 1.68 | 2.49 | fails |
| stacking (λ·w) ∗ (μ on UU, ·w), weights split over the factors | 1.08 | 1.00 | much worse than BCF: the split weights do not equal the weight of the product |
| stacking with short squares UU ≤ √N | 1.63 | 2.20 | fails |
| μ(k)·(1 − Ω(k)/K), best K (sizeless, level-only weight) | 0.76 | 2.06 | fails: the weight must see size (log k), i.e. the chain |
| μP₆(x) + (λ−μ)Q₃(x) (see-through component) | 0.0503 | 0.0489 | better than μP₆ (0.0536, 0.0511) ... |
| μP₆(x) + random ±1 on non-squarefree k, ·Q₃(x) | 0.0498 | 0.0493 | ... but random vectors gain the same. **The see-through gain is just extra parameters, not arithmetic.** |

- **What the optimum looks like.** Its coefficients are μ(k)V(x) with a flat start:
  V ≈ 0.98, 0.94, 0.84, 0.74, …, 0.19 on bins of x. They also carry about 5% of their
  energy on non-squarefree k, with no simple p²m or λ pattern ([optshape.py](optshape.py)).
- **What the glyph structure does.** The fold and the stacking explain *why* Möbius
  is forced, which is the exact statements of §2. They do not supply better
  coefficients at fixed N.
- **What does help.** Size-based shape tuning: V'(0) = 0, and polynomial V.

## 4. Where RH enters, and what is provable

- **The inequality RH needs, for all N.** For some explicit a^(N) supported on
  [1, N]:

    D² + ∫_1^∞ (1 + D·y − W(y))² dy/y² → 0.

  By Plancherel this is (1/2π)∫|1 − ζA_N(1/2+it)|² dt/(1/4+t²) → 0. It is equivalent
  to RH (Báez-Duarte). A zero with Re ρ > 1/2 keeps every such distance bounded
  below (Nyman/Beurling), because 1 − ζA_N takes the value 1 at ρ. So no
  unconditional zero-free *region* short of Re s > 1/2 can make d_N → 0.
- **Provable or proved:**
  - all the exact identities of §2 (Lean);
  - Vasyunin's formula and b_k (classical; checked numerically here, not in Lean);
  - the lower bounds: Burnol's unconditional liminf, and the sharp-Möbius bound
    (N+1)m_N², whose pointwise identity is in Lean.
  - **Not provable without RH:** any upper bound d_N → 0.
- **The L^p dictionary (literature, not new, not in Lean).** By Beurling (1955), the
  span is dense in L^p(0,1) ⇔ ζ has no zeros with Re s > 1/p. So the walk exponent θ
  of 047 corresponds to p = 1/θ. The 7/8 zero-free half-plane cited in 047 would
  give density in L^(8/7). RH is p = 2. Báez-Duarte's dilation-restricted version in
  L^p was not checked.

## Single most promising next step

Make the empirical split of §2 rigorous, or refute it. The claim is that the
optimum's overshoot beyond the cutoff is O(1/log²N), so that Burnol's constant
lives entirely on the chain [1, N].

- If true, the criterion reduces to a finite, chain-internal least-squares problem:
  fold walk W_a against 1 + D·y on [1, N], plus a lower-order tail.
- Its Gram matrix is explicit in integers: on each step [n, n+1), the integral is
  c²(1/n − 1/(n+1)) + 2cD·log(1 + 1/n) + D².
- That gives a glyph-native object on which to try to prove a 1/log N upper bound
  under RH and see exactly which estimate fails without it.
- This is a reformulation target, not a road to an unconditional result.

## Status

Historical Lean floor identities and numerical least-squares records.
The required uniform approximation rate remains unproved.
