# 104 — The reduction theorem at the first birth (proved)

102 claimed that Weil positivity across the birth 2 is exactly two conditions. That claim was not
proved, and it was incomplete: it covered only the even sector. This iteration states and proves the
complete reduction, with both sectors. It does **not** prove the conditions themselves (see Status).

## Setting

½ log 2 < a ≤ ½ log 3 (the first step: the only prime power with log n < 2a is 2). For real h on
I = [−a, a], H(t) = ∫ h(u) e^(itu) du, mirror A(h) = H(i/2) = ∫ h e^(−u/2), home B(h) = H(−i/2) = ∫ h e^(u/2).
By 084 (§1.1, Lemma 1), Weil's form is

    Q(h) = 2 A(h) B(h) + M(h),     M(h) = (1/2π) ∫ |H(t)|² Ψ(t) dt = J(h) + K(h) − C_∞‖h‖² − β⟨τh, h⟩,

with Ψ(t) = 2θ'(t) − β cos(t log 2), β = √2 log 2, J the jumps inside the reach, K the killing,
⟨τh, h⟩ = ∫_{−a}^{a−log 2} h(v) h(v + log 2) dv.

**F1 (M is a closed form with compact resolvent).** Ψ(t) ≥ log(2 + |t|) − C' for a constant C'
(2θ'(t) = log(|t|/2π) + O(t⁻²), and Ψ is bounded below near 0), so M(h) + c‖h‖² dominates
∫ |H|² log(2 + |t|) dt. A sequence bounded in that norm with supports in I has uniformly small
high-frequency tails (∫_{|t|>R} |H_n|² ≤ C/log(2 + R)) and, on |t| ≤ R, equicontinuous bounded
transforms (|H_n'| ≤ a‖h_n‖₁); by Arzelà–Ascoli and Plancherel it has an L²-convergent subsequence.
So the spectrum of M is discrete and bounded below.

**F2 (parity).** The reflection h(u) ↦ h(−u) preserves M and swaps A and B. So the even and odd
sectors are invariant, and on even h, A = B and the home–mirror term is **+2A²**; on odd h, A = −B and
it is **−2A²**. Write a_e, a_o for the vectors representing A on each sector (A(h) = ⟨a, h⟩).

## Two lemmas (rank-one perturbations)

**Lemma 1 (adding a positive rank-one term).** Let M be self-adjoint with discrete spectrum, bounded
below, and c > 0.
1. If M has two or more negative eigenvalues, M + c⟨a, ·⟩² is not ≥ 0.
2. If M has exactly one negative eigenvalue and 0 is not an eigenvalue, then
   M + c⟨a, ·⟩² ≥ 0 ⇔ 1 + c⟨a, M⁻¹a⟩ ≤ 0.

*Proof.* (1) Two negative eigenvectors span a plane; it meets the hyperplane a^⊥ in some h ≠ 0, where
the form equals M(h) < 0. (2) Put h* = M⁻¹a and s = ⟨a, h*⟩. If s ≠ 0, every h with ⟨a, h⟩ = t is
(t/s) h* + w with w ⊥ a, and M(h) = t²/s + M(w) (the cross term is 2(t/s)⟨a, w⟩ = 0). So the form is ≥ 0
iff M ≥ 0 on a^⊥ and t²(1/s + c) ≥ 0. Let λ₀ < 0, v₀ be the negative eigenpair, a₀ = ⟨a, v₀⟩, and split
a = a₀v₀ + a' with M' = M on v₀^⊥ (> 0). Then s = a₀²/λ₀ + ⟨a', M'⁻¹a'⟩.
- If s > 0, the vector v₀ − (a₀/s) h* lies in a^⊥ and has M-value λ₀ − a₀²/s < 0. So M ≥ 0 on a^⊥ fails.
- If s < 0, then for w = βv₀ + w' ∈ a^⊥ (w' ⊥ v₀), Cauchy–Schwarz in the M'-inner product gives
  β²a₀² = ⟨a', w'⟩² ≤ ⟨a', M'⁻¹a'⟩ M(w') < (a₀²/|λ₀|) M(w'), so M(w) = λ₀β² + M(w') > 0. So M ≥ 0 on a^⊥ holds.

Hence the form is ≥ 0 iff s < 0 and 1/s + c ≥ 0, that is iff 1 + cs ≤ 0 (which forces s < 0). The case
s = 0 gives M(v₀ − a₀ h*/λ₀ ·…) < 0 on a^⊥ by the same construction with t = 0, so the form is not ≥ 0,
consistent with 1 + cs = 1 > 0. ∎

**Lemma 2 (subtracting a positive rank-one term).** M − c⟨a, ·⟩² ≥ 0 iff M ≥ 0 and, when M > 0,
c⟨a, M⁻¹a⟩ ≤ 1.

*Proof.* If M has a negative direction, so does M − c⟨a,·⟩² (it is smaller). If M > 0, Cauchy–Schwarz in
the M-inner product gives ⟨a, h⟩² ≤ ⟨a, M⁻¹a⟩ M(h), with equality at h = M⁻¹a. ∎

## Theorem (reduction at the first birth)

For ½ log 2 < a ≤ ½ log 3, Weil's form is ≥ 0 on L²(I) if and only if:

- **Even sector:** M_e ≥ 0, or **(i)** M_e has exactly one negative eigenvalue and **(ii)**
  1 + 2⟨a_e, M_e⁻¹a_e⟩ ≤ 0 (0 not an eigenvalue of M_e);
- **Odd sector:** **(i′)** M_o ≥ 0 and **(ii′)** 2⟨a_o, M_o⁻¹a_o⟩ ≤ 1 (M_o > 0).

*Proof.* By F2, Q ≥ 0 iff it is ≥ 0 on each sector, where Q = M_e + 2⟨a_e,·⟩² and Q = M_o − 2⟨a_o,·⟩²
respectively. Apply Lemma 1 (with F1 for the spectral hypotheses) and Lemma 2. ∎

## Why the even sector has a negative direction, and what it is

**Proposition.** M(|h|) ≤ M(h) for every h (Beurling–Deny's first criterion), so e^(−tM) preserves
positivity: ||h(u)| − |h(v)|| ≤ |h(u) − h(v)| lowers J; K and C_∞ are unchanged; and the birth term
−β⟨τh, h⟩ can only drop, since |h(v)||h(v + log 2)| ≥ h(v)h(v + log 2). The jump kernel w(|u − v|) is
positive for all u ≠ v, so the form is irreducible, and by the Perron–Frobenius theorem for
positivity-improving semigroups (Reed–Simon IV, XIII.43–44) the lowest eigenvalue of M is simple with
a strictly positive eigenfunction. Being simple and reflection-invariant, that eigenfunction is even.
So in the even sector the negative direction is the positive ground state, and (i) says it is the
only one. (The proposition explains the structure; the theorem does not need it.)

## The four conditions, numerically (`sectors.py`, `sectors.txt`; accurate quadrature of 103, K = 96)

| L² | (i) even gap | (ii) 1 + 2⟨a, M_e⁻¹a⟩ (≤ 0) | (i′) odd lowest | (ii′) 2⟨a, M_o⁻¹a⟩ (≤ 1) |
| --- | --- | --- | --- | --- |
| 2.27 | +0.1875 | −9.92·10⁻⁵ | +0.0266 | 0.6004 |
| 2.60 | +0.0283 | −2.62·10⁻⁶ | +0.0198 | 0.9676 |
| 3.00 | +9.46·10⁻⁴ | −4.25·10⁻⁸ | +0.0151 | 0.99933 |

Weil's lowest eigenvalue: even 5.54·10⁻⁸, odd 1.49·10⁻⁵ at L² = 3. The odd sector also approaches its
limit (ii′ → 1) as the reach nears 3.

## Lean (the two rank-one lemmas)

`RankOne.lean` proves both lemmas in Lean 4.34.1 with Mathlib, with no `sorry`; every theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`. The setting is general: `E` is any
real inner product space (it need not be complete or finite-dimensional), `M : E →ₗ[ℝ] E` is symmetric,
and "≥ 0" means `0 ≤ ⟪M h, h⟫ ± c ⟪a, h⟫²` for every `h`. `M⁻¹a` is a vector `hs` with `M hs = a`.
"Exactly one negative eigenvalue" is stated as: `v₀ ≠ 0`, `M v₀ = l₀ v₀`, `l₀ < 0`, and `⟪M w, w⟫ > 0`
for every nonzero `w ⊥ v₀`.

- `rankOne_add_nonneg_iff` (Lemma 1.2): with `c > 0`, the form `M + c⟨a,·⟩²` is ≥ 0 iff `1 + c⟨a, hs⟩ ≤ 0`.
  The proof follows the one above without eigenbases: `h = t·hs + w` with `w ⊥ a`. The key step is
  `nonneg_on_perp`: if `⟨a, hs⟩ < 0` then `M ≥ 0` on `a^⊥` (by Cauchy–Schwarz on `v₀^⊥`).
- `not_rankOne_add_nonneg_of_two_neg` (Lemma 1.1): if `⟪M h, h⟫ < 0` on the nonzero vectors of a
  subspace `V` with `finrank V ≥ 2`, then `M + c⟨a,·⟩²` is not ≥ 0, for any `a` and `c`.
- `injective_of_one_neg`: the hypotheses of Lemma 1.2 already make `M` injective, so 0 is not an
  eigenvalue. `exists_unique_preimage_of_one_neg`: in finite dimension `M⁻¹a` exists and is unique.
- `rankOne_sub_nonneg_iff` (Lemma 2): with `c ≥ 0` and `M hs = a`, the form `M − c⟨a,·⟩²` is ≥ 0 iff
  `M ≥ 0` and `c⟨a, hs⟩ ≤ 1`. `rankOne_sub_nonneg_iff_of_posDef`: in finite dimension with `M > 0`,
  it is ≥ 0 iff `c⟨a, M⁻¹a⟩ ≤ 1` (`exists_unique_preimage_of_posDef` supplies `M⁻¹a`).
- `not_rankOne_sub_nonneg_of_null`: if `M k = 0` and `⟨a, k⟩ ≠ 0`, then `M − c⟨a,·⟩²` is not ≥ 0 for `c > 0`.

One correction to Lemma 2 as written above: when `M ≥ 0` is singular, "M ≥ 0" alone is not
sufficient. For example `M = 0` and `a ≠ 0` satisfy it, but the subtracted form is negative. The
Lean version requires `a ∈ range M` instead, and the last theorem above shows that the condition
is needed. 105 and 106 apply Lemma 2 only with `M_o > 0`, so they are not affected.

Build: `$LEAN RankOne.lean`, with `LEAN_PATH` taken from the chain overlay of `N/src/.build`.

## Status

**Proved:** all four conditions, by rigorous computer-assisted certificates ([105](../105-odd-sector/README.md),
[106](../106-first-birth/README.md)): Weil positivity across the first birth holds. The even sector's (ii) is
reached through the lower form: Q_e ≥ M_T,e + 2A² ≥ 0 by Lemma 1.
**Lean-checked:** the two rank-one lemmas (`RankOne.lean`, standard axioms; see Lean above).
**Proved (written proof above):** the reduction theorem: Weil positivity across the first birth is
exactly the four conditions (i), (ii), (i′), (ii′); and the ground-state proposition, by cited standard
theorems.  This corrects 102, which listed only the even pair.
RH is not proved here.
