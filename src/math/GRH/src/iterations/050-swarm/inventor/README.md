# 050 / inventor: new constructs in glyph N1

Labels: **[Lean]** proved in [Inventor.lean](Inventor.lean) (standard axioms only, no `sorry`, see
[build.log](build.log)); **[num]** checked numerically; **[classical]** a known result I did not
formalize; **[heur]** heuristic.

Short answer: one family of new exact identities (the **split fold**), one sharp reformulation
(the walk is the **root displacement of the level polynomial** at z = −1), and one striking numerical
contrast (direction counted on **alternate glyphs** gives a walk with no zeros and decaying
oscillation). None of these gives a new handle on cancellation in L(N). Each one moves the
cancellation somewhere else, and the README names that place. Four other constructs reduce to
known facts. The table at the end says which fact.

Files: [Inventor.lean](Inventor.lean), [build.sh](build.sh) (builds against the 047 oleans),
`level_poly.py`, `level_track.py`, `explore.py`, `halfwalk.py`, `splitfold.py`, `smooth.py`, and their
`.out` files. Run with `uv run -q --with numpy --with scipy python -B <script> [N]`. The largest runs used N = 10⁸.

---

## 1. The split fold: turn the directions glyph by glyph (most promising) [Lean, num]

**Construct.** Pick any set A of glyphs. Let λ_A(n) = (−1)^(number of glyphs of n in A),
which is the direction counted only on A. Then λ = λ_A · λ_{Aᶜ} pointwise.

**Identity (new form, classical in spirit).**

    λ_A * λ_{Aᶜ} = see-through words,  i.e.  Σ_{d | n} λ_A(d) λ_{Aᶜ}(n/d) = [n = UU],
    Σ_{d ≤ N} λ_A(d) · W_{Aᶜ}(N/d) = ⌊√N⌋,  with W_B(x) = Σ_{n ≤ x} λ_B(n).

The fold of 041 is the case A = ∅ (1 * λ). More generally, `split_fold` says: for **every**
completely multiplicative ±1 turning w, w * (w·λ) = see-through words. Proof: twisting by w
commutes with composition (`twist_mul`), and w is 1 on squares.

Lean: `twist_mul`, `split_fold`, `split_fold_walk`, `dirOn_mul`, `dirOn_pmul_liouville`
(λ_A · λ = λ_{Aᶜ}), `split_fold_set`, `split_fold_set_walk`. Numerically, the convolution is checked
for every n ≤ 10⁶, and the summed form at N = 10⁵, 1234567 and 10⁷ (`splitfold.out`).

**The interesting choice: A = alternate glyphs** (p₁, p₃, p₅, … = 2, 5, 11, 17, …).
Its Dirichlet series is

    F_A(s) = Π_{p∈A}(1+p^−s)^−1 Π_{p∉A}(1−p^−s)^−1 = ζ(2s)^{1/2} · H(s),
    H(s) = Π_p ((1+p^−s)/(1−p^−s))^{ε_p/2},  ε_p = −1 on A, +1 off A.

Neighbouring primes cancel in Σ ε_p p^−s, so F_A has **no zeros and no poles** in Re s > 1/2. It
keeps only half the see-through singularity, ζ(2s)^{1/2} at s = 1/2. [heur] This predicts
W_A(x) ≈ H(1/2)·√(2x/(π log x)) with H(1/2) = 0.63113.

[num] `halfwalk_1e8.out`, with x on a log grid over [10⁴, 10⁸]. After a 5-term smooth fit, the
detrended rms of W/√x on the three thirds of the log range is:

| walk | W/√x at 10⁸ | detrended rms (thirds) |
| --- | --- | --- |
| alternate glyphs A | +0.120 (prediction 0.117) | 0.071 → 0.045 → 0.029 (decays) |
| all glyphs (L) | −0.388 | 0.265, 0.274, 0.271 (persists) |
| random half of glyphs (Wintner model) | +2.79 | 0.261, 0.249, 0.285 (persists) |

So the alternate-glyph direction walk has the see-through main term and an oscillation that
**decays below √x**. The true direction walk, and a random half, both keep a √x oscillation.
λ is the pointwise product of two such tame walks, λ = λ_A·λ_{Aᶜ}, and their composition
λ_A * λ_{Aᶜ} is exactly the see-through words. The mirror split of the split fold is also tame:
at N = 10⁷ it reads 3162 = 1764 + 1622 − 224, with each half about √N/2. This contrasts with the
Möbius mirror in `../mirror`, where the halves are about 0.2·N^{3/4} and cancel.

**Does it give a handle?** No, but it locates the cancellation sharply. Every √N oscillation of
L comes from the *pointwise* interaction of two zero-free halves. Composition sees only the
see-through words. Pointwise products of multiplicative functions have no Euler-product rule, and
that is where the zeros enter. [heur] The decay of W_A's oscillation depends on a growth condition
for H(1/2 + it). For |t| ≳ p the pairing cancellation fails, which makes this a question about
primes in short intervals, not about zeros.

## 2. The level polynomial: the walk is a root displacement [num, classical; exact parts Lean]

**Construct.** P_N(z) = Σ_{n ≤ N} z^{Ω(n)} = Σ_k π_k(N) z^k, where π_k(N) counts words of level k.
Its values are P_N(1) = N, P_N(0) = 1 (the blank) and **P_N(−1) = L(N)**.

**Reformulation.** [classical, Selberg–Delange] Uniformly on |z| ≤ 2 − ε,
P_N(z) = N (log N)^{z−1} [G(z)/Γ(z) + O(1/log N)] with G(z) = Π_p (1−z/p)^−1 (1−1/p)^z and G(−1) = ζ(2).
Inside |z| < 2, G/Γ vanishes only at z = 0 and z = −1, so by Rouché, for large N:

- P_N has exactly two roots in |z| ≤ 2 − ε. Both are real: z₀ ≈ −1/π(N) and z_N ≈ −1.
- z_N + 1 = L(N) / Σ_{n≤N} Ω(n)λ(n) · (1 + o(1)), and Σ Ω(n)λ(n) ~ ζ(2) N/(log N)².
- Hence **RH ⇔ |z_N + 1| ≪ N^{−1/2+ε}**: the level polynomial has a root within N^{−1/2+ε} of the
  direction point.

[num] (`level_track_1e8.out`, `level_poly_1e7.out`) The Newton estimate L/ΣΩλ matches z_N + 1 to
1% for N ≥ 10⁶ (−5.340·10⁻³ against −5.307·10⁻³ at 10⁸). z₀·π(N) → −1.0000. From N ≥ 10⁶,
exactly 2 roots lie in |z| < 1.5. The third root has |z| ≈ 1.6 and creeps outward slowly. At 10⁷
the ratio ΣΩλ / (ζ(2)N/log²N) is still 1.63, so the secondary terms are large.

Exact pieces: `prime_dilation` [Lean] gives Σ_{n≤N} ω(n)λ(n) = −Σ_{p≤N} L(N/p). The Ω form,
Σ Ω(n)λ(n) = Σ_{p^k ≤ N} (−1)^k L(N/p^k), is [num] exact at 4 cutoffs. So
z_N + 1 ≈ L(N) / Σ_{p^k}(−1)^k L(N/p^k): the walk divided by its own alternating prime-power stacking.

**Handle?** No. Newton's step makes it a restatement. It does show *why parity is the special
rotation*: the main term carries 1/Γ(z), and z = −1 is its only zero on |z| = 1 (see 3).

## 3. Rotations by roots of unity: only the direction cancels [num; kill: Selberg–Delange, Pillai–Selberg]

Level mod k: #{n ≤ N : Ω(n) ≡ a mod k} = N/k + (1/k)Σ_j ω^{−ja} P_N(ω^j). For k ≥ 3 the j = 1
term is N (log N)^{ω−1} G(ω)/Γ(ω) ≠ 0, of size N/(log N)^{1−cos(2π/k)}. [num] At 10⁸, P_N(ω)/main
= 0.989−0.237i (k=3), 0.926−0.098i (k=4), 0.959−0.012i (k=6). The level-mod-3 counts are off by
1.4·10⁶ = 1.1 × the predicted scale. Only k = 2 has 1/Γ(−1) = 0, and its deviation is
L(N) = −3884. Exact side identity: Π_j (ω^j)^Ω composed over j is the k-th powers, the k-fold fold
(classical, ζ(ks)). Known fact: Selberg–Delange / Pillai–Selberg (1940s–50s).

## 4. Class dilation: λ⁻¹ = |μ|, and every exact dilation identity [Lean; kill as handle]

- `liouville_mul_classWord`: λ * |μ| = blank. Proof: |μ| = λ·μ pointwise, then twist ζ*μ = 1 by λ.
- `class_dilation`: **Σ_{d ≤ N, d squarefree} L(N/d) = 1** for every N ≥ 1. Stacking the walk over
  the class words leaves only the blank. [num] checked at 3029 cutoffs up to 10⁸.
- `dilation_iff`: λ * c = e ⇔ c = |μ| * e. Every exact identity Σ_d c(d) L(N/d) = Σ_{n≤N} e(n)
  is a class stacking of its right side. The fold (c = 1, e = squares) and the 047 inverse stacking
  (c = μ on squares, e = μ) are instances. So the renormalisation maps N ↦ N/d have no hidden
  eigen-relation: the dilation algebra acting on L is free, and λ is invertible.
- [num] Mirror split of the class dilation at U = √N: the short half is ≈ −0.82·N^{3/4}, steady
  across 10⁶–10⁸. That is the see-through bias, (12/π²)/ζ(1/2) = −0.83, not oscillation. The other
  two pieces carry the walk. Same conclusion as `../mirror` §3: the total is exact and no half is controlled.

## 5. Prime dilation coherence [Lean identity; kill: PNT-level]

Σ_{p≤N} L(N/p) = −Σ ω(n)λ(n) ~ −ζ(2) N/(log N)²: the walks at the prime dilations do **not**
cancel. They add coherently, far above √N. [heur, checked] The constant comes from
Σ λ(n) log n / n = −ζ(2), the derivative of ζ(2s)/ζ(s) at s = 1. [num] The partial sum at 10⁷ is
−1.6390 against −1.6449. This is PNT strength. It says nothing about √N.

## 6. Entropy of directions along the chain [num; kill: Chowla prediction]

Block entropy H_k/k of (λ(n+1), …, λ(n+k)) at N = 10⁸: 1.000000 for k ≤ 8, 0.999971 at k = 16,
0.999622 at k = 20. That is exactly the fair-coin finite-sample (Miller–Madow) deficit. All 2²⁰
patterns occur. This is what Chowla predicts, and it is consistent with the proven 2-point shift
law (047) and with Tao–Teräväinen. It carries no information about L(N) beyond the parity wall (044).

## 7. The walk as a signed lattice count in glyph-count space [num; kill: truncated Euler product]

L(N) = Σ (−1)^{|a|} over lattice points a with Σ a_p log p ≤ log N. Truncated to y-smooth words
(a finite-dimensional simplex), the signed count is tiny. For y = 23 at N = 10⁸ it is −50 out of
63768 words (`smooth.out`). The series Π_{p≤y}(1+p^−s)^−1 has no singularities in Re s > 0. All of
the √N lives in the unbounded number of dimensions.

## 8. Level-parity split of the 049 detectors [heur, untested]

Write a detector by levels: D_z(ψ) = Σ_{n≤X} z^{Ω(n)} ψ(n) n^−s = E + zO, with even part E and odd
part O. Then z = 1 is the unweighted detector, and z = −1 the λ-detector, which is the Möbius
detector times Σ μ(m)ψ(m)² m^−2s, a factor that is bounded above and below at Re s ≈ 0.694.
Two facts follow:

- |D₁|² + |D₋₁|² = 2(|E|² + |O|²).
- Untruncated, D₁·D₋₁ = L(2s, ψ²), the turned fold, which is zero-free and bounded at Re s ≈ 0.694.

So the 049 "equally weak" worst split corresponds to E ⊥ O. Joint large values can only come from
the truncation tails. This is the standard mollifier structure in other words. It does not lower R.
Liu's detectors are over Eisenstein ideals (see `../codex-split-theory`), so even this reading is
only an analogy.

---

## Ranking

| # | construct | new? | exact identity | handle on L or on the 049 count? |
| --- | --- | --- | --- | --- |
| 1 | split fold / alternate glyphs | identity family new as stated; numerics new | [Lean] λ_A * λ_{Aᶜ} = squares | no; isolates the zeros in the pointwise product of two zero-free halves |
| 2 | level polynomial root | reformulation | [Lean] ω-dilation; [num] Ω-dilation | no; Newton restatement; explains why parity is special |
| 3 | rotations mod k | known | k-fold fold (classical) | no (Selberg–Delange) |
| 4 | class dilation / dilation algebra | likely unstated in this project | [Lean] λ⁻¹ = abs μ, Σ_sqfree L(N/d) = 1, classification | no (mirror-type negative) |
| 5 | prime dilation coherence | known size | [Lean] Σωλ = −Σ_p L(N/p) | no (PNT level) |
| 6 | direction entropy | known | — | no (Chowla, parity wall) |
| 7 | lattice / smooth walks | known | — | no (truncated Euler product) |
| 8 | level-parity detectors | reformulation | — | no; mollifier structure in other words |

## Single most promising next step

Make construct 1 quantitative. Prove, or refute numerically to 10¹⁰ with a segmented sieve, that
the alternate-glyph walk satisfies W_A(x) = H(1/2)·√(2x/(π log x))·(1 + Σ c_j/(log x)^j) + o(√x).
If it holds, we get a clean contrast: L(x) is known to oscillate at size √x (Ω±(√x), from the
zeros), while both halves of its split fold would provably not. The precise
target would then be the correlation Σ_{n≤N} λ_A(n)λ_{Aᶜ}(n), which is L(N), against the two tame
walks W_A and W_{Aᶜ}. The obstacle is known in advance: bounding H(1/2+it) needs primes in short
intervals (pairing of consecutive glyphs), not zero-density. So this would turn RH into a
statement about one pointwise product, not prove it.

## Status

Historical Lean split-fold/dilation identities and exploratory records.
The proposed analytic asymptotics and full cancellation bound are unproved.
