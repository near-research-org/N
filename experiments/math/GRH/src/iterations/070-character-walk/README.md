# 070 — Character turns on the agreeing line

## N1 statement, before Lean

Choose a flower Q and read its place q on the agreeing line (066). Give each invertible
position modulo q a turn, with merging positions multiplying turns; all other positions
receive zero. This is a **Dirichlet character** χ, not an arbitrary assignment of turns and
not a single additive wave. The lone flower `()` chooses q = 1.

A flower's direction is the parity of its immediate petals. Its class direction keeps that
sign when those petals are distinct and is zero when a petal repeats. Read along the agreeing
line, these are λ and μ. Multiply each direction by its χ turn and add through place N:

- the twisted class walk Mχ(N) = Σ₁≤n≤N χ(n) μ(n);
- the twisted direction walk Lχ(N) = Σ₁≤n≤N χ(n) λ(n).

**Checked implication:** if every twisted class walk is bounded in norm by
Cχ,ε N^(1/2+ε), for every positive ε, every nontrivial zero of every character L-function
lies on the middle line. This is the exact `N.GRH` from 068. Constants may depend on both χ
and ε. No uniform modulus estimate is assumed. The walk bound itself is unproved.

## N steps and their analytic interpretation

1. **Petal cancellation.** Merge the χ-weighted ordinary flower with the χ-weighted class
   flower over all divisor placements. Each repeated petal choice cancels; only the lone
   flower survives. Laws: unique factorization and class parity, character multiplicativity.
   Analytic reading: the absolutely convergent series of the twisted class direction is the
   reciprocal of the character L-function for Re s > 1. Mathlib already proves this identity.
2. **Regroup successive places.** Replace each single direction by the difference of two
   consecutive partial walks. The finite sum is exactly a boundary term plus
   Σ Mχ(n)(n^(-s) − (n+1)^(-s)). Law: telescoping on the agreeing line.
3. **Use the hypothesized walk bound.** The consecutive weight difference is bounded by
   |s| n^(-Re s−1). The boundary vanishes and the regrouped series converges locally uniformly
   whenever Re s > 1/2. Laws used beyond flower placement: real powers, complex differentiation,
   summability of negative powers, and the stated walk-bound hypothesis.
4. **Transport the cancellation identity.** Multiply by (s−1)L(s,χ), filling the removable
   singularity at 1 for the principal character. Both sides are holomorphic on the half-plane,
   agree for Re s > 1, and hence agree throughout. A zero right of the middle line would force
   s−1 = 0, a contradiction. Law: analytic identity theorem, explicitly not bracket comparison.
5. **Mirror.** For primitive characters the completed character L-function interchanges χ
   with χ⁻¹ at 1−s. Gamma has no zeros in the positive half-plane. Thus a zero left of the middle
   would produce one right of it for the inverse character. Law: the character functional
   equation. At nonprimitive levels, the extra finite Euler factors are nonzero in Re s > 0
   (already checked in 068). Negative parity zeros and the pole at 1 are outside the open strip.
6. **Fold and unfold.** Paired petals carry χ(U²) = χ(U)². The exact square-stacking identities
   are Lχ(N) = Σ_{U²≤N} χ(U)² Mχ(N/U²) and
   Mχ(N) = Σ_{U²≤N} μ(U)χ(U)² Lχ(N/U²). Laws: 047 square convolution and character multiplicativity.
   The factor is χ(U)², not χ(U), its conjugate, or a discarded phase. See STACKING.md.

The analytic steps are declared interpretations of the agreeing line, not consequences of
unlabeled finite placement alone. This argument proves a conditional dictionary; it does not
assert that N1's current placement checker proves analytic continuation or the walk bound.

## Exact reverse interface and current boundary

The reverse direction starts from GRH. In N1: the mirror rule plus the already-known
outer region says no character merge has a zero right of the middle. Invert its weight there;
for the principal turn, fill the reciprocal with zero at the pole. Nonvanishing and the local
inverse rule make this reciprocal holomorphic. This is an analytic interpretation and uses
GRH explicitly; it is not a new placement law. `CharacterReverse.lean` checks this initial step.

The first missing quantitative estimate is the character analogue of
`Littlewood.zeta_reciprocal_subpower` in `048-littlewood/ThetaReciprocal.lean`:

```text
Given q > 0, χ modulo q, 1/2 ≤ θ < 1,
  (∀ s, θ < Re s → s ≠ 1 → L(s,χ) ≠ 0),
  σ₀ > θ and η > 0,
prove ∃ D > 0, ∀ s, σ₀ ≤ Re s ≤ 2 → |Im s| ≥ 3 →
  ‖L(s,χ)⁻¹‖ ≤ D (3 + |Im s|)^η.
```

This estimate controls arbitrarily high turns, not merely each compact set. The generic
`OAI.SevenEighths.LogarithmicControl.logarithmic_control` used by 048 can be reused. Its character
inputs still need to be instantiated: a coarse polynomial bound for L(s,χ) on discs right of
θ, and a bounded holomorphic Euler logarithm on Re s ≥ 3/2. Mathlib has
`DirichletCharacter.LSeries_eulerProduct_exp_log`; 048's concrete growth proof uses ζ's own
Euler–Maclaurin formula. OAI's `HeckeReciprocalGrowth` is for a different Hecke-character
family and is not automatically an estimate for this `DirichletCharacter.LFunction`.

After that estimate, 048 still needs character versions of
`smoothedMertens_eq_zetaInv`, `mertens_near_shifted_integral` and the unsmoothing bound:
replace μ(n) by χ(n)μ(n), ζ⁻¹ by this reciprocal, and use ‖χ(n)μ(n)‖ ≤ 1. The generic
`FTM.SmoothedIntegral.growth_of_smoothed_family` is already reusable. These adaptations are
not claimed to have been checked here. No reverse implication is assumed in the forward proof.

## Checked statements and status

`CharacterWalk.lean` proves:

- `no_zeros_right_of_muTheta`: a twisted class-walk bound with exponent θ+ε excludes zeros
  in Re s > θ for 0 ≤ θ < 1 (apart from the pole).
- `muTheta_iff_liouvilleTheta`: the twisted class and direction bounds are equivalent for
  θ ≥ 1/2, preserving every ε and allowing character-dependent constants.
- `muWalk_bound_implies_GRH` and `liouvilleWalk_bound_implies_GRH`: the bound for every
  positive modulus and every character implies the precise `N.GRH` in 068.
- `liouvilleWalk_bound_implies_RH`: the latter also gives Mathlib's `RiemannHypothesis`.

`CharacterStacking.lean` proves both exact square-stack identities and both fixed-exponent
bound transfers. The N1 argument was recorded before either Lean implementation. Full rebuild
from source passed for the dependencies in 041/045/046/047/068 and these two files, with only
`[propext, Classical.choice, Quot.sound]` in every printed theorem. Run
`zsh src/iterations/070-character-walk/build.sh` from the repository root. It uses Lean 4.34.1,
the shared gate, one thread, 4096 MiB, and stops on any Lean error.

No completed reverse holomorphy certificate is retained here. The full reverse
GRH ⇒ twisted walk bound remains unfinished, so this folder does **not** yet give an iff with
GRH. Neither walk cancellation bound, unconditional GRH, nor a new property of unrestricted
N placement is proved.
