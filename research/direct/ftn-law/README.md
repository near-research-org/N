# The gap in FTN.lean's own terms

Written 2026-11-10. `FTN.lean` is unchanged, and nothing is defined here.

`N.ProductLaw` is the law as `FTN.lean` itself states it (line 453):

    def ProductLaw : Prop := ∀ θ : ℝ, 1 / 2 < θ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
        Real.exp (t - C * (t : ℝ) ^ θ) ≤ product t ∧ (product t : ℝ) ≤ Real.exp (t + C * (t : ℝ) ^ θ)

`ProductLawBridge.lean` proves, against the current `FTN.lean`, standard axioms
only: `spinLaw_of_productLaw` and `RH_of_productLaw : ProductLaw →
RiemannHypothesis`.

`RHLaw.lean` is `riemann_hypothesis : RiemannHypothesis` (Mathlib's statement).
It fails with exactly one goal, which is `N.ProductLaw` unfolded. Every name in
that goal is `FTN.lean`'s own: `product`, the tick `t`, and the exponential.

Build order: `127-boom-bust` chain, `research/direct/births/Births`, then
`ProductLawBridge`, `RHLaw`.
