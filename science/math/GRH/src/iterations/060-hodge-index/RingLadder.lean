import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! **The σ = 1 rung: one positive function per ring.**

Each glyph p turns its ring by θ_p = t·log p. The single-ring inequality
3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)² ≥ 0 holds for every ring separately; summing it over
all glyphs with the weights Λ(n) n^(−σ) (Mathlib: `re_log_comb_nonneg`,
`norm_LSeries_product_ge_one`) keeps ζ off zero on the whole line σ = 1.

This is the highest rung a *ring-by-ring* positivity reaches: below σ = 1 the glyph weights
Σ Λ(n) n^(−σ) stop diverging, so no per-ring inequality can force anything; the rings have
to be coupled. -/

namespace N.Hodge

/-- One ring, one positive function. -/
theorem ring_inequality (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have h : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]; ring
  rw [h]; positivity

/-- Ring-by-ring positivity reaches σ = 1: no zeros there or to the right. -/
theorem ring_by_ring_reaches_one ⦃s : ℂ⦄ (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

#print axioms ring_inequality
#print axioms ring_by_ring_reaches_one

end N.Hodge
