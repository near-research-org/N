import PartIV
import ThetaLittlewood
import ThetaStacking
import RationalGlyph

/-! **The current world record as a glyph theorem.**

Liu (arXiv 2610.12234, Lean: `CombineV22.zeta_nonzero`) proves ζ(s) ≠ 0 for
Re s > B∞ = 0.874957019…. Through the 048 dictionary (Littlewood converse +
stacking), the direction walk then has exponent 2603/2975 ≈ 0.87495798, and in
whole numbers only:

  leftover(N)^(2975k) ≤ D · N^(2603k + 1)  for every k ≥ 1. -/

open NoPriors

/-- Liu's boundary is below 2603/2975. -/
theorem liu_boundary_lt : CombineV22.limitingBoundary < 2603 / 2975 := by
  have h := CombineV22Optimality.xiInf_mem_small
  simp only [CombineV22.limitingBoundary, CombineV22Optimality.boundary]
  rw [div_lt_iff₀ (by linarith [h.1])]
  linarith [h.2]

theorem zeroFree_above_liu (s : ℂ) (hs : (2603 / 2975 : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  CombineV22.zeta_nonzero s (liu_boundary_lt.trans hs) hs1

/-- The class walk at Liu's exponent. -/
theorem mertens_liu : ThetaBound (2603 / 2975) M :=
  Littlewood.mertens_bound_of_zero_free (by norm_num) (by norm_num) zeroFree_above_liu

/-- The direction walk at Liu's exponent. -/
theorem walk_liu : ThetaBound (2603 / 2975) L :=
  (ThetaStacking.walkBound_iff_classBound _ (by norm_num)).mpr mertens_liu

/-- **Glyph form, whole numbers only.** -/
theorem glyph_liu : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
    leftover N ^ (2975 * k) ≤ D * N ^ (2603 * k + 1) := by
  have h := LittlewoodGlyph.rational_epsilon_implies_power 2603 2975 (by norm_num) L L_zero
    (by
      intro ε hε
      obtain ⟨C, hC⟩ := walk_liu ε hε
      exact ⟨C, fun N hN => by simpa using hC N hN⟩)
  intro k hk
  obtain ⟨D, hD⟩ := h k hk
  exact ⟨D, fun N => hD N⟩

#print axioms walk_liu
#print axioms glyph_liu
