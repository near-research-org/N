import Ledger

/-! **125: proof by contradiction, the attempt (Pedro: negative energy would break a conservation law).**

The conservation laws in hand are all unconditional: Plancherel (`plancherel_paperFT`), shift invariance
(`W_shift`), the flip (`W_mirror`), and the explicit-formula ledger (`W_eq_sum`). They hold wherever the
zeros are, so negative energy contradicts none of them by itself. What they do give is an a priori
floor: no pole-free curve's energy can fall below −(2π + Σ_{n<N} 2Λ(n)/√n)·∫|f|² (`energy_floor`). A proof
by contradiction needs a law that a zero off the line would break, such as an amplification that drives
the energy below this floor. This file proves the floor. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory
open scoped ComplexConjugate FourierTransform

noncomputable section

/-- The births' total budget up to N. -/
def budget (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, |ArithmeticFunction.vonMangoldt n / Real.sqrt n| * 2

/-- **The energy floor (a conservation bound).** -/
theorem energy_floor {f : ℝ → ℂ} (hf : PoleFree f) {h : ℝ} (hfs : tsupport f ⊆ Set.Icc (-h) h)
    (N : ℕ) (hN : 2 * h < Real.log N) :
    -(2 * Real.pi + budget N) * ∫ u, ‖f u‖ ^ 2 ≤ Wr f f := by
  obtain ⟨hW, -⟩ := reflection_freq hf hfs N hN
  rw [hW]
  set b := ∫ u, ‖f u‖ ^ 2
  have hb0 : 0 ≤ b := integral_nonneg fun u => by positivity
  have hc := hf.1.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hf.2.1
  have hF : Integrable (𝓕 f) := EF.integrable_fourier_of_contDiff_two hf.1 hf.2.1
  have hF2 : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2) := _root_.N.ShortReach.integrable_sq_paperFT hF
  have hPl : ∫ r : ℝ, ‖paperFT f r‖ ^ 2 = 2 * Real.pi * b := _root_.N.ShortReach.plancherel_paperFT hc hfi hF
  have hπ : 0 < Real.pi := Real.pi_pos
  -- space: slowing > −2π
  have hA : -(2 * Real.pi) * (2 * Real.pi * b) ≤ ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r := by
    by_cases hi : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2 * EF.gammaBracket r)
    · rw [← hPl, ← integral_const_mul]
      exact integral_mono (hF2.const_mul _) hi fun r => by
        have := _root_.N.ShortReach.gammaBracket_gt r
        have h0 : 0 ≤ ‖paperFT f r‖ ^ 2 := by positivity
        nlinarith
    · rw [integral_undef hi]
      have : 0 ≤ 2 * Real.pi * (2 * Real.pi * b) := by positivity
      linarith
  -- births: |B| ≤ budget
  have hB : ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * Bw N r ≤ budget N * (2 * Real.pi * b) := by
    rw [← hPl, ← integral_const_mul]
    refine integral_mono (hF2.mul_bdd (continuous_Bw N).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact abs_Bw_le N r))
      (hF2.const_mul _) fun r => ?_
    have h1 := (abs_le.mp (abs_Bw_le N r)).2
    have h0 : 0 ≤ ‖paperFT f r‖ ^ 2 := by positivity
    simp only [budget] at *
    nlinarith
  have : -(2 * Real.pi + budget N) * b = (1 / (2 * Real.pi)) *
      (-(2 * Real.pi) * (2 * Real.pi * b) - budget N * (2 * Real.pi * b)) := by
    field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

#print axioms energy_floor

end
end N.Split
