import Base

/-! **126: the step across the stretch with no births.** Below reach log 2 no birth is read, so
positivity is space alone. Here space alone is shown positive up to reach 1/300, for *every*
compactly supported C² curve: a curve of reach L has |F(r)|² ≤ (∫|f|)² ≤ L ∫|f|², so its energy
below frequency 120 is at most 240·L·∫|f|², while Plancherel gives total energy 2π ∫|f|² and space's
slowing is ≥ 1 above 120 and > −2π everywhere. This climbs from the base reach L₀ ≈ 6·10⁻¹¹ to
1/300 in one step. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

/-- **Space alone is positive at reach 1/300.** -/
theorem space_positive_climb {f : ℝ → ℂ} (hC2 : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 300) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
    0 ≤ ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r := by
  set G : ℝ → ℝ := fun r => ‖paperFT f r‖ ^ 2 with hGdef
  by_cases hint : Integrable (fun r => G r * EF.gammaBracket r)
  swap
  · simp only [hGdef] at hint; rw [integral_undef hint]
  have hc : Continuous f := hC2.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hcs
  have hF : Integrable (𝓕 f) := EF.integrable_fourier_of_contDiff_two hC2 hcs
  have hG : Integrable G := integrable_sq_paperFT hF
  set a := ∫ u, ‖f u‖ with ha
  set b := ∫ u, ‖f u‖ ^ 2 with hb
  have hb0 : 0 ≤ b := integral_nonneg fun u => by positivity
  have hPl : ∫ r, G r = 2 * Real.pi * b := plancherel_paperFT hc hfi hF
  have hCS : a ^ 2 ≤ L * b := sq_integral_norm_le hc hL hfs
  have hpt : ∀ r ∈ Ioo (-120 : ℝ) 120, G r ≤ L * b := by
    intro r _
    have h1 : ‖paperFT f r‖ ≤ a := norm_paperFT_real_le f r
    have h0 : 0 ≤ ‖paperFT f r‖ := norm_nonneg _
    have : G r ≤ a ^ 2 := by simp only [hGdef]; gcongr
    linarith
  have hlow : ∫ r in Ioo (-120 : ℝ) 120, G r ≤ 240 * (L * b) := by
    have := setIntegral_mono_on hG.integrableOn
      (integrableOn_const (C := L * b) (by simp)) measurableSet_Ioo hpt
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at this
    norm_num at this
    linarith
  have hGi : Integrable (fun r => (1 + 2 * Real.pi) * (Ioo (-120 : ℝ) 120).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hmono : ∫ r, (G r - (1 + 2 * Real.pi) * (Ioo (-120 : ℝ) 120).indicator G r)
      ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono (hG.sub hGi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases hr : r ∈ Ioo (-120 : ℝ) 120
    · simp only [indicator_of_mem hr]
      have := gammaBracket_gt r
      nlinarith
    · simp only [indicator_of_notMem hr, mul_zero, sub_zero]
      have hr' : 120 ≤ |r| := by
        by_contra h
        exact hr (abs_lt.mp (not_le.mp h))
      have := one_le_gammaBracket hr'
      nlinarith
  rw [integral_sub hG hGi, integral_const_mul, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hfin : (1 + 2 * Real.pi) * (240 * (L * b)) ≤ 2 * Real.pi * b := by
    have hpi := Real.pi_gt_three
    have : (1 + 2 * Real.pi) * (240 * L) ≤ 2 * Real.pi := by
      have h1 : 240 * L ≤ 4 / 5 := by linarith
      nlinarith
    nlinarith
  have : (1 + 2 * Real.pi) * ∫ r in Ioo (-120 : ℝ) 120, G r ≤ (1 + 2 * Real.pi) * (240 * (L * b)) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  linarith

/-- **Positivity at reach 1/300.** -/
theorem posAt_climb : PosAt (1 / 300) := by
  intro f hf hfs
  have hlog : (1 / 300 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb hf.1 hf.2.1 (by norm_num) le_rfl hfs)

#print axioms posAt_climb

end
end N.Climb
