import Climb

/-! **126, second climb: to reach 1/64.** Same argument as `Climb.lean` with a sharper split
frequency: Stirling gives slowing ≥ 1.8 already above frequency 44, so the low band is 88 wide and
space wins up to reach 1/64. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

lemma log_pi_le : Real.log Real.pi ≤ 1.15 := by
  rw [Real.log_le_iff_le_exp Real.pi_pos]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.15 by norm_num)
  have h3 : Real.exp 1.15 = Real.exp 1 * Real.exp 0.15 := by rw [← Real.exp_add]; norm_num
  have := Real.pi_lt_d2
  rw [h3]
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.15]

/-- Space's slowing is at least 1.8 above frequency 44. -/
theorem gammaBracket_ge_44 {r : ℝ} (hr : 44 ≤ |r|) : 1.8 ≤ EF.gammaBracket r := by
  have ht : (22 : ℝ) ≤ |r / 2| := by rw [abs_div]; norm_num; linarith
  have hst := StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num)
    (t := r / 2) (by linarith)
  have heq : EF.gammaBracket r =
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    push_cast
    ring
  have hlog : 3 ≤ Real.log |r / 2| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
    rw [h3]
    nlinarith
  have hpi := log_pi_le
  have ht2 : 5 / (r / 2) ^ 2 ≤ 5 / 484 := by
    have : (484 : ℝ) ≤ (r / 2) ^ 2 := by rw [← sq_abs]; nlinarith
    gcongr
  rw [heq]
  have := (abs_le.mp hst).1
  have h5 : (5 : ℝ) / 484 ≤ 0.05 := by norm_num
  have h6 : (1.8 : ℝ) = 3 - 0.05 - 1.15 := by norm_num
  linarith

/-- **Space alone is positive at reach 1/64.** -/
theorem space_positive_climb2 {f : ℝ → ℂ} (hC2 : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 64) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have hpt : ∀ r ∈ Ioo (-44 : ℝ) 44, G r ≤ L * b := by
    intro r _
    have h1 : ‖paperFT f r‖ ≤ a := norm_paperFT_real_le f r
    have h0 : 0 ≤ ‖paperFT f r‖ := norm_nonneg _
    have : G r ≤ a ^ 2 := by simp only [hGdef]; gcongr
    linarith
  have hlow : ∫ r in Ioo (-44 : ℝ) 44, G r ≤ 88 * (L * b) := by
    have := setIntegral_mono_on hG.integrableOn
      (integrableOn_const (C := L * b) (by simp)) measurableSet_Ioo hpt
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at this
    norm_num at this
    linarith
  set k : ℝ := 1 + 2 * Real.pi / 1.8
  have hGi : Integrable (fun r => k * (Ioo (-44 : ℝ) 44).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hmono : ∫ r, (1.8 * G r - 1.8 * (k * (Ioo (-44 : ℝ) 44).indicator G r))
      ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub (hGi.const_mul _)) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases hr : r ∈ Ioo (-44 : ℝ) 44
    · simp only [indicator_of_mem hr, k]
      have := gammaBracket_gt r
      have e : 1.8 * G r - 1.8 * ((1 + 2 * Real.pi / 1.8) * G r) = -(2 * Real.pi) * G r := by ring
      rw [e]; nlinarith
    · simp only [indicator_of_notMem hr, mul_zero, sub_zero]
      have hr' : 44 ≤ |r| := by
        by_contra h
        exact hr (abs_lt.mp (not_le.mp h))
      have := gammaBracket_ge_44 hr'
      nlinarith
  rw [integral_sub (hG.const_mul _) (hGi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hfin : k * (88 * (L * b)) ≤ 2 * Real.pi * b := by
    have hkL : k * (88 * L) ≤ 2 * Real.pi := by
      have h1 : 88 * L ≤ 1.375 := by linarith
      have hk0 : 0 ≤ k := by positivity
      calc k * (88 * L) ≤ k * 1.375 := by gcongr
        _ ≤ 2 * Real.pi := by
            have e : k * 1.375 = 1.375 + 2 * Real.pi * (1.375 / 1.8) := by simp only [k]; ring
            rw [e]; norm_num; linarith
    nlinarith
  have : k * ∫ r in Ioo (-44 : ℝ) 44, G r ≤ k * (88 * (L * b)) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  nlinarith

/-- **Positivity at reach 1/64.** -/
theorem posAt_climb2 : PosAt (1 / 64) := by
  intro f hf hfs
  have hlog : (1 / 64 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb2 hf.1 hf.2.1 (by norm_num) le_rfl hfs)

#print axioms posAt_climb2

end
end N.Climb
