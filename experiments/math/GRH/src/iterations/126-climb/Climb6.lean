import Climb5

/-! **126, sixth climb: to reach 1/6.** Sharper slowing from the real-part Stirling estimate
|Re ψ(1/4 + it) − ½ log(1/16 + t²)| ≤ 4/t²: slowing ≥ 0 above frequency 9 and ≥ 0.48 above 12.
Same integrated pole-free band bound as `Climb5`. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

lemma slowing_of_stirling {r t0 : ℝ} (ht0 : 1 / 2 ≤ t0) (hr : 2 * t0 ≤ |r|) :
    (1 / 2) * Real.log (t0 ^ 2) - 4 / t0 ^ 2 - Real.log Real.pi ≤ EF.gammaBracket r := by
  have ht : t0 ≤ |r / 2| := by rw [abs_div]; norm_num; linarith
  have hst := StirlingVert.re_digamma_stirling (a := 1 / 4) (by norm_num) (by norm_num)
    (t := r / 2) (by linarith)
  have heq : EF.gammaBracket r =
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    push_cast
    ring
  have hsq : t0 ^ 2 ≤ (r / 2) ^ 2 := by rw [← sq_abs (r / 2)]; gcongr
  have hlog : Real.log (t0 ^ 2) ≤ Real.log ((1 / 4) ^ 2 + (r / 2) ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have herr : 4 / (r / 2) ^ 2 ≤ 4 / t0 ^ 2 := by gcongr
  rw [heq]
  have := (abs_le.mp hst).1
  linarith

/-- Slowing ≥ 0 above frequency 9. -/
theorem gammaBracket_nonneg_9 {r : ℝ} (hr : 9 ≤ |r|) : 0 ≤ EF.gammaBracket r := by
  have h := slowing_of_stirling (t0 := 4.5) (by norm_num) (by norm_num; linarith)
  have hlog : 3 ≤ Real.log ((4.5 : ℝ) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
    rw [h3]; norm_num; nlinarith
  have hpi := log_pi_le
  norm_num at h hlog
  linarith

/-- Slowing ≥ 0.48 above frequency 12. -/
theorem gammaBracket_ge_12 {r : ℝ} (hr : 12 ≤ |r|) : 0.48 ≤ EF.gammaBracket r := by
  have h := slowing_of_stirling (t0 := 6) (by norm_num) (by norm_num; linarith)
  have hlog : 3.5 ≤ Real.log ((6 : ℝ) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h7 : Real.exp 3.5 ^ 2 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 := by gcongr
    have h2 : Real.exp 3.5 ^ 2 ≤ (36 : ℝ) ^ 2 := by rw [h7]; nlinarith
    have h3 : Real.exp 3.5 ≤ 36 :=
      (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h2
    norm_num; linarith
  have hpi := log_pi_le
  norm_num at h hlog
  linarith

/-- **Space alone is positive on pole-free curves of reach 1/6.** -/
theorem space_positive_climb6 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 6) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
    0 ≤ ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r := by
  set G : ℝ → ℝ := fun r => ‖paperFT f r‖ ^ 2 with hGdef
  by_cases hint : Integrable (fun r => G r * EF.gammaBracket r)
  swap
  · simp only [hGdef] at hint; rw [integral_undef hint]
  have hc : Continuous f := hf.1.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hf.2.1
  have hF : Integrable (𝓕 f) := EF.integrable_fourier_of_contDiff_two hf.1 hf.2.1
  have hG : Integrable G := integrable_sq_paperFT hF
  set b := ∫ u, ‖f u‖ ^ 2 with hb
  have hb0 : 0 ≤ b := integral_nonneg fun u => by positivity
  have hPl : ∫ r, G r = 2 * Real.pi * b := plancherel_paperFT hc hfi hF
  have h14 := band_int' hf hL hfs (R := 12) (by norm_num) (by linarith) (by linarith) hG
  have h10 := band_int' hf hL hfs (R := 9) (by norm_num) (by linarith) (by linarith) hG
  have hGi14 : Integrable (fun r => 0.48 * (Ioo (-12 : ℝ) 12).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hGi10 : Integrable (fun r => 2 * Real.pi * (Ioo (-9 : ℝ) 9).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hA : Integrable (fun r => 0.48 * G r - 0.48 * (Ioo (-12 : ℝ) 12).indicator G r) :=
    (hG.const_mul _).sub hGi14
  have hmono : ∫ r, (0.48 * G r - 0.48 * (Ioo (-12 : ℝ) 12).indicator G r -
      2 * Real.pi * (Ioo (-9 : ℝ) 9).indicator G r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono (hA.sub hGi10) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases h1 : r ∈ Ioo (-9 : ℝ) 9
    · have h2 : r ∈ Ioo (-12 : ℝ) 12 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      simp only [indicator_of_mem h1, indicator_of_mem h2]
      have := gammaBracket_gt r
      nlinarith
    · have hr10 : 9 ≤ |r| := by
        by_contra h
        exact h1 (abs_lt.mp (not_le.mp h))
      simp only [indicator_of_notMem h1, mul_zero, sub_zero]
      by_cases h2 : r ∈ Ioo (-12 : ℝ) 12
      · simp only [indicator_of_mem h2, sub_self]
        have := gammaBracket_nonneg_9 hr10
        positivity
      · simp only [indicator_of_notMem h2, mul_zero, sub_zero]
        have hr' : 12 ≤ |r| := by
          by_contra h
          exact h2 (abs_lt.mp (not_le.mp h))
        have := gammaBracket_ge_12 hr'
        nlinarith
  rw [integral_sub hA hGi10, integral_sub (hG.const_mul _) hGi14, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hL5 : L ^ 5 ≤ (1 / 6) ^ 5 := pow_le_pow_left₀ hL.le hLL 5
  have hfin : 0.48 * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 12 ^ 5 + 1.25 / 3 * 12 ^ 3 + 12 / 4))) +
      2 * Real.pi * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)))
      ≤ 0.48 * (2 * Real.pi * b) := by
    have e : 0.48 * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 12 ^ 5 + 1.25 / 3 * 12 ^ 3 + 12 / 4))) +
        2 * Real.pi * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4))) =
        (0.48 * (2 * (0.3125 * 12 ^ 5 + 1.25 / 3 * 12 ^ 3 + 12 / 4)) / 16 +
          2 * Real.pi * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) / 16) * L ^ 5 * b := by ring
    rw [e]
    have hc0 : 0 ≤ 0.48 * (2 * (0.3125 * 12 ^ 5 + 1.25 / 3 * 12 ^ 3 + 12 / 4)) / 16 +
        2 * Real.pi * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) / 16 := by positivity
    calc _ ≤ (0.48 * (2 * (0.3125 * 12 ^ 5 + 1.25 / 3 * 12 ^ 3 + 12 / 4)) / 16 +
          2 * Real.pi * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) / 16) * (1 / 6) ^ 5 * b := by
          gcongr
      _ ≤ 0.48 * (2 * Real.pi * b) := by
          rw [show 0.48 * (2 * Real.pi * b) = (0.48 * (2 * Real.pi)) * b by ring]
          refine mul_le_mul_of_nonneg_right ?_ hb0
          norm_num
          nlinarith
  have := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  have := mul_le_mul_of_nonneg_left h14 (show (0 : ℝ) ≤ 0.48 by norm_num)
  linarith

/-- **Positivity at reach 1/6.** -/
theorem posAt_climb6 : PosAt (1 / 6) := by
  intro f hf hfs
  have hlog : (1 / 6 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb6 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb6

end
end N.Climb
