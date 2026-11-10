import Climb4

/-! **126, fifth climb: to reach 1/7.** Integrate the pole-free bound over the band instead of
taking its maximum: |F(r)|² ≤ (L/2)⁴ (1.25 r² + 1/2)² L ∫|f|² for |r| ≤ 2/L, and
∫_{−R}^{R} (1.25 r² + 1/2)² dr = 2 (0.3125 R⁵ + (1.25/3) R³ + R/4). Slowing ≥ 0 above 10 and
≥ 0.64 above 14. Space wins up to reach 1/7. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

/-- Space's slowing is at least 0.64 above frequency 14. -/
theorem gammaBracket_ge_14 {r : ℝ} (hr : 14 ≤ |r|) : 0.64 ≤ EF.gammaBracket r := by
  have ht : (7 : ℝ) ≤ |r / 2| := by rw [abs_div]; norm_num; linarith
  have hst := StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num)
    (t := r / 2) (by linarith)
  have heq : EF.gammaBracket r =
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    push_cast
    ring
  have hlog : 1.9 ≤ Real.log |r / 2| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h19 : Real.exp 1.9 ^ 10 = Real.exp 1 ^ 19 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 19 < (2.7182818286 : ℝ) ^ 19 := by gcongr
    have h2 : Real.exp 1.9 ^ 10 ≤ (7 : ℝ) ^ 10 := by rw [h19]; nlinarith
    have h3 : Real.exp 1.9 ≤ 7 :=
      (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h2
    linarith
  have hpi := log_pi_le
  have ht2 : 5 / (r / 2) ^ 2 ≤ 5 / 49 := by
    have : (49 : ℝ) ≤ (r / 2) ^ 2 := by rw [← sq_abs]; nlinarith
    gcongr
  rw [heq]
  have := (abs_le.mp hst).1
  have h5 : (5 : ℝ) / 49 ≤ 0.11 := by norm_num
  linarith

/-- The band polynomial integrates exactly. -/
lemma poly_int {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Ioo (-R) R, (1.25 * r ^ 2 + 0.5) ^ 2 = 2 * (0.3125 * R ^ 5 + 1.25 / 3 * R ^ 3 + R / 4) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun x : ℝ => 0.3125 * x ^ 5 + 1.25 / 3 * x ^ 3 + x / 4)
      ((1.25 * x ^ 2 + 0.5) ^ 2) x := by
    intro x _
    have h := (((hasDerivAt_pow 5 x).const_mul 0.3125).add ((hasDerivAt_pow 3 x).const_mul (1.25 / 3))).add
      ((hasDerivAt_id x).div_const 4)
    convert h using 1
    · funext y; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The pole-free band bound, integrated. -/
lemma band_int' {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ} (hL : 0 < L)
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) {R : ℝ} (hR0 : 0 ≤ R) (hRL : R * (L / 2) ≤ 1)
    (hL4 : L / 2 ≤ 2) (hG : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2)) :
    ∫ r in Ioo (-R) R, ‖paperFT f r‖ ^ 2 ≤
      (L / 2) ^ 4 * (L * ∫ u, ‖f u‖ ^ 2) * (2 * (0.3125 * R ^ 5 + 1.25 / 3 * R ^ 3 + R / 4)) := by
  set b := ∫ u, ‖f u‖ ^ 2
  have ha0 : 0 ≤ ∫ u, ‖f u‖ := integral_nonneg fun u => norm_nonneg _
  have hCS := sq_integral_norm_le hf.1.continuous hL hfs
  have hpt : ∀ r ∈ Ioo (-R) R, ‖paperFT f r‖ ^ 2 ≤ (L / 2) ^ 4 * (L * b) * (1.25 * r ^ 2 + 0.5) ^ 2 := by
    intro r hr
    have hr' : |r| < R := abs_lt.mpr hr
    have hr0 : 0 ≤ |r| := abs_nonneg r
    have hrL : |r| * (L / 2) ≤ 1 := by nlinarith
    have hbd := norm_paperFT_le_of_poleFree hf hfs hL4 hrL
    have hK : r ^ 2 + (1 / 2 + |r|) / 2 ≤ 1.25 * r ^ 2 + 0.5 := by
      nlinarith [sq_nonneg (|r| - 1), sq_abs r]
    have hbd' : ‖paperFT f r‖ ≤ (L / 2) ^ 2 * (1.25 * r ^ 2 + 0.5) * ∫ u, ‖f u‖ := by
      refine hbd.trans ?_
      have : 0 ≤ r ^ 2 + (1 / 2 + |r|) / 2 := by positivity
      gcongr
    calc ‖paperFT f r‖ ^ 2 ≤ ((L / 2) ^ 2 * (1.25 * r ^ 2 + 0.5) * ∫ u, ‖f u‖) ^ 2 := by gcongr
      _ = (L / 2) ^ 4 * (∫ u, ‖f u‖) ^ 2 * (1.25 * r ^ 2 + 0.5) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hpoly : IntegrableOn (fun r : ℝ => (L / 2) ^ 4 * (L * b) * (1.25 * r ^ 2 + 0.5) ^ 2) (Ioo (-R) R) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have := setIntegral_mono_on hG.integrableOn hpoly measurableSet_Ioo hpt
  rw [integral_const_mul, poly_int hR0] at this
  exact this

/-- **Space alone is positive on pole-free curves of reach 1/7.** -/
theorem space_positive_climb5 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 7) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have h14 := band_int' hf hL hfs (R := 14) (by norm_num) (by linarith) (by linarith) hG
  have h10 := band_int' hf hL hfs (R := 10) (by norm_num) (by linarith) (by linarith) hG
  have hGi14 : Integrable (fun r => 0.64 * (Ioo (-14 : ℝ) 14).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hGi10 : Integrable (fun r => 2 * Real.pi * (Ioo (-10 : ℝ) 10).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hA : Integrable (fun r => 0.64 * G r - 0.64 * (Ioo (-14 : ℝ) 14).indicator G r) :=
    (hG.const_mul _).sub hGi14
  have hmono : ∫ r, (0.64 * G r - 0.64 * (Ioo (-14 : ℝ) 14).indicator G r -
      2 * Real.pi * (Ioo (-10 : ℝ) 10).indicator G r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono (hA.sub hGi10) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases h1 : r ∈ Ioo (-10 : ℝ) 10
    · have h2 : r ∈ Ioo (-14 : ℝ) 14 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      simp only [indicator_of_mem h1, indicator_of_mem h2]
      have := gammaBracket_gt r
      nlinarith
    · have hr10 : 10 ≤ |r| := by
        by_contra h
        exact h1 (abs_lt.mp (not_le.mp h))
      simp only [indicator_of_notMem h1, mul_zero, sub_zero]
      by_cases h2 : r ∈ Ioo (-14 : ℝ) 14
      · simp only [indicator_of_mem h2, sub_self]
        have := gammaBracket_nonneg_10 hr10
        positivity
      · simp only [indicator_of_notMem h2, mul_zero, sub_zero]
        have hr' : 14 ≤ |r| := by
          by_contra h
          exact h2 (abs_lt.mp (not_le.mp h))
        have := gammaBracket_ge_14 hr'
        nlinarith
  rw [integral_sub hA hGi10, integral_sub (hG.const_mul _) hGi14, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hL5 : L ^ 5 ≤ (1 / 7) ^ 5 := pow_le_pow_left₀ hL.le hLL 5
  have hfin : 0.64 * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 14 ^ 5 + 1.25 / 3 * 14 ^ 3 + 14 / 4))) +
      2 * Real.pi * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 10 ^ 5 + 1.25 / 3 * 10 ^ 3 + 10 / 4)))
      ≤ 0.64 * (2 * Real.pi * b) := by
    have e : 0.64 * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 14 ^ 5 + 1.25 / 3 * 14 ^ 3 + 14 / 4))) +
        2 * Real.pi * ((L / 2) ^ 4 * (L * b) * (2 * (0.3125 * 10 ^ 5 + 1.25 / 3 * 10 ^ 3 + 10 / 4))) =
        (0.64 * (2 * (0.3125 * 14 ^ 5 + 1.25 / 3 * 14 ^ 3 + 14 / 4)) / 16 +
          2 * Real.pi * (2 * (0.3125 * 10 ^ 5 + 1.25 / 3 * 10 ^ 3 + 10 / 4)) / 16) * L ^ 5 * b := by ring
    rw [e]
    have hc0 : 0 ≤ 0.64 * (2 * (0.3125 * 14 ^ 5 + 1.25 / 3 * 14 ^ 3 + 14 / 4)) / 16 +
        2 * Real.pi * (2 * (0.3125 * 10 ^ 5 + 1.25 / 3 * 10 ^ 3 + 10 / 4)) / 16 := by positivity
    calc _ ≤ (0.64 * (2 * (0.3125 * 14 ^ 5 + 1.25 / 3 * 14 ^ 3 + 14 / 4)) / 16 +
          2 * Real.pi * (2 * (0.3125 * 10 ^ 5 + 1.25 / 3 * 10 ^ 3 + 10 / 4)) / 16) * (1 / 7) ^ 5 * b := by
          gcongr
      _ ≤ 0.64 * (2 * Real.pi * b) := by
          rw [show 0.64 * (2 * Real.pi * b) = (0.64 * (2 * Real.pi)) * b by ring]
          refine mul_le_mul_of_nonneg_right ?_ hb0
          norm_num
          nlinarith
  have := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  have := mul_le_mul_of_nonneg_left h14 (show (0 : ℝ) ≤ 0.64 by norm_num)
  linarith

/-- **Positivity at reach 1/7.** -/
theorem posAt_climb5 : PosAt (1 / 7) := by
  intro f hf hfs
  have hlog : (1 / 7 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb5 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb5

end
end N.Climb
