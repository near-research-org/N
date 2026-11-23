import Climb3

/-! **126, fourth climb: to reach 1/10.** Space's slowing is negative only at low frequency: it is
≥ 0 above frequency 10 and ≥ 1 above 20. So only the band |r| < 10 costs (at most 2π per unit of
energy), the band 10 ≤ |r| < 20 is free, and pole-freeness keeps both bands' energy of order L⁵.
Space wins up to reach 1/10. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

/-- Space's slowing is non-negative above frequency 10. -/
theorem gammaBracket_nonneg_10 {r : ℝ} (hr : 10 ≤ |r|) : 0 ≤ EF.gammaBracket r := by
  have ht : (5 : ℝ) ≤ |r / 2| := by rw [abs_div]; norm_num; linarith
  have hst := StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num)
    (t := r / 2) (by linarith)
  have heq : EF.gammaBracket r =
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    push_cast
    ring
  have hlog : 1.6 ≤ Real.log |r / 2| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h8 : Real.exp 1.6 ^ 5 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
    have h2 : Real.exp 1.6 ^ 5 ≤ (5 : ℝ) ^ 5 := by rw [h8]; nlinarith
    have h3 : Real.exp 1.6 ≤ 5 :=
      (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h2
    linarith
  have hpi := log_pi_le
  have ht2 : 5 / (r / 2) ^ 2 ≤ 5 / 25 := by
    have : (25 : ℝ) ≤ (r / 2) ^ 2 := by rw [← sq_abs]; nlinarith
    gcongr
  rw [heq]
  have := (abs_le.mp hst).1
  have h5 : (5 : ℝ) / 25 = 0.2 := by norm_num
  linarith

/-- On a band |r| < R ≤ 2/L, a pole-free curve's energy density is ≤ (L/2)⁴ K² L ∫|f|². -/
lemma band_pt {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 10)
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) {R K : ℝ} (hR : R ≤ 20)
    (hK : R ^ 2 + (1 / 2 + R) / 2 ≤ K) {r : ℝ} (hr : r ∈ Ioo (-R) R) :
    ‖paperFT f r‖ ^ 2 ≤ (L / 2) ^ 4 * K ^ 2 * (L * ∫ u, ‖f u‖ ^ 2) := by
  have hr' : |r| < R := abs_lt.mpr hr
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hrL : |r| * (L / 2) ≤ 1 := by nlinarith
  have hbd := norm_paperFT_le_of_poleFree hf hfs (by linarith) hrL
  have hKr : r ^ 2 + (1 / 2 + |r|) / 2 ≤ K := by
    have : r ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have ha0 : 0 ≤ ∫ u, ‖f u‖ := integral_nonneg fun u => norm_nonneg _
  have hCS := sq_integral_norm_le hf.1.continuous hL hfs
  have hbd' : ‖paperFT f r‖ ≤ (L / 2) ^ 2 * K * ∫ u, ‖f u‖ := by
    refine hbd.trans ?_
    have : 0 ≤ r ^ 2 + (1 / 2 + |r|) / 2 := by positivity
    gcongr
  calc ‖paperFT f r‖ ^ 2 ≤ ((L / 2) ^ 2 * K * ∫ u, ‖f u‖) ^ 2 := by gcongr
    _ = (L / 2) ^ 4 * K ^ 2 * (∫ u, ‖f u‖) ^ 2 := by ring
    _ ≤ _ := by gcongr

lemma band_int {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 10)
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) {R K : ℝ} (hR0 : 0 < R) (hR : R ≤ 20)
    (hK : R ^ 2 + (1 / 2 + R) / 2 ≤ K) (hG : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2)) :
    ∫ r in Ioo (-R) R, ‖paperFT f r‖ ^ 2 ≤ 2 * R * ((L / 2) ^ 4 * K ^ 2 * (L * ∫ u, ‖f u‖ ^ 2)) := by
  have := setIntegral_mono_on hG.integrableOn
    (integrableOn_const (C := (L / 2) ^ 4 * K ^ 2 * (L * ∫ u, ‖f u‖ ^ 2)) (by simp)) measurableSet_Ioo
    (fun r hr => band_pt hf hL hLL hfs hR hK hr)
  rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at this
  rw [show R - -R = 2 * R by ring, max_eq_left (by linarith)] at this
  exact this

/-- **Space alone is positive on pole-free curves of reach 1/10.** -/
theorem space_positive_climb4 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 10) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have h20 := band_int hf hL hLL hfs (R := 20) (K := 410.25) (by norm_num) le_rfl (by norm_num) hG
  have h10 := band_int hf hL hLL hfs (R := 10) (K := 105.25) (by norm_num) (by norm_num) (by norm_num) hG
  have hGi20 : Integrable (fun r => (Ioo (-20 : ℝ) 20).indicator G r) := hG.indicator measurableSet_Ioo
  have hGi10 : Integrable (fun r => 2 * Real.pi * (Ioo (-10 : ℝ) 10).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hmono : ∫ r, (G r - (Ioo (-20 : ℝ) 20).indicator G r - 2 * Real.pi * (Ioo (-10 : ℝ) 10).indicator G r)
      ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.sub hGi20).sub hGi10) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases h1 : r ∈ Ioo (-10 : ℝ) 10
    · have h2 : r ∈ Ioo (-20 : ℝ) 20 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      simp only [indicator_of_mem h1, indicator_of_mem h2]
      have := gammaBracket_gt r
      nlinarith
    · have hr10 : 10 ≤ |r| := by
        by_contra h
        exact h1 (abs_lt.mp (not_le.mp h))
      simp only [indicator_of_notMem h1, mul_zero, sub_zero]
      by_cases h2 : r ∈ Ioo (-20 : ℝ) 20
      · simp only [indicator_of_mem h2, sub_self]
        have := gammaBracket_nonneg_10 hr10
        positivity
      · simp only [indicator_of_notMem h2, sub_zero]
        have hr' : 20 ≤ |r| := by
          by_contra h
          exact h2 (abs_lt.mp (not_le.mp h))
        have := gammaBracket_ge_20 hr'
        nlinarith
  have hA : Integrable (fun r => G r - (Ioo (-20 : ℝ) 20).indicator G r) := hG.sub hGi20
  rw [integral_sub hA hGi10, integral_sub hG hGi20, integral_const_mul,
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hL5 : L ^ 5 ≤ (1 / 10) ^ 5 := pow_le_pow_left₀ hL.le hLL 5
  have hfin : 2 * 20 * ((L / 2) ^ 4 * 410.25 ^ 2 * (L * b)) +
      2 * Real.pi * (2 * 10 * ((L / 2) ^ 4 * 105.25 ^ 2 * (L * b))) ≤ 2 * Real.pi * b := by
    have e : 2 * 20 * ((L / 2) ^ 4 * 410.25 ^ 2 * (L * b)) +
        2 * Real.pi * (2 * 10 * ((L / 2) ^ 4 * 105.25 ^ 2 * (L * b))) =
        (40 * 410.25 ^ 2 / 16 + 2 * Real.pi * (20 * 105.25 ^ 2 / 16)) * L ^ 5 * b := by ring
    rw [e]
    have hc0 : 0 ≤ 40 * 410.25 ^ 2 / 16 + 2 * Real.pi * (20 * 105.25 ^ 2 / 16) := by positivity
    calc (40 * 410.25 ^ 2 / 16 + 2 * Real.pi * (20 * 105.25 ^ 2 / 16)) * L ^ 5 * b
        ≤ (40 * 410.25 ^ 2 / 16 + 2 * Real.pi * (20 * 105.25 ^ 2 / 16)) * (1 / 10) ^ 5 * b := by gcongr
      _ ≤ 2 * Real.pi * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb0
          norm_num
          nlinarith
  have := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  linarith

/-- **Positivity at reach 1/10.** -/
theorem posAt_climb4 : PosAt (1 / 10) := by
  intro f hf hfs
  have hlog : (1 / 10 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb4 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb4

end
end N.Climb
