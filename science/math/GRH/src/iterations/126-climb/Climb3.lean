import Climb2

/-! **126, third climb: to reach 1/14, using pole-freeness.** A pole-free curve has F(±i/2) = 0,
so below frequency 2/L its transform is a second-order remainder:
|F(r)| ≤ (L/2)² (r² + (1/2+|r|)/2) ∫|f| (123). On the band |r| < 20 this is at most
(L/2)²·410.25·∫|f|, so the band's energy is at most 40·(L/2)⁴·410.25²·L·∫|f|², of order L⁵ instead
of L. Above 20 the slowing is ≥ 1 (Stirling). Space wins up to reach 1/14. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

/-- Space's slowing is at least 1 above frequency 20. -/
theorem gammaBracket_ge_20 {r : ℝ} (hr : 20 ≤ |r|) : 1 ≤ EF.gammaBracket r := by
  have ht : (10 : ℝ) ≤ |r / 2| := by rw [abs_div]; norm_num; linarith
  have hst := StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num)
    (t := r / 2) (by linarith)
  have heq : EF.gammaBracket r =
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    push_cast
    ring
  have hlog : 2.25 ≤ Real.log |r / 2| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h9 : Real.exp 2.25 ^ 4 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 9 < (2.7182818286 : ℝ) ^ 9 := by gcongr
    have h2 : Real.exp 2.25 ^ 4 ≤ (10 : ℝ) ^ 4 := by rw [h9]; nlinarith
    have h3 : Real.exp 2.25 ≤ 10 :=
      (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h2
    linarith
  have hpi := log_pi_le
  have ht2 : 5 / (r / 2) ^ 2 ≤ 5 / 100 := by
    have : (100 : ℝ) ≤ (r / 2) ^ 2 := by rw [← sq_abs]; nlinarith
    gcongr
  rw [heq]
  have := (abs_le.mp hst).1
  have h5 : (5 : ℝ) / 100 = 0.05 := by norm_num
  linarith

/-- **Space alone is positive on pole-free curves of reach 1/14.** -/
theorem space_positive_climb3 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 14) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
    0 ≤ ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r := by
  set G : ℝ → ℝ := fun r => ‖paperFT f r‖ ^ 2 with hGdef
  by_cases hint : Integrable (fun r => G r * EF.gammaBracket r)
  swap
  · simp only [hGdef] at hint; rw [integral_undef hint]
  have hc : Continuous f := hf.1.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hf.2.1
  have hF : Integrable (𝓕 f) := EF.integrable_fourier_of_contDiff_two hf.1 hf.2.1
  have hG : Integrable G := integrable_sq_paperFT hF
  set a := ∫ u, ‖f u‖ with ha
  set b := ∫ u, ‖f u‖ ^ 2 with hb
  have ha0 : 0 ≤ a := integral_nonneg fun u => norm_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun u => by positivity
  have hPl : ∫ r, G r = 2 * Real.pi * b := plancherel_paperFT hc hfi hF
  have hCS : a ^ 2 ≤ L * b := sq_integral_norm_le hc hL hfs
  set M : ℝ := (L / 2) ^ 4 * 410.25 ^ 2 * (L * b) with hM
  have hpt : ∀ r ∈ Ioo (-20 : ℝ) 20, G r ≤ M := by
    intro r hr
    have hr' : |r| < 20 := abs_lt.mpr hr
    have hr0 : 0 ≤ |r| := abs_nonneg r
    have hrL : |r| * (L / 2) ≤ 1 := by nlinarith
    have hbd := norm_paperFT_le_of_poleFree hf hfs (by linarith) hrL
    have hK : r ^ 2 + (1 / 2 + |r|) / 2 ≤ 410.25 := by
      have : r ^ 2 ≤ 20 ^ 2 := by rw [← sq_abs]; nlinarith
      norm_num at this ⊢; linarith
    have hbd' : ‖paperFT f r‖ ≤ (L / 2) ^ 2 * 410.25 * a := by
      refine hbd.trans ?_
      gcongr
    have hsq : G r ≤ ((L / 2) ^ 2 * 410.25 * a) ^ 2 := by
      simp only [hGdef]; gcongr
    refine hsq.trans ?_
    rw [hM, show ((L / 2) ^ 2 * 410.25 * a) ^ 2 = (L / 2) ^ 4 * 410.25 ^ 2 * a ^ 2 by ring]
    gcongr
  have hlow : ∫ r in Ioo (-20 : ℝ) 20, G r ≤ 40 * M := by
    have := setIntegral_mono_on hG.integrableOn
      (integrableOn_const (C := M) (by simp)) measurableSet_Ioo hpt
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at this
    norm_num at this
    linarith
  have hGi : Integrable (fun r => (1 + 2 * Real.pi) * (Ioo (-20 : ℝ) 20).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hmono : ∫ r, (G r - (1 + 2 * Real.pi) * (Ioo (-20 : ℝ) 20).indicator G r)
      ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono (hG.sub hGi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases hr : r ∈ Ioo (-20 : ℝ) 20
    · simp only [indicator_of_mem hr]
      have := gammaBracket_gt r
      nlinarith
    · simp only [indicator_of_notMem hr, mul_zero, sub_zero]
      have hr' : 20 ≤ |r| := by
        by_contra h
        exact hr (abs_lt.mp (not_le.mp h))
      have := gammaBracket_ge_20 hr'
      nlinarith
  rw [integral_sub hG hGi, integral_const_mul, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hL5 : L ^ 5 ≤ (1 / 14) ^ 5 := pow_le_pow_left₀ hL.le hLL 5
  have hfin : (1 + 2 * Real.pi) * (40 * M) ≤ 2 * Real.pi * b := by
    have e : (1 + 2 * Real.pi) * (40 * M) = (1 + 2 * Real.pi) * (40 * 410.25 ^ 2 / 16) * L ^ 5 * b := by
      rw [hM]; ring
    rw [e]
    have hc0 : 0 ≤ (1 + 2 * Real.pi) * (40 * 410.25 ^ 2 / 16) := by positivity
    calc (1 + 2 * Real.pi) * (40 * 410.25 ^ 2 / 16) * L ^ 5 * b
        ≤ (1 + 2 * Real.pi) * (40 * 410.25 ^ 2 / 16) * (1 / 14) ^ 5 * b := by gcongr
      _ ≤ 2 * Real.pi * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb0
          norm_num
          nlinarith
  have : (1 + 2 * Real.pi) * ∫ r in Ioo (-20 : ℝ) 20, G r ≤ (1 + 2 * Real.pi) * (40 * M) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  linarith

/-- **Positivity at reach 1/14.** -/
theorem posAt_climb3 : PosAt (1 / 14) := by
  intro f hf hfs
  have hlog : (1 / 14 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb3 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb3

end
end N.Climb
