import Climb6

/-! **126, seventh climb: to reach 2/9.** Space's slowing climbs with frequency (μ is monotone), and
Stirling bounds it from below on each band: > −2π below 2, ≥ −5.15 from 2, ≥ −1.46 from 4, ≥ −0.5
from 6, ≥ −0.27 from 7, ≥ −0.02 from 8, ≥ 0.14 from 9. Charging each band only its own cost, and
bounding the pole-free bands' energy by the integrated second-order remainder, space wins up to
reach 2/9. -/

namespace N.Climb

set_option maxHeartbeats 1000000

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

lemma log_ge_pow_two {x : ℝ} (hx : 0 < x) (n : ℕ) :
    n * Real.log 2 + (1 - 2 ^ n / x) ≤ Real.log x := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx h2n)
  rw [Real.log_div hx.ne' h2n.ne', Real.log_pow, inv_div] at h
  linarith

lemma slow_t0 {r : ℝ} (t0 : ℝ) (ht0 : 1 / 2 ≤ t0) (hr : 2 * t0 ≤ |r|) (n : ℕ) :
    (1 / 2) * (n * 0.6931471803 + (1 - 2 ^ n / t0 ^ 2)) - 4 / t0 ^ 2 - 1.15 ≤ EF.gammaBracket r := by
  have h := slowing_of_stirling ht0 hr
  have hl := log_ge_pow_two (x := t0 ^ 2) (by positivity) n
  have h2 := Real.log_two_gt_d9
  have hpi := log_pi_le
  have : (n : ℝ) * 0.6931471803 ≤ n * Real.log 2 := by gcongr
  nlinarith

/-- The slowing as a step function of |r|. -/
theorem slowing_step (r : ℝ) :
    0.14 - (0.16 * (if |r| < 9 then 1 else 0) + 0.25 * (if |r| < 8 then 1 else 0) +
      0.23 * (if |r| < 7 then 1 else 0) + 0.96 * (if |r| < 6 then 1 else 0) +
      3.69 * (if |r| < 4 then 1 else 0) + (2 * Real.pi - 5.15) * (if |r| < 2 then 1 else 0))
      ≤ EF.gammaBracket r := by
  have gg := gammaBracket_gt r
  have hpi := Real.pi_gt_d2
  rcases lt_or_ge |r| 2 with c0 | d0
  · rw [if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 4 with c1 | d1
  · have h1 := slow_t0 (r := r) 1 (by norm_num) (by linarith) 0
    have h2 : (-5.15 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 : ℝ) ^ 2)) - 4 / (1 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 4 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 6 with c2 | d2
  · have h1 := slow_t0 (r := r) 2 (by norm_num) (by linarith) 2
    have h2 : (-1.46 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (2 : ℝ) ^ 2)) - 4 / (2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 7 with c3 | d3
  · have h1 := slow_t0 (r := r) 3 (by norm_num) (by linarith) 3
    have h2 : (-0.5 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (3 : ℝ) ^ 2)) - 4 / (3 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 8 with c4 | d4
  · have h1 := slow_t0 (r := r) 3.5 (by norm_num) (by linarith) 3
    have h2 : (-0.27 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (3.5 : ℝ) ^ 2)) - 4 / (3.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 9 with c5 | d5
  · have h1 := slow_t0 (r := r) 4 (by norm_num) (by linarith) 4
    have h2 : (-0.02 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (4 : ℝ) ^ 2)) - 4 / (4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  have h1 := slow_t0 (r := r) 4.5 (by norm_num) (by linarith) 4
  have h2 : (0.14 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (4.5 : ℝ) ^ 2)) - 4 / (4.5 : ℝ) ^ 2 - 1.15 := by norm_num
  rw [if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
  linarith

lemma ind_eq (G : ℝ → ℝ) (R r : ℝ) :
    (Ioo (-R) R).indicator G r = (if |r| < R then 1 else 0) * G r := by
  by_cases h : |r| < R
  · rw [indicator_of_mem (show r ∈ Ioo (-R) R from abs_lt.mp h), if_pos h, one_mul]
  · rw [indicator_of_notMem (show r ∉ Ioo (-R) R from fun hm => h (abs_lt.mpr hm)), if_neg h, zero_mul]

/-- **Space alone is positive on pole-free curves of reach 2/9.** -/
theorem space_positive_climb7 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 2 / 9) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have hL4 : L / 2 ≤ 2 := by linarith
  have B : ∀ R : ℝ, 0 ≤ R → R ≤ 9 → ∫ r in Ioo (-R) R, G r ≤
      (L / 2) ^ 4 * (L * b) * (2 * (0.3125 * R ^ 5 + 1.25 / 3 * R ^ 3 + R / 4)) :=
    fun R h0 h9 => band_int' hf hL hfs h0 (by nlinarith) hL4 hG
  set I : ℝ → ℝ → ℝ := fun e R => e * (Ioo (-R) R).indicator G 0 with hI
  have hi : ∀ R : ℝ, Integrable (fun r => (Ioo (-R) R).indicator G r) :=
    fun R => hG.indicator measurableSet_Ioo
  set H : ℝ → ℝ := fun r => 0.16 * (Ioo (-9 : ℝ) 9).indicator G r + 0.25 * (Ioo (-8 : ℝ) 8).indicator G r +
    0.23 * (Ioo (-7 : ℝ) 7).indicator G r + 0.96 * (Ioo (-6 : ℝ) 6).indicator G r +
    3.69 * (Ioo (-4 : ℝ) 4).indicator G r + (2 * Real.pi - 5.15) * (Ioo (-2 : ℝ) 2).indicator G r with hH
  have hHi : Integrable H :=
    (((((hi 9).const_mul _).add ((hi 8).const_mul _)).add ((hi 7).const_mul _)).add
      ((hi 6).const_mul _)).add ((hi 4).const_mul _) |>.add ((hi 2).const_mul _)
  have hmono : ∫ r, (0.14 * G r - H r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub hHi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    have hs := mul_le_mul_of_nonneg_left (slowing_step r) hG0
    simp only [hH, ind_eq]
    nlinarith
  have hHint : ∫ r, H r = 0.16 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.25 * (∫ r in Ioo (-8 : ℝ) 8, G r) +
      0.23 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.96 * (∫ r in Ioo (-6 : ℝ) 6, G r) +
      3.69 * (∫ r in Ioo (-4 : ℝ) 4, G r) + (2 * Real.pi - 5.15) * (∫ r in Ioo (-2 : ℝ) 2, G r) := by
    simp only [hH]
    rw [integral_add _ ((hi 2).const_mul _), integral_add _ ((hi 4).const_mul _),
      integral_add _ ((hi 6).const_mul _), integral_add _ ((hi 7).const_mul _),
      integral_add ((hi 9).const_mul _) ((hi 8).const_mul _)]
    · simp only [integral_const_mul, integral_indicator measurableSet_Ioo]
    all_goals first
      | exact (((hi 9).const_mul _).add ((hi 8).const_mul _))
      | exact ((((hi 9).const_mul _).add ((hi 8).const_mul _)).add ((hi 7).const_mul _))
      | exact (((((hi 9).const_mul _).add ((hi 8).const_mul _)).add ((hi 7).const_mul _)).add
          ((hi 6).const_mul _))
      | exact ((((((hi 9).const_mul _).add ((hi 8).const_mul _)).add ((hi 7).const_mul _)).add
          ((hi 6).const_mul _)).add ((hi 4).const_mul _))
  rw [integral_sub (hG.const_mul _) hHi, integral_const_mul, hPl, hHint] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  set k := (L / 2) ^ 4 * (L * b) with hk
  have hk0 : 0 ≤ k := by positivity
  have b9 := B 9 (by norm_num) le_rfl
  have b8 := B 8 (by norm_num) (by norm_num)
  have b7 := B 7 (by norm_num) (by norm_num)
  have b6 := B 6 (by norm_num) (by norm_num)
  have b4 := B 4 (by norm_num) (by norm_num)
  have b2 := B 2 (by norm_num) (by norm_num)
  have hc2 : 0 ≤ 2 * Real.pi - 5.15 := by linarith
  have hsum : 0.16 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.25 * (∫ r in Ioo (-8 : ℝ) 8, G r) +
      0.23 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.96 * (∫ r in Ioo (-6 : ℝ) 6, G r) +
      3.69 * (∫ r in Ioo (-4 : ℝ) 4, G r) + (2 * Real.pi - 5.15) * (∫ r in Ioo (-2 : ℝ) 2, G r) ≤
      k * (0.16 * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) +
        0.25 * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) +
        0.23 * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4)) +
        0.96 * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4)) +
        3.69 * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4)) +
        (2 * Real.pi - 5.15) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) := by
    have e2 := mul_le_mul_of_nonneg_left b2 hc2
    have e9 := mul_le_mul_of_nonneg_left b9 (show (0 : ℝ) ≤ 0.16 by norm_num)
    have e8 := mul_le_mul_of_nonneg_left b8 (show (0 : ℝ) ≤ 0.25 by norm_num)
    have e7 := mul_le_mul_of_nonneg_left b7 (show (0 : ℝ) ≤ 0.23 by norm_num)
    have e6 := mul_le_mul_of_nonneg_left b6 (show (0 : ℝ) ≤ 0.96 by norm_num)
    have e4 := mul_le_mul_of_nonneg_left b4 (show (0 : ℝ) ≤ 3.69 by norm_num)
    have : (2 * Real.pi - 5.15) * (k * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) =
      k * ((2 * Real.pi - 5.15) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) := by ring
    linarith
  have hL5 : k ≤ (1 / 9) ^ 4 * (2 / 9) * b := by
    simp only [hk]
    have h1 : (L / 2) ^ 4 ≤ (1 / 9) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : L * b ≤ 2 / 9 * b := mul_le_mul_of_nonneg_right hLL hb0
    calc (L / 2) ^ 4 * (L * b) ≤ (1 / 9) ^ 4 * (2 / 9 * b) := by gcongr
      _ = _ := by ring
  have hfin : (1 / 9) ^ 4 * (2 / 9) * (0.16 * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) +
        0.25 * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) +
        0.23 * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4)) +
        0.96 * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4)) +
        3.69 * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4)) +
        (2 * Real.pi - 5.15) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) ≤ 0.14 * (2 * Real.pi) := by
    norm_num; nlinarith
  have hpos : 0 ≤ (0.16 * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) +
        0.25 * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) +
        0.23 * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4)) +
        0.96 * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4)) +
        3.69 * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4)) +
        (2 * Real.pi - 5.15) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4)) : ℝ) := by positivity
  have f1 := mul_le_mul_of_nonneg_right hL5 hpos
  have f2 := mul_le_mul_of_nonneg_right hfin hb0
  set S := (0.16 * (2 * (0.3125 * 9 ^ 5 + 1.25 / 3 * 9 ^ 3 + 9 / 4)) +
        0.25 * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) +
        0.23 * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4)) +
        0.96 * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4)) +
        3.69 * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4)) +
        (2 * Real.pi - 5.15) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4)) : ℝ)
  have f3 : (1 / 9) ^ 4 * (2 / 9) * b * S = (1 / 9) ^ 4 * (2 / 9) * S * b := by ring
  have f4 : k * S = S * k := by ring
  nlinarith

/-- **Positivity at reach 2/9.** -/
theorem posAt_climb7 : PosAt (2 / 9) := by
  intro f hf hfs
  have hlog : (2 / 9 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb7 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb7

end
end N.Climb
