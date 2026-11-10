import SlowC

/-! **126, tenth climb: to reach 3/8.** The slowing from the complex Stirling estimate (`SlowC`) as a
step function with bands of width 1 from 2 to 11 (≥ 0.45 above 11), the sharp pole-free bound on
|r| < 7, and the plain bound beyond. Space wins up to reach 3/8. -/

namespace N.Climb

set_option maxHeartbeats 2000000

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

theorem slowing_step10 (r : ℝ) :
    0.45 - (0.14 * (if |r| < 11 then 1 else 0) + 0.13 * (if |r| < 10 then 1 else 0) + 0.14 * (if |r| < 9 then 1 else 0) + 0.21 * (if |r| < 8 then 1 else 0) + 0.23 * (if |r| < 7 then 1 else 0) + 0.35 * (if |r| < 6 then 1 else 0) + 0.49 * (if |r| < 5 then 1 else 0) + 0.89 * (if |r| < 4 then 1 else 0) + 2.11 * (if |r| < 3 then 1 else 0) + (2 * Real.pi - 4.24) * (if |r| < 2 then 1 else 0)) ≤ EF.gammaBracket r := by
  have gg := gammaBracket_gt r
  have hpi := Real.pi_gt_d2
  rcases lt_or_ge |r| 2 with c0 | d0
  · rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3 by linarith), if_pos (show |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 3 with c1 | d1
  · have h1 := slowC (r := r) 1 (by norm_num) (by linarith) 0
    have h2 : (-4.24 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 / 16 + (1 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1 : ℝ) ^ 2) - 3 / (1 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 4 with c2 | d2
  · have h1 := slowC (r := r) 1.5 (by norm_num) (by linarith) 1
    have h2 : (-2.13 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (1.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1.5 : ℝ) ^ 2) - 3 / (1.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 5 with c3 | d3
  · have h1 := slowC (r := r) 2 (by norm_num) (by linarith) 2
    have h2 : (-1.24 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2 : ℝ) ^ 2) - 3 / (2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 6 with c4 | d4
  · have h1 := slowC (r := r) 2.5 (by norm_num) (by linarith) 3
    have h2 : (-0.75 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (2.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2.5 : ℝ) ^ 2) - 3 / (2.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 7 with c5 | d5
  · have h1 := slowC (r := r) 3 (by norm_num) (by linarith) 3
    have h2 : (-0.4 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (3 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3 : ℝ) ^ 2) - 3 / (3 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 8 with c6 | d6
  · have h1 := slowC (r := r) 3.5 (by norm_num) (by linarith) 4
    have h2 : (-0.17 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (3.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3.5 : ℝ) ^ 2) - 3 / (3.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 9 with c7 | d7
  · have h1 := slowC (r := r) 4 (by norm_num) (by linarith) 4
    have h2 : (0.04 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4 : ℝ) ^ 2) - 3 / (4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 10 with c8 | d8
  · have h1 := slowC (r := r) 4.5 (by norm_num) (by linarith) 4
    have h2 : (0.18 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4.5 : ℝ) ^ 2) - 3 / (4.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 11 with c9 | d9
  · have h1 := slowC (r := r) 5 (by norm_num) (by linarith) 5
    have h2 : (0.31 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5 : ℝ) ^ 2) - 3 / (5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  have h1 := slowC (r := r) 5.5 (by norm_num) (by linarith) 5
  have h2 : (0.45 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5.5 : ℝ) ^ 2) - 3 / (5.5 : ℝ) ^ 2 - 1.15 := by norm_num
  rw [if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
  linarith

/-- **Space alone is positive on pole-free curves of reach 3/8.** -/
theorem space_positive_climb10 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 3 / 8) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have hCS : (∫ u, ‖f u‖) ^ 2 ≤ L * b := sq_integral_norm_le hc hL hfs
  have hcrude : ∀ r, G r ≤ L * b := by
    intro r
    have h1 : ‖paperFT f r‖ ≤ ∫ u, ‖f u‖ := norm_paperFT_real_le f r
    have h0 : 0 ≤ ‖paperFT f r‖ := norm_nonneg _
    have : G r ≤ (∫ u, ‖f u‖) ^ 2 := by simp only [hGdef]; gcongr
    linarith
  set k := (L / 2) ^ 4 * (L * b) with hk
  have hk0 : 0 ≤ k := by positivity
  have Bd : ∀ R : ℝ, 0 ≤ R → R ≤ 7 → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (1225 / 4096 * R ^ 5 / 5 + 525 / 512 * R ^ 3 / 3 + 225 / 256 * R)) :=
    fun R h0 _ => band_sharp hf hL hfs hL4 h0 hG
  have Bout : ∀ R : ℝ, 7 ≤ R → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (R - 7) * (L * b) := by
    intro R hR
    have := int_annulus hG (R0 := 7) (R := R) (M := L * b) (by norm_num) hR (fun r _ => hcrude r)
    have := Bd 7 (by norm_num) le_rfl
    linarith
  have hi : ∀ R : ℝ, Integrable (fun r => (Ioo (-R) R).indicator G r) :=
    fun R => hG.indicator measurableSet_Ioo
  set H : ℝ → ℝ := fun r => 0.14 * (Ioo (-11 : ℝ) 11).indicator G r + 0.13 * (Ioo (-10 : ℝ) 10).indicator G r + 0.14 * (Ioo (-9 : ℝ) 9).indicator G r + 0.21 * (Ioo (-8 : ℝ) 8).indicator G r + 0.23 * (Ioo (-7 : ℝ) 7).indicator G r + 0.35 * (Ioo (-6 : ℝ) 6).indicator G r + 0.49 * (Ioo (-5 : ℝ) 5).indicator G r + 0.89 * (Ioo (-4 : ℝ) 4).indicator G r + 2.11 * (Ioo (-3 : ℝ) 3).indicator G r + (2 * Real.pi - 4.24) * (Ioo (-2 : ℝ) 2).indicator G r with hH
  have hHi : Integrable H := (((((((((((hi 11).const_mul _).add ((hi 10).const_mul _)).add ((hi 9).const_mul _)).add ((hi 8).const_mul _)).add ((hi 7).const_mul _)).add ((hi 6).const_mul _)).add ((hi 5).const_mul _)).add ((hi 4).const_mul _)).add ((hi 3).const_mul _)).add ((hi 2).const_mul _))
  have hmono : ∫ r, (0.45 * G r - H r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub hHi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    have hs := mul_le_mul_of_nonneg_left (slowing_step10 r) hG0
    simp only [hH, ind_eq]
    nlinarith
  have hHint : ∫ r, H r = 0.14 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.13 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.14 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.21 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.23 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.35 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.49 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 0.89 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 2.11 * (∫ r in Ioo (-3 : ℝ) 3, G r) + (2 * Real.pi - 4.24) * (∫ r in Ioo (-2 : ℝ) 2, G r) := by
    simp only [hH]
    repeat rw [integral_add]
    all_goals first
      | simp only [integral_const_mul, integral_indicator measurableSet_Ioo]
      | (apply Integrable.const_mul; exact hi _)
      | (repeat apply Integrable.add) <;> (apply Integrable.const_mul; exact hi _)
  rw [integral_sub (hG.const_mul _) hHi, integral_const_mul, hPl, hHint] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hc2 : 0 ≤ 2 * Real.pi - 4.24 := by linarith
  have b7 := Bd 7 (by norm_num) (by norm_num)
  have b6 := Bd 6 (by norm_num) (by norm_num)
  have b5 := Bd 5 (by norm_num) (by norm_num)
  have b4 := Bd 4 (by norm_num) (by norm_num)
  have b3 := Bd 3 (by norm_num) (by norm_num)
  have b2 := Bd 2 (by norm_num) (by norm_num)
  have b11 := Bout 11 (by norm_num)
  have b10 := Bout 10 (by norm_num)
  have b9 := Bout 9 (by norm_num)
  have b8 := Bout 8 (by norm_num)
  have hsum : 0.14 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.13 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.14 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.21 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.23 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.35 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.49 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 0.89 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 2.11 * (∫ r in Ioo (-3 : ℝ) 3, G r) + (2 * Real.pi - 4.24) * (∫ r in Ioo (-2 : ℝ) 2, G r) ≤ 0.14 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (11 - 7) * (L * b)) + 0.13 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (10 - 7) * (L * b)) + 0.14 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (9 - 7) * (L * b)) + 0.21 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (8 - 7) * (L * b)) + 0.23 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.35 * (k * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.49 * (k * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.89 * (k * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.11 * (k * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 4.24) * (k * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) := by
    have m11 := mul_le_mul_of_nonneg_left b11 (show (0 : ℝ) ≤ 0.14 by norm_num)
    have m10 := mul_le_mul_of_nonneg_left b10 (show (0 : ℝ) ≤ 0.13 by norm_num)
    have m9 := mul_le_mul_of_nonneg_left b9 (show (0 : ℝ) ≤ 0.14 by norm_num)
    have m8 := mul_le_mul_of_nonneg_left b8 (show (0 : ℝ) ≤ 0.21 by norm_num)
    have m7 := mul_le_mul_of_nonneg_left b7 (show (0 : ℝ) ≤ 0.23 by norm_num)
    have m6 := mul_le_mul_of_nonneg_left b6 (show (0 : ℝ) ≤ 0.35 by norm_num)
    have m5 := mul_le_mul_of_nonneg_left b5 (show (0 : ℝ) ≤ 0.49 by norm_num)
    have m4 := mul_le_mul_of_nonneg_left b4 (show (0 : ℝ) ≤ 0.89 by norm_num)
    have m3 := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ 2.11 by norm_num)
    have m2 := mul_le_mul_of_nonneg_left b2 hc2
    linarith
  have hk' : k ≤ (3 / 16) ^ 4 * (3 / 8) * b := by
    simp only [hk]
    have h1 : (L / 2) ^ 4 ≤ (3 / 16) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : L * b ≤ 3 / 8 * b := mul_le_mul_of_nonneg_right hLL hb0
    calc (L / 2) ^ 4 * (L * b) ≤ (3 / 16) ^ 4 * (3 / 8 * b) := by gcongr
      _ = _ := by ring
  have hLb : L * b ≤ 3 / 8 * b := mul_le_mul_of_nonneg_right hLL hb0
  -- the cost, at its largest, against the budget
  have hpos : ∀ x : ℝ, 0 ≤ x → x * k ≤ x * ((3 / 16) ^ 4 * (3 / 8) * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hk' hx
  have hpos2 : ∀ x : ℝ, 0 ≤ x → x * (L * b) ≤ x * (3 / 8 * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hLb hx
  have hcost : 0.14 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (11 - 7) * (L * b)) + 0.13 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (10 - 7) * (L * b)) + 0.14 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (9 - 7) * (L * b)) + 0.21 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (8 - 7) * (L * b)) + 0.23 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.35 * (k * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.49 * (k * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.89 * (k * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.11 * (k * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 4.24) * (k * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) ≤ 0.14 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (11 - 7) * (3 / 8 * b)) + 0.13 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (10 - 7) * (3 / 8 * b)) + 0.14 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (9 - 7) * (3 / 8 * b)) + 0.21 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (8 - 7) * (3 / 8 * b)) + 0.23 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.35 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.49 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.89 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.11 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 4.24) * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) := by
    gcongr
  have hfin : 0.14 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (11 - 7) * (3 / 8 * b)) + 0.13 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (10 - 7) * (3 / 8 * b)) + 0.14 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (9 - 7) * (3 / 8 * b)) + 0.21 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (8 - 7) * (3 / 8 * b)) + 0.23 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.35 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.49 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.89 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.11 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 4.24) * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) ≤ 0.45 * (2 * Real.pi * b) := by
    have e : 0.14 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (11 - 7) * (3 / 8 * b)) + 0.13 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (10 - 7) * (3 / 8 * b)) + 0.14 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (9 - 7) * (3 / 8 * b)) + 0.21 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (8 - 7) * (3 / 8 * b)) + 0.23 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.35 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.49 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.89 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.11 * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 4.24) * (((3 / 16) ^ 4 * (3 / 8) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) = (0.14 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (11 - 7) * (3 / 8)) + 0.13 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (10 - 7) * (3 / 8)) + 0.14 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (9 - 7) * (3 / 8)) + 0.21 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7)) + 2 * (8 - 7) * (3 / 8)) + 0.23 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.35 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.49 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.89 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.11 * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 4.24) * (((3 / 16) ^ 4 * (3 / 8)) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2)))) * b := by ring
    rw [e, show 0.45 * (2 * Real.pi * b) = (0.45 * (2 * Real.pi)) * b by ring]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    norm_num
    nlinarith
  linarith

/-- **Positivity at reach 3/8.** -/
theorem posAt_climb10 : PosAt (3 / 8) := by
  intro f hf hfs
  have hlog : (3 / 8 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb10 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb10

end
end N.Climb
