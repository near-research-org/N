import Climb7

/-! **126, eighth climb: to reach 1/4.** The slowing as a finer step function of |r| (bands of
width 1 from 2 to 11, each bounded below by Stirling), the pole-free band bound up to frequency
2/L = 8, and beyond 8 the plain bound |F|² ≤ L ∫|f|² on each annulus. Space wins up to reach 1/4. -/

namespace N.Climb

set_option maxHeartbeats 2000000

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

/-- Energy in a wider band: the inner band plus the annulus, bounded pointwise. -/
lemma int_annulus {G : ℝ → ℝ} (hG : Integrable G) {R0 R M : ℝ} (h0 : 0 ≤ R0) (h : R0 ≤ R)
    (hM : ∀ r, R0 ≤ |r| → G r ≤ M) :
    ∫ r in Ioo (-R) R, G r ≤ (∫ r in Ioo (-R0) R0, G r) + 2 * (R - R0) * M := by
  have hsub : Ioo (-R0) R0 ⊆ Ioo (-R) R := Ioo_subset_Ioo (by linarith) h
  have hd := setIntegral_sdiff (μ := volume) measurableSet_Ioo hG.integrableOn hsub
  have hD : ∫ r in Ioo (-R) R \ Ioo (-R0) R0, G r ≤ 2 * (R - R0) * M := by
    have hfin : volume (Ioo (-R) R \ Ioo (-R0) R0) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt measure_Ioo_lt_top).ne
    have hIo : IntegrableOn G (Ioo (-R) R \ Ioo (-R0) R0) := hG.integrableOn
    have hcI : IntegrableOn (fun _ : ℝ => M) (Ioo (-R) R \ Ioo (-R0) R0) := integrableOn_const hfin
    have hm := setIntegral_mono_on hIo hcI (measurableSet_Ioo.diff measurableSet_Ioo)
      (fun r hr => hM r (by
        by_contra hlt
        exact hr.2 (abs_lt.mp (not_le.mp hlt))))
    rw [setIntegral_const, measureReal_diff hsub measurableSet_Ioo measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo, Real.volume_real_Ioo, max_eq_left (by linarith),
      max_eq_left (by linarith), smul_eq_mul] at hm
    linarith
  linarith

theorem slowing_step8 (r : ℝ) :
    0.42 - (0.14 * (if |r| < 11 then 1 else 0) + 0.14 * (if |r| < 10 then 1 else 0) + 0.16 * (if |r| < 9 then 1 else 0) + 0.23 * (if |r| < 8 then 1 else 0) + 0.25 * (if |r| < 7 then 1 else 0) + 0.4 * (if |r| < 6 then 1 else 0) + 0.56 * (if |r| < 5 then 1 else 0) + 1.07 * (if |r| < 4 then 1 else 0) + 2.62 * (if |r| < 3 then 1 else 0) + (2 * Real.pi - 5.15) * (if |r| < 2 then 1 else 0)) ≤ EF.gammaBracket r := by
  have gg := gammaBracket_gt r
  have hpi := Real.pi_gt_d2
  rcases lt_or_ge |r| 2 with c0 | d0
  · rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3 by linarith), if_pos (show |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 3 with c1 | d1
  · have h1 := slow_t0 (r := r) 1 (by norm_num) (by linarith) 0
    have h2 : (-5.15 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 : ℝ) ^ 2)) - 4 / (1 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 4 with c2 | d2
  · have h1 := slow_t0 (r := r) 1.5 (by norm_num) (by linarith) 1
    have h2 : (-2.53 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1.5 : ℝ) ^ 2)) - 4 / (1.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 5 with c3 | d3
  · have h1 := slow_t0 (r := r) 2 (by norm_num) (by linarith) 2
    have h2 : (-1.46 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (2 : ℝ) ^ 2)) - 4 / (2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 6 with c4 | d4
  · have h1 := slow_t0 (r := r) 2.5 (by norm_num) (by linarith) 3
    have h2 : (-0.9 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (2.5 : ℝ) ^ 2)) - 4 / (2.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 7 with c5 | d5
  · have h1 := slow_t0 (r := r) 3 (by norm_num) (by linarith) 3
    have h2 : (-0.5 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (3 : ℝ) ^ 2)) - 4 / (3 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 8 with c6 | d6
  · have h1 := slow_t0 (r := r) 3.5 (by norm_num) (by linarith) 4
    have h2 : (-0.25 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (3.5 : ℝ) ^ 2)) - 4 / (3.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 9 with c7 | d7
  · have h1 := slow_t0 (r := r) 4 (by norm_num) (by linarith) 4
    have h2 : (-0.02 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (4 : ℝ) ^ 2)) - 4 / (4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 10 with c8 | d8
  · have h1 := slow_t0 (r := r) 4.5 (by norm_num) (by linarith) 4
    have h2 : (0.14 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (4.5 : ℝ) ^ 2)) - 4 / (4.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 11 with c9 | d9
  · have h1 := slow_t0 (r := r) 5 (by norm_num) (by linarith) 5
    have h2 : (0.28 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (5 : ℝ) ^ 2)) - 4 / (5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  have h1 := slow_t0 (r := r) 5.5 (by norm_num) (by linarith) 5
  have h2 : (0.42 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (5.5 : ℝ) ^ 2)) - 4 / (5.5 : ℝ) ^ 2 - 1.15 := by norm_num
  rw [if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
  linarith

/-- **Space alone is positive on pole-free curves of reach 1/4.** -/
theorem space_positive_climb8 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 4) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have Bd : ∀ R : ℝ, 0 ≤ R → R ≤ 8 → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (0.3125 * R ^ 5 + 1.25 / 3 * R ^ 3 + R / 4)) :=
    fun R h0 h8 => band_int' hf hL hfs h0 (by nlinarith) hL4 hG
  have Bout : ∀ R : ℝ, 8 ≤ R → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (R - 8) * (L * b) := by
    intro R hR
    have := int_annulus hG (R0 := 8) (R := R) (M := L * b) (by norm_num) hR (fun r _ => hcrude r)
    have := Bd 8 (by norm_num) le_rfl
    linarith
  have hi : ∀ R : ℝ, Integrable (fun r => (Ioo (-R) R).indicator G r) :=
    fun R => hG.indicator measurableSet_Ioo
  set H : ℝ → ℝ := fun r => 0.14 * (Ioo (-11 : ℝ) 11).indicator G r + 0.14 * (Ioo (-10 : ℝ) 10).indicator G r + 0.16 * (Ioo (-9 : ℝ) 9).indicator G r + 0.23 * (Ioo (-8 : ℝ) 8).indicator G r + 0.25 * (Ioo (-7 : ℝ) 7).indicator G r + 0.4 * (Ioo (-6 : ℝ) 6).indicator G r + 0.56 * (Ioo (-5 : ℝ) 5).indicator G r + 1.07 * (Ioo (-4 : ℝ) 4).indicator G r + 2.62 * (Ioo (-3 : ℝ) 3).indicator G r + (2 * Real.pi - 5.15) * (Ioo (-2 : ℝ) 2).indicator G r with hH
  have hHi : Integrable H := (((((((((((hi 11).const_mul _).add ((hi 10).const_mul _)).add ((hi 9).const_mul _)).add ((hi 8).const_mul _)).add ((hi 7).const_mul _)).add ((hi 6).const_mul _)).add ((hi 5).const_mul _)).add ((hi 4).const_mul _)).add ((hi 3).const_mul _)).add ((hi 2).const_mul _))
  have hmono : ∫ r, (0.42 * G r - H r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub hHi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    have hs := mul_le_mul_of_nonneg_left (slowing_step8 r) hG0
    simp only [hH, ind_eq]
    nlinarith
  have hHint : ∫ r, H r = 0.14 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.14 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.16 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.23 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.25 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.4 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.56 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 1.07 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 2.62 * (∫ r in Ioo (-3 : ℝ) 3, G r) + (2 * Real.pi - 5.15) * (∫ r in Ioo (-2 : ℝ) 2, G r) := by
    simp only [hH]
    repeat rw [integral_add]
    all_goals first
      | simp only [integral_const_mul, integral_indicator measurableSet_Ioo]
      | (apply Integrable.const_mul; exact hi _)
      | (repeat apply Integrable.add) <;> (apply Integrable.const_mul; exact hi _)
  rw [integral_sub (hG.const_mul _) hHi, integral_const_mul, hPl, hHint] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hc2 : 0 ≤ 2 * Real.pi - 5.15 := by linarith
  have b8 := Bd 8 (by norm_num) (by norm_num)
  have b7 := Bd 7 (by norm_num) (by norm_num)
  have b6 := Bd 6 (by norm_num) (by norm_num)
  have b5 := Bd 5 (by norm_num) (by norm_num)
  have b4 := Bd 4 (by norm_num) (by norm_num)
  have b3 := Bd 3 (by norm_num) (by norm_num)
  have b2 := Bd 2 (by norm_num) (by norm_num)
  have b11 := Bout 11 (by norm_num)
  have b10 := Bout 10 (by norm_num)
  have b9 := Bout 9 (by norm_num)
  have hsum : 0.14 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.14 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.16 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.23 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.25 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.4 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.56 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 1.07 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 2.62 * (∫ r in Ioo (-3 : ℝ) 3, G r) + (2 * Real.pi - 5.15) * (∫ r in Ioo (-2 : ℝ) 2, G r) ≤ 0.14 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (11 - 8) * (L * b)) + 0.14 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (10 - 8) * (L * b)) + 0.16 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (9 - 8) * (L * b)) + 0.23 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4))) + 0.25 * (k * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4))) + 0.4 * (k * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4))) + 0.56 * (k * (2 * (0.3125 * 5 ^ 5 + 1.25 / 3 * 5 ^ 3 + 5 / 4))) + 1.07 * (k * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4))) + 2.62 * (k * (2 * (0.3125 * 3 ^ 5 + 1.25 / 3 * 3 ^ 3 + 3 / 4))) + (2 * Real.pi - 5.15) * (k * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) := by
    have m11 := mul_le_mul_of_nonneg_left b11 (show (0 : ℝ) ≤ 0.14 by norm_num)
    have m10 := mul_le_mul_of_nonneg_left b10 (show (0 : ℝ) ≤ 0.14 by norm_num)
    have m9 := mul_le_mul_of_nonneg_left b9 (show (0 : ℝ) ≤ 0.16 by norm_num)
    have m8 := mul_le_mul_of_nonneg_left b8 (show (0 : ℝ) ≤ 0.23 by norm_num)
    have m7 := mul_le_mul_of_nonneg_left b7 (show (0 : ℝ) ≤ 0.25 by norm_num)
    have m6 := mul_le_mul_of_nonneg_left b6 (show (0 : ℝ) ≤ 0.4 by norm_num)
    have m5 := mul_le_mul_of_nonneg_left b5 (show (0 : ℝ) ≤ 0.56 by norm_num)
    have m4 := mul_le_mul_of_nonneg_left b4 (show (0 : ℝ) ≤ 1.07 by norm_num)
    have m3 := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ 2.62 by norm_num)
    have m2 := mul_le_mul_of_nonneg_left b2 hc2
    linarith
  have hk' : k ≤ (1 / 8) ^ 4 * (1 / 4) * b := by
    simp only [hk]
    have h1 : (L / 2) ^ 4 ≤ (1 / 8) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : L * b ≤ 1 / 4 * b := mul_le_mul_of_nonneg_right hLL hb0
    calc (L / 2) ^ 4 * (L * b) ≤ (1 / 8) ^ 4 * (1 / 4 * b) := by gcongr
      _ = _ := by ring
  have hLb : L * b ≤ 1 / 4 * b := mul_le_mul_of_nonneg_right hLL hb0
  -- the cost, at its largest, against the budget
  have hpos : ∀ x : ℝ, 0 ≤ x → x * k ≤ x * ((1 / 8) ^ 4 * (1 / 4) * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hk' hx
  have hpos2 : ∀ x : ℝ, 0 ≤ x → x * (L * b) ≤ x * (1 / 4 * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hLb hx
  have hcost : 0.14 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (11 - 8) * (L * b)) + 0.14 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (10 - 8) * (L * b)) + 0.16 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (9 - 8) * (L * b)) + 0.23 * (k * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4))) + 0.25 * (k * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4))) + 0.4 * (k * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4))) + 0.56 * (k * (2 * (0.3125 * 5 ^ 5 + 1.25 / 3 * 5 ^ 3 + 5 / 4))) + 1.07 * (k * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4))) + 2.62 * (k * (2 * (0.3125 * 3 ^ 5 + 1.25 / 3 * 3 ^ 3 + 3 / 4))) + (2 * Real.pi - 5.15) * (k * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) ≤ 0.14 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (11 - 8) * (1 / 4 * b)) + 0.14 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (10 - 8) * (1 / 4 * b)) + 0.16 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (9 - 8) * (1 / 4 * b)) + 0.23 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4))) + 0.25 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4))) + 0.4 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4))) + 0.56 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 5 ^ 5 + 1.25 / 3 * 5 ^ 3 + 5 / 4))) + 1.07 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4))) + 2.62 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 3 ^ 5 + 1.25 / 3 * 3 ^ 3 + 3 / 4))) + (2 * Real.pi - 5.15) * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) := by
    gcongr
  have hfin : 0.14 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (11 - 8) * (1 / 4 * b)) + 0.14 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (10 - 8) * (1 / 4 * b)) + 0.16 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (9 - 8) * (1 / 4 * b)) + 0.23 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4))) + 0.25 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4))) + 0.4 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4))) + 0.56 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 5 ^ 5 + 1.25 / 3 * 5 ^ 3 + 5 / 4))) + 1.07 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4))) + 2.62 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 3 ^ 5 + 1.25 / 3 * 3 ^ 3 + 3 / 4))) + (2 * Real.pi - 5.15) * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) ≤ 0.42 * (2 * Real.pi * b) := by
    have e : 0.14 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (11 - 8) * (1 / 4 * b)) + 0.14 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (10 - 8) * (1 / 4 * b)) + 0.16 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (9 - 8) * (1 / 4 * b)) + 0.23 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4))) + 0.25 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4))) + 0.4 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4))) + 0.56 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 5 ^ 5 + 1.25 / 3 * 5 ^ 3 + 5 / 4))) + 1.07 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4))) + 2.62 * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 3 ^ 5 + 1.25 / 3 * 3 ^ 3 + 3 / 4))) + (2 * Real.pi - 5.15) * (((1 / 8) ^ 4 * (1 / 4) * b) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4))) = (0.14 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (11 - 8) * (1 / 4)) + 0.14 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (10 - 8) * (1 / 4)) + 0.16 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4)) + 2 * (9 - 8) * (1 / 4)) + 0.23 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 8 ^ 5 + 1.25 / 3 * 8 ^ 3 + 8 / 4))) + 0.25 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 7 ^ 5 + 1.25 / 3 * 7 ^ 3 + 7 / 4))) + 0.4 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 6 ^ 5 + 1.25 / 3 * 6 ^ 3 + 6 / 4))) + 0.56 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 5 ^ 5 + 1.25 / 3 * 5 ^ 3 + 5 / 4))) + 1.07 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 4 ^ 5 + 1.25 / 3 * 4 ^ 3 + 4 / 4))) + 2.62 * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 3 ^ 5 + 1.25 / 3 * 3 ^ 3 + 3 / 4))) + (2 * Real.pi - 5.15) * (((1 / 8) ^ 4 * (1 / 4)) * (2 * (0.3125 * 2 ^ 5 + 1.25 / 3 * 2 ^ 3 + 2 / 4)))) * b := by ring
    rw [e, show 0.42 * (2 * Real.pi * b) = (0.42 * (2 * Real.pi)) * b by ring]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    norm_num
    nlinarith
  linarith

/-- **Positivity at reach 1/4.** -/
theorem posAt_climb8 : PosAt (1 / 4) := by
  intro f hf hfs
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb8 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb8

end
end N.Climb
