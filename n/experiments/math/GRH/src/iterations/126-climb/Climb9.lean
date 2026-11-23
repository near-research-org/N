import Sharp

/-! **126, ninth climb: to reach 1/3.** The sharp pole-free bound (`Sharp.lean`, no frequency
restriction, constant (35/64 r² + 15/16)) on |r| < 8, the plain bound |F|² ≤ L ∫|f|² beyond, and the
slowing as a step function with bands of width 1 from 2 to 12 (≥ 0.52 above 12). Space wins up to
reach 1/3. -/

namespace N.Climb

set_option maxHeartbeats 2000000

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

/-- The sharp pole-free band bound, integrated (any band, no frequency restriction). -/
lemma band_sharp {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ} (hL : 0 < L)
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) (hL4 : L / 2 ≤ 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hG : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2)) :
    ∫ r in Ioo (-R) R, ‖paperFT f r‖ ^ 2 ≤
      (L / 2) ^ 4 * (L * ∫ u, ‖f u‖ ^ 2) * (2 * (1225 / 4096 * R ^ 5 / 5 + 525 / 512 * R ^ 3 / 3 + 225 / 256 * R)) := by
  set b := ∫ u, ‖f u‖ ^ 2
  have ha0 : 0 ≤ ∫ u, ‖f u‖ := integral_nonneg fun u => norm_nonneg _
  have hCS := sq_integral_norm_le hf.1.continuous hL hfs
  have hpt : ∀ r ∈ Ioo (-R) R, ‖paperFT f r‖ ^ 2 ≤ (L / 2) ^ 4 * (L * b) * (35 / 64 * r ^ 2 + 15 / 16) ^ 2 := by
    intro r _
    have hbd := norm_paperFT_sharp hf hfs hL4 r
    have hK : r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|) ≤ 35 / 64 * r ^ 2 + 15 / 16 := by
      nlinarith [sq_nonneg (|r| - 4), sq_abs r]
    have hbd' : ‖paperFT f r‖ ≤ (L / 2) ^ 2 * (35 / 64 * r ^ 2 + 15 / 16) * ∫ u, ‖f u‖ := by
      refine hbd.trans ?_
      have : 0 ≤ r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|) := by positivity
      gcongr
    calc ‖paperFT f r‖ ^ 2 ≤ ((L / 2) ^ 2 * (35 / 64 * r ^ 2 + 15 / 16) * ∫ u, ‖f u‖) ^ 2 := by gcongr
      _ = (L / 2) ^ 4 * (∫ u, ‖f u‖) ^ 2 * (35 / 64 * r ^ 2 + 15 / 16) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hpoly : IntegrableOn (fun r : ℝ => (L / 2) ^ 4 * (L * b) * (35 / 64 * r ^ 2 + 15 / 16) ^ 2) (Ioo (-R) R) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hint := setIntegral_mono_on hG.integrableOn hpoly measurableSet_Ioo hpt
  have hval : ∫ r in Ioo (-R) R, (35 / 64 * r ^ 2 + 15 / 16 : ℝ) ^ 2 =
      2 * (1225 / 4096 * R ^ 5 / 5 + 525 / 512 * R ^ 3 / 3 + 225 / 256 * R) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun x : ℝ => 1225 / 4096 * x ^ 5 / 5 + 525 / 512 * x ^ 3 / 3 + 225 / 256 * x)
        ((35 / 64 * x ^ 2 + 15 / 16) ^ 2) x := by
      intro x _
      have h := ((((hasDerivAt_pow 5 x).const_mul (1225 / 4096)).div_const 5).add
        (((hasDerivAt_pow 3 x).const_mul (525 / 512)).div_const 3)).add ((hasDerivAt_id x).const_mul (225 / 256))
      convert h using 1
      · funext y; simp
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [integral_const_mul, hval] at hint
  exact hint

theorem slowing_step9 (r : ℝ) :
    0.52 - (0.10 * (if |r| < 12 then 1 else 0) + 0.14 * (if |r| < 11 then 1 else 0) + 0.14 * (if |r| < 10 then 1 else 0) + 0.16 * (if |r| < 9 then 1 else 0) + 0.23 * (if |r| < 8 then 1 else 0) + 0.25 * (if |r| < 7 then 1 else 0) + 0.4 * (if |r| < 6 then 1 else 0) + 0.56 * (if |r| < 5 then 1 else 0) + 1.07 * (if |r| < 4 then 1 else 0) + 2.62 * (if |r| < 3 then 1 else 0) + (2 * Real.pi - 5.15) * (if |r| < 2 then 1 else 0)) ≤ EF.gammaBracket r := by
  have gg := gammaBracket_gt r
  have hpi := Real.pi_gt_d2
  rcases lt_or_ge |r| 2 with c0 | d0
  · rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3 by linarith), if_pos (show |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 3 with c1 | d1
  · have h1 := slow_t0 (r := r) 1 (by norm_num) (by linarith) 0
    have h2 : (-5.15 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 : ℝ) ^ 2)) - 4 / (1 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 4 with c2 | d2
  · have h1 := slow_t0 (r := r) 1.5 (by norm_num) (by linarith) 1
    have h2 : (-2.53 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1.5 : ℝ) ^ 2)) - 4 / (1.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 5 with c3 | d3
  · have h1 := slow_t0 (r := r) 2 (by norm_num) (by linarith) 2
    have h2 : (-1.46 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (2 : ℝ) ^ 2)) - 4 / (2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 6 with c4 | d4
  · have h1 := slow_t0 (r := r) 2.5 (by norm_num) (by linarith) 3
    have h2 : (-0.9 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (2.5 : ℝ) ^ 2)) - 4 / (2.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 7 with c5 | d5
  · have h1 := slow_t0 (r := r) 3 (by norm_num) (by linarith) 3
    have h2 : (-0.5 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (3 : ℝ) ^ 2)) - 4 / (3 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 8 with c6 | d6
  · have h1 := slow_t0 (r := r) 3.5 (by norm_num) (by linarith) 4
    have h2 : (-0.25 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (3.5 : ℝ) ^ 2)) - 4 / (3.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 9 with c7 | d7
  · have h1 := slow_t0 (r := r) 4 (by norm_num) (by linarith) 4
    have h2 : (-0.02 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (4 : ℝ) ^ 2)) - 4 / (4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 10 with c8 | d8
  · have h1 := slow_t0 (r := r) 4.5 (by norm_num) (by linarith) 4
    have h2 : (0.14 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (4.5 : ℝ) ^ 2)) - 4 / (4.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 11 with c9 | d9
  · have h1 := slow_t0 (r := r) 5 (by norm_num) (by linarith) 5
    have h2 : (0.28 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (5 : ℝ) ^ 2)) - 4 / (5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 12 with c10 | d10
  · have h1 := slow_t0 (r := r) 5.5 (by norm_num) (by linarith) 5
    have h2 : (0.42 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (5.5 : ℝ) ^ 2)) - 4 / (5.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  have h1 := slow_t0 (r := r) 6 (by norm_num) (by linarith) 5
  have h2 : (0.52 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (6 : ℝ) ^ 2)) - 4 / (6 : ℝ) ^ 2 - 1.15 := by norm_num
  rw [if_neg (show ¬ |r| < 12 by linarith), if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
  linarith

/-- **Space alone is positive on pole-free curves of reach 1/3.** -/
theorem space_positive_climb9 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 1 / 3) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
      k * (2 * (1225 / 4096 * R ^ 5 / 5 + 525 / 512 * R ^ 3 / 3 + 225 / 256 * R)) :=
    fun R h0 _ => band_sharp hf hL hfs hL4 h0 hG
  have Bout : ∀ R : ℝ, 8 ≤ R → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (R - 8) * (L * b) := by
    intro R hR
    have := int_annulus hG (R0 := 8) (R := R) (M := L * b) (by norm_num) hR (fun r _ => hcrude r)
    have := Bd 8 (by norm_num) le_rfl
    linarith
  have hi : ∀ R : ℝ, Integrable (fun r => (Ioo (-R) R).indicator G r) :=
    fun R => hG.indicator measurableSet_Ioo
  set H : ℝ → ℝ := fun r => 0.10 * (Ioo (-12 : ℝ) 12).indicator G r + 0.14 * (Ioo (-11 : ℝ) 11).indicator G r + 0.14 * (Ioo (-10 : ℝ) 10).indicator G r + 0.16 * (Ioo (-9 : ℝ) 9).indicator G r + 0.23 * (Ioo (-8 : ℝ) 8).indicator G r + 0.25 * (Ioo (-7 : ℝ) 7).indicator G r + 0.4 * (Ioo (-6 : ℝ) 6).indicator G r + 0.56 * (Ioo (-5 : ℝ) 5).indicator G r + 1.07 * (Ioo (-4 : ℝ) 4).indicator G r + 2.62 * (Ioo (-3 : ℝ) 3).indicator G r + (2 * Real.pi - 5.15) * (Ioo (-2 : ℝ) 2).indicator G r with hH
  have hHi : Integrable H := ((((((((((((hi 12).const_mul _).add ((hi 11).const_mul _)).add ((hi 10).const_mul _)).add ((hi 9).const_mul _)).add ((hi 8).const_mul _)).add ((hi 7).const_mul _)).add ((hi 6).const_mul _)).add ((hi 5).const_mul _)).add ((hi 4).const_mul _)).add ((hi 3).const_mul _)).add ((hi 2).const_mul _))
  have hmono : ∫ r, (0.52 * G r - H r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub hHi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    have hs := mul_le_mul_of_nonneg_left (slowing_step9 r) hG0
    simp only [hH, ind_eq]
    nlinarith
  have hHint : ∫ r, H r = 0.10 * (∫ r in Ioo (-12 : ℝ) 12, G r) + 0.14 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.14 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.16 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.23 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.25 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.4 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.56 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 1.07 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 2.62 * (∫ r in Ioo (-3 : ℝ) 3, G r) + (2 * Real.pi - 5.15) * (∫ r in Ioo (-2 : ℝ) 2, G r) := by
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
  have b12 := Bout 12 (by norm_num)
  have b11 := Bout 11 (by norm_num)
  have b10 := Bout 10 (by norm_num)
  have b9 := Bout 9 (by norm_num)
  have hsum : 0.10 * (∫ r in Ioo (-12 : ℝ) 12, G r) + 0.14 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.14 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.16 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.23 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.25 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.4 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.56 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 1.07 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 2.62 * (∫ r in Ioo (-3 : ℝ) 3, G r) + (2 * Real.pi - 5.15) * (∫ r in Ioo (-2 : ℝ) 2, G r) ≤ 0.10 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (12 - 8) * (L * b)) + 0.14 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (11 - 8) * (L * b)) + 0.14 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (10 - 8) * (L * b)) + 0.16 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (9 - 8) * (L * b)) + 0.23 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8))) + 0.25 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.4 * (k * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.56 * (k * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 1.07 * (k * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.62 * (k * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 5.15) * (k * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) := by
    have m12 := mul_le_mul_of_nonneg_left b12 (show (0 : ℝ) ≤ 0.10 by norm_num)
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
  have hk' : k ≤ (1 / 6) ^ 4 * (1 / 3) * b := by
    simp only [hk]
    have h1 : (L / 2) ^ 4 ≤ (1 / 6) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : L * b ≤ 1 / 3 * b := mul_le_mul_of_nonneg_right hLL hb0
    calc (L / 2) ^ 4 * (L * b) ≤ (1 / 6) ^ 4 * (1 / 3 * b) := by gcongr
      _ = _ := by ring
  have hLb : L * b ≤ 1 / 3 * b := mul_le_mul_of_nonneg_right hLL hb0
  -- the cost, at its largest, against the budget
  have hpos : ∀ x : ℝ, 0 ≤ x → x * k ≤ x * ((1 / 6) ^ 4 * (1 / 3) * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hk' hx
  have hpos2 : ∀ x : ℝ, 0 ≤ x → x * (L * b) ≤ x * (1 / 3 * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hLb hx
  have hcost : 0.10 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (12 - 8) * (L * b)) + 0.14 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (11 - 8) * (L * b)) + 0.14 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (10 - 8) * (L * b)) + 0.16 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (9 - 8) * (L * b)) + 0.23 * (k * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8))) + 0.25 * (k * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.4 * (k * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.56 * (k * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 1.07 * (k * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.62 * (k * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 5.15) * (k * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) ≤ 0.10 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (12 - 8) * (1 / 3 * b)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (11 - 8) * (1 / 3 * b)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (10 - 8) * (1 / 3 * b)) + 0.16 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (9 - 8) * (1 / 3 * b)) + 0.23 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8))) + 0.25 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.4 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.56 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 1.07 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.62 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 5.15) * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) := by
    gcongr
  have hfin : 0.10 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (12 - 8) * (1 / 3 * b)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (11 - 8) * (1 / 3 * b)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (10 - 8) * (1 / 3 * b)) + 0.16 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (9 - 8) * (1 / 3 * b)) + 0.23 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8))) + 0.25 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.4 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.56 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 1.07 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.62 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 5.15) * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) ≤ 0.52 * (2 * Real.pi * b) := by
    have e : 0.10 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (12 - 8) * (1 / 3 * b)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (11 - 8) * (1 / 3 * b)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (10 - 8) * (1 / 3 * b)) + 0.16 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (9 - 8) * (1 / 3 * b)) + 0.23 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8))) + 0.25 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.4 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.56 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 1.07 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.62 * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 5.15) * (((1 / 6) ^ 4 * (1 / 3) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) = (0.10 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (12 - 8) * (1 / 3)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (11 - 8) * (1 / 3)) + 0.14 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (10 - 8) * (1 / 3)) + 0.16 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8)) + 2 * (9 - 8) * (1 / 3)) + 0.23 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 8 ^ 5 / 5 + 525 / 512 * 8 ^ 3 / 3 + 225 / 256 * 8))) + 0.25 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 7 ^ 5 / 5 + 525 / 512 * 7 ^ 3 / 3 + 225 / 256 * 7))) + 0.4 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.56 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 1.07 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 2.62 * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + (2 * Real.pi - 5.15) * (((1 / 6) ^ 4 * (1 / 3)) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2)))) * b := by ring
    rw [e, show 0.52 * (2 * Real.pi * b) = (0.52 * (2 * Real.pi)) * b by ring]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    norm_num
    nlinarith
  linarith

/-- **Positivity at reach 1/3.** -/
theorem posAt_climb9 : PosAt (1 / 3) := by
  intro f hf hfs
  have hlog : (1 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb9 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb9

end
end N.Climb
