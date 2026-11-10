import Climb10

/-! **126, eleventh climb: to reach 2/5.** The complex-Stirling slowing as a step function with
bands of width 1/2 from 2 to 12 (≥ 0.55 above 12), the sharp pole-free bound on |r| < 6.5, the plain
bound beyond. Space wins up to reach 2/5. -/

namespace N.Climb

set_option maxHeartbeats 2000000

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

theorem slowing_step11 (r : ℝ) :
    0.55 - (0.05 * (if |r| < 12 then 1 else 0) + 0.05 * (if |r| < 11.5 then 1 else 0) + 0.06 * (if |r| < 11 then 1 else 0) + 0.08 * (if |r| < 10.5 then 1 else 0) + 0.07 * (if |r| < 10 then 1 else 0) + 0.06 * (if |r| < 9.5 then 1 else 0) + 0.06 * (if |r| < 9 then 1 else 0) + 0.08 * (if |r| < 8.5 then 1 else 0) + 0.1 * (if |r| < 8 then 1 else 0) + 0.11 * (if |r| < 7.5 then 1 else 0) + 0.12 * (if |r| < 7 then 1 else 0) + 0.11 * (if |r| < 6.5 then 1 else 0) + 0.15 * (if |r| < 6 then 1 else 0) + 0.2 * (if |r| < 5.5 then 1 else 0) + 0.22 * (if |r| < 5 then 1 else 0) + 0.26 * (if |r| < 4.5 then 1 else 0) + 0.39 * (if |r| < 4 then 1 else 0) + 0.51 * (if |r| < 3.5 then 1 else 0) + 0.79 * (if |r| < 3 then 1 else 0) + 1.32 * (if |r| < 2.5 then 1 else 0) + (2 * Real.pi - 4.24) * (if |r| < 2 then 1 else 0)) ≤ EF.gammaBracket r := by
  have gg := gammaBracket_gt r
  have hpi := Real.pi_gt_d2
  rcases lt_or_ge |r| 2 with c0 | d0
  · rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4.5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3.5 by linarith), if_pos (show |r| < 3 by linarith), if_pos (show |r| < 2.5 by linarith), if_pos (show |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 2.5 with c1 | d1
  · have h1 := slowC (r := r) 1 (by norm_num) (by linarith) 0
    have h2 : (-4.24 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 / 16 + (1 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1 : ℝ) ^ 2) - 3 / (1 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4.5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3.5 by linarith), if_pos (show |r| < 3 by linarith), if_pos (show |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 3 with c2 | d2
  · have h1 := slowC (r := r) 1.25 (by norm_num) (by linarith) 1
    have h2 : (-2.92 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (1.25 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1.25 : ℝ) ^ 2) - 3 / (1.25 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4.5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3.5 by linarith), if_pos (show |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 3.5 with c3 | d3
  · have h1 := slowC (r := r) 1.5 (by norm_num) (by linarith) 1
    have h2 : (-2.13 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (1.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1.5 : ℝ) ^ 2) - 3 / (1.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4.5 by linarith), if_pos (show |r| < 4 by linarith), if_pos (show |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 4 with c4 | d4
  · have h1 := slowC (r := r) 1.75 (by norm_num) (by linarith) 2
    have h2 : (-1.62 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (1.75 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1.75 : ℝ) ^ 2) - 3 / (1.75 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4.5 by linarith), if_pos (show |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 4.5 with c5 | d5
  · have h1 := slowC (r := r) 2 (by norm_num) (by linarith) 2
    have h2 : (-1.23 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2 : ℝ) ^ 2) - 3 / (2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_pos (show |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 5 with c6 | d6
  · have h1 := slowC (r := r) 2.25 (by norm_num) (by linarith) 2
    have h2 : (-0.97 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (2.25 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2.25 : ℝ) ^ 2) - 3 / (2.25 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_pos (show |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 5.5 with c7 | d7
  · have h1 := slowC (r := r) 2.5 (by norm_num) (by linarith) 3
    have h2 : (-0.75 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (2.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2.5 : ℝ) ^ 2) - 3 / (2.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_pos (show |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 6 with c8 | d8
  · have h1 := slowC (r := r) 2.75 (by norm_num) (by linarith) 3
    have h2 : (-0.55 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (2.75 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2.75 : ℝ) ^ 2) - 3 / (2.75 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_pos (show |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 6.5 with c9 | d9
  · have h1 := slowC (r := r) 3 (by norm_num) (by linarith) 3
    have h2 : (-0.4 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (3 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3 : ℝ) ^ 2) - 3 / (3 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_pos (show |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 7 with c10 | d10
  · have h1 := slowC (r := r) 3.25 (by norm_num) (by linarith) 3
    have h2 : (-0.29 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (3.25 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3.25 : ℝ) ^ 2) - 3 / (3.25 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_pos (show |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 7.5 with c11 | d11
  · have h1 := slowC (r := r) 3.5 (by norm_num) (by linarith) 4
    have h2 : (-0.17 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (3.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3.5 : ℝ) ^ 2) - 3 / (3.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_pos (show |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 8 with c12 | d12
  · have h1 := slowC (r := r) 3.75 (by norm_num) (by linarith) 4
    have h2 : (-0.06 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (3.75 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3.75 : ℝ) ^ 2) - 3 / (3.75 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_pos (show |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 8.5 with c13 | d13
  · have h1 := slowC (r := r) 4 (by norm_num) (by linarith) 4
    have h2 : (0.04 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4 : ℝ) ^ 2) - 3 / (4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_pos (show |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 9 with c14 | d14
  · have h1 := slowC (r := r) 4.25 (by norm_num) (by linarith) 4
    have h2 : (0.12 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4.25 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4.25 : ℝ) ^ 2) - 3 / (4.25 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_pos (show |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 9.5 with c15 | d15
  · have h1 := slowC (r := r) 4.5 (by norm_num) (by linarith) 4
    have h2 : (0.18 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4.5 : ℝ) ^ 2) - 3 / (4.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_pos (show |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 10 with c16 | d16
  · have h1 := slowC (r := r) 4.75 (by norm_num) (by linarith) 4
    have h2 : (0.24 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4.75 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4.75 : ℝ) ^ 2) - 3 / (4.75 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_pos (show |r| < 10 by linarith), if_neg (show ¬ |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 10.5 with c17 | d17
  · have h1 := slowC (r := r) 5 (by norm_num) (by linarith) 5
    have h2 : (0.31 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5 : ℝ) ^ 2) - 3 / (5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_pos (show |r| < 10.5 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 11 with c18 | d18
  · have h1 := slowC (r := r) 5.25 (by norm_num) (by linarith) 5
    have h2 : (0.39 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5.25 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5.25 : ℝ) ^ 2) - 3 / (5.25 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_pos (show |r| < 11 by linarith), if_neg (show ¬ |r| < 10.5 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 11.5 with c19 | d19
  · have h1 := slowC (r := r) 5.5 (by norm_num) (by linarith) 5
    have h2 : (0.45 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5.5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5.5 : ℝ) ^ 2) - 3 / (5.5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_pos (show |r| < 11.5 by linarith), if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10.5 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  rcases lt_or_ge |r| 12 with c20 | d20
  · have h1 := slowC (r := r) 5.75 (by norm_num) (by linarith) 5
    have h2 : (0.5 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5.75 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5.75 : ℝ) ^ 2) - 3 / (5.75 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < 12 by linarith), if_neg (show ¬ |r| < 11.5 by linarith), if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10.5 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
    linarith
  have h1 := slowC (r := r) 6 (by norm_num) (by linarith) 5
  have h2 : (0.55 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (6 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (6 : ℝ) ^ 2) - 3 / (6 : ℝ) ^ 2 - 1.15 := by norm_num
  rw [if_neg (show ¬ |r| < 12 by linarith), if_neg (show ¬ |r| < 11.5 by linarith), if_neg (show ¬ |r| < 11 by linarith), if_neg (show ¬ |r| < 10.5 by linarith), if_neg (show ¬ |r| < 10 by linarith), if_neg (show ¬ |r| < 9.5 by linarith), if_neg (show ¬ |r| < 9 by linarith), if_neg (show ¬ |r| < 8.5 by linarith), if_neg (show ¬ |r| < 8 by linarith), if_neg (show ¬ |r| < 7.5 by linarith), if_neg (show ¬ |r| < 7 by linarith), if_neg (show ¬ |r| < 6.5 by linarith), if_neg (show ¬ |r| < 6 by linarith), if_neg (show ¬ |r| < 5.5 by linarith), if_neg (show ¬ |r| < 5 by linarith), if_neg (show ¬ |r| < 4.5 by linarith), if_neg (show ¬ |r| < 4 by linarith), if_neg (show ¬ |r| < 3.5 by linarith), if_neg (show ¬ |r| < 3 by linarith), if_neg (show ¬ |r| < 2.5 by linarith), if_neg (show ¬ |r| < 2 by linarith)]
  linarith

/-- **Space alone is positive on pole-free curves of reach 2/5.** -/
theorem space_positive_climb11 {f : ℝ → ℂ} (hf : PoleFree f)
    {L : ℝ} (hL : 0 < L) (hLL : L ≤ 2 / 5) (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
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
  have Bd : ∀ R : ℝ, 0 ≤ R → R ≤ 6.5 → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (1225 / 4096 * R ^ 5 / 5 + 525 / 512 * R ^ 3 / 3 + 225 / 256 * R)) :=
    fun R h0 _ => band_sharp hf hL hfs hL4 h0 hG
  have Bout : ∀ R : ℝ, 6.5 ≤ R → ∫ r in Ioo (-R) R, G r ≤
      k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (R - 6.5) * (L * b) := by
    intro R hR
    have := int_annulus hG (R0 := 6.5) (R := R) (M := L * b) (by norm_num) hR (fun r _ => hcrude r)
    have := Bd 6.5 (by norm_num) le_rfl
    linarith
  have hi : ∀ R : ℝ, Integrable (fun r => (Ioo (-R) R).indicator G r) :=
    fun R => hG.indicator measurableSet_Ioo
  set H : ℝ → ℝ := fun r => 0.05 * (Ioo (-12 : ℝ) 12).indicator G r + 0.05 * (Ioo (-11.5 : ℝ) 11.5).indicator G r + 0.06 * (Ioo (-11 : ℝ) 11).indicator G r + 0.08 * (Ioo (-10.5 : ℝ) 10.5).indicator G r + 0.07 * (Ioo (-10 : ℝ) 10).indicator G r + 0.06 * (Ioo (-9.5 : ℝ) 9.5).indicator G r + 0.06 * (Ioo (-9 : ℝ) 9).indicator G r + 0.08 * (Ioo (-8.5 : ℝ) 8.5).indicator G r + 0.1 * (Ioo (-8 : ℝ) 8).indicator G r + 0.11 * (Ioo (-7.5 : ℝ) 7.5).indicator G r + 0.12 * (Ioo (-7 : ℝ) 7).indicator G r + 0.11 * (Ioo (-6.5 : ℝ) 6.5).indicator G r + 0.15 * (Ioo (-6 : ℝ) 6).indicator G r + 0.2 * (Ioo (-5.5 : ℝ) 5.5).indicator G r + 0.22 * (Ioo (-5 : ℝ) 5).indicator G r + 0.26 * (Ioo (-4.5 : ℝ) 4.5).indicator G r + 0.39 * (Ioo (-4 : ℝ) 4).indicator G r + 0.51 * (Ioo (-3.5 : ℝ) 3.5).indicator G r + 0.79 * (Ioo (-3 : ℝ) 3).indicator G r + 1.32 * (Ioo (-2.5 : ℝ) 2.5).indicator G r + (2 * Real.pi - 4.24) * (Ioo (-2 : ℝ) 2).indicator G r with hH
  have hHi : Integrable H := ((((((((((((((((((((((hi 12).const_mul _).add ((hi 11.5).const_mul _)).add ((hi 11).const_mul _)).add ((hi 10.5).const_mul _)).add ((hi 10).const_mul _)).add ((hi 9.5).const_mul _)).add ((hi 9).const_mul _)).add ((hi 8.5).const_mul _)).add ((hi 8).const_mul _)).add ((hi 7.5).const_mul _)).add ((hi 7).const_mul _)).add ((hi 6.5).const_mul _)).add ((hi 6).const_mul _)).add ((hi 5.5).const_mul _)).add ((hi 5).const_mul _)).add ((hi 4.5).const_mul _)).add ((hi 4).const_mul _)).add ((hi 3.5).const_mul _)).add ((hi 3).const_mul _)).add ((hi 2.5).const_mul _)).add ((hi 2).const_mul _))
  have hmono : ∫ r, (0.55 * G r - H r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub hHi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    have hs := mul_le_mul_of_nonneg_left (slowing_step11 r) hG0
    simp only [hH, ind_eq]
    nlinarith
  have hHint : ∫ r, H r = 0.05 * (∫ r in Ioo (-12 : ℝ) 12, G r) + 0.05 * (∫ r in Ioo (-11.5 : ℝ) 11.5, G r) + 0.06 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.08 * (∫ r in Ioo (-10.5 : ℝ) 10.5, G r) + 0.07 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.06 * (∫ r in Ioo (-9.5 : ℝ) 9.5, G r) + 0.06 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.08 * (∫ r in Ioo (-8.5 : ℝ) 8.5, G r) + 0.1 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.11 * (∫ r in Ioo (-7.5 : ℝ) 7.5, G r) + 0.12 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.11 * (∫ r in Ioo (-6.5 : ℝ) 6.5, G r) + 0.15 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.2 * (∫ r in Ioo (-5.5 : ℝ) 5.5, G r) + 0.22 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 0.26 * (∫ r in Ioo (-4.5 : ℝ) 4.5, G r) + 0.39 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 0.51 * (∫ r in Ioo (-3.5 : ℝ) 3.5, G r) + 0.79 * (∫ r in Ioo (-3 : ℝ) 3, G r) + 1.32 * (∫ r in Ioo (-2.5 : ℝ) 2.5, G r) + (2 * Real.pi - 4.24) * (∫ r in Ioo (-2 : ℝ) 2, G r) := by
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
  have b6_5 := Bd 6.5 (by norm_num) (by norm_num)
  have b6 := Bd 6 (by norm_num) (by norm_num)
  have b5_5 := Bd 5.5 (by norm_num) (by norm_num)
  have b5 := Bd 5 (by norm_num) (by norm_num)
  have b4_5 := Bd 4.5 (by norm_num) (by norm_num)
  have b4 := Bd 4 (by norm_num) (by norm_num)
  have b3_5 := Bd 3.5 (by norm_num) (by norm_num)
  have b3 := Bd 3 (by norm_num) (by norm_num)
  have b2_5 := Bd 2.5 (by norm_num) (by norm_num)
  have b2 := Bd 2 (by norm_num) (by norm_num)
  have b12 := Bout 12 (by norm_num)
  have b11_5 := Bout 11.5 (by norm_num)
  have b11 := Bout 11 (by norm_num)
  have b10_5 := Bout 10.5 (by norm_num)
  have b10 := Bout 10 (by norm_num)
  have b9_5 := Bout 9.5 (by norm_num)
  have b9 := Bout 9 (by norm_num)
  have b8_5 := Bout 8.5 (by norm_num)
  have b8 := Bout 8 (by norm_num)
  have b7_5 := Bout 7.5 (by norm_num)
  have b7 := Bout 7 (by norm_num)
  have hsum : 0.05 * (∫ r in Ioo (-12 : ℝ) 12, G r) + 0.05 * (∫ r in Ioo (-11.5 : ℝ) 11.5, G r) + 0.06 * (∫ r in Ioo (-11 : ℝ) 11, G r) + 0.08 * (∫ r in Ioo (-10.5 : ℝ) 10.5, G r) + 0.07 * (∫ r in Ioo (-10 : ℝ) 10, G r) + 0.06 * (∫ r in Ioo (-9.5 : ℝ) 9.5, G r) + 0.06 * (∫ r in Ioo (-9 : ℝ) 9, G r) + 0.08 * (∫ r in Ioo (-8.5 : ℝ) 8.5, G r) + 0.1 * (∫ r in Ioo (-8 : ℝ) 8, G r) + 0.11 * (∫ r in Ioo (-7.5 : ℝ) 7.5, G r) + 0.12 * (∫ r in Ioo (-7 : ℝ) 7, G r) + 0.11 * (∫ r in Ioo (-6.5 : ℝ) 6.5, G r) + 0.15 * (∫ r in Ioo (-6 : ℝ) 6, G r) + 0.2 * (∫ r in Ioo (-5.5 : ℝ) 5.5, G r) + 0.22 * (∫ r in Ioo (-5 : ℝ) 5, G r) + 0.26 * (∫ r in Ioo (-4.5 : ℝ) 4.5, G r) + 0.39 * (∫ r in Ioo (-4 : ℝ) 4, G r) + 0.51 * (∫ r in Ioo (-3.5 : ℝ) 3.5, G r) + 0.79 * (∫ r in Ioo (-3 : ℝ) 3, G r) + 1.32 * (∫ r in Ioo (-2.5 : ℝ) 2.5, G r) + (2 * Real.pi - 4.24) * (∫ r in Ioo (-2 : ℝ) 2, G r) ≤ 0.05 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (12 - 6.5) * (L * b)) + 0.05 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11.5 - 6.5) * (L * b)) + 0.06 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11 - 6.5) * (L * b)) + 0.08 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10.5 - 6.5) * (L * b)) + 0.07 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10 - 6.5) * (L * b)) + 0.06 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9.5 - 6.5) * (L * b)) + 0.06 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9 - 6.5) * (L * b)) + 0.08 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8.5 - 6.5) * (L * b)) + 0.1 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8 - 6.5) * (L * b)) + 0.11 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7.5 - 6.5) * (L * b)) + 0.12 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7 - 6.5) * (L * b)) + 0.11 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5))) + 0.15 * (k * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.2 * (k * (2 * (1225 / 4096 * 5.5 ^ 5 / 5 + 525 / 512 * 5.5 ^ 3 / 3 + 225 / 256 * 5.5))) + 0.22 * (k * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.26 * (k * (2 * (1225 / 4096 * 4.5 ^ 5 / 5 + 525 / 512 * 4.5 ^ 3 / 3 + 225 / 256 * 4.5))) + 0.39 * (k * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 0.51 * (k * (2 * (1225 / 4096 * 3.5 ^ 5 / 5 + 525 / 512 * 3.5 ^ 3 / 3 + 225 / 256 * 3.5))) + 0.79 * (k * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + 1.32 * (k * (2 * (1225 / 4096 * 2.5 ^ 5 / 5 + 525 / 512 * 2.5 ^ 3 / 3 + 225 / 256 * 2.5))) + (2 * Real.pi - 4.24) * (k * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) := by
    have m12 := mul_le_mul_of_nonneg_left b12 (show (0 : ℝ) ≤ 0.05 by norm_num)
    have m11_5 := mul_le_mul_of_nonneg_left b11_5 (show (0 : ℝ) ≤ 0.05 by norm_num)
    have m11 := mul_le_mul_of_nonneg_left b11 (show (0 : ℝ) ≤ 0.06 by norm_num)
    have m10_5 := mul_le_mul_of_nonneg_left b10_5 (show (0 : ℝ) ≤ 0.08 by norm_num)
    have m10 := mul_le_mul_of_nonneg_left b10 (show (0 : ℝ) ≤ 0.07 by norm_num)
    have m9_5 := mul_le_mul_of_nonneg_left b9_5 (show (0 : ℝ) ≤ 0.06 by norm_num)
    have m9 := mul_le_mul_of_nonneg_left b9 (show (0 : ℝ) ≤ 0.06 by norm_num)
    have m8_5 := mul_le_mul_of_nonneg_left b8_5 (show (0 : ℝ) ≤ 0.08 by norm_num)
    have m8 := mul_le_mul_of_nonneg_left b8 (show (0 : ℝ) ≤ 0.1 by norm_num)
    have m7_5 := mul_le_mul_of_nonneg_left b7_5 (show (0 : ℝ) ≤ 0.11 by norm_num)
    have m7 := mul_le_mul_of_nonneg_left b7 (show (0 : ℝ) ≤ 0.12 by norm_num)
    have m6_5 := mul_le_mul_of_nonneg_left b6_5 (show (0 : ℝ) ≤ 0.11 by norm_num)
    have m6 := mul_le_mul_of_nonneg_left b6 (show (0 : ℝ) ≤ 0.15 by norm_num)
    have m5_5 := mul_le_mul_of_nonneg_left b5_5 (show (0 : ℝ) ≤ 0.2 by norm_num)
    have m5 := mul_le_mul_of_nonneg_left b5 (show (0 : ℝ) ≤ 0.22 by norm_num)
    have m4_5 := mul_le_mul_of_nonneg_left b4_5 (show (0 : ℝ) ≤ 0.26 by norm_num)
    have m4 := mul_le_mul_of_nonneg_left b4 (show (0 : ℝ) ≤ 0.39 by norm_num)
    have m3_5 := mul_le_mul_of_nonneg_left b3_5 (show (0 : ℝ) ≤ 0.51 by norm_num)
    have m3 := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ 0.79 by norm_num)
    have m2_5 := mul_le_mul_of_nonneg_left b2_5 (show (0 : ℝ) ≤ 1.32 by norm_num)
    have m2 := mul_le_mul_of_nonneg_left b2 hc2
    linarith
  have hk' : k ≤ (1 / 5) ^ 4 * (2 / 5) * b := by
    simp only [hk]
    have h1 : (L / 2) ^ 4 ≤ (1 / 5) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : L * b ≤ 2 / 5 * b := mul_le_mul_of_nonneg_right hLL hb0
    calc (L / 2) ^ 4 * (L * b) ≤ (1 / 5) ^ 4 * (2 / 5 * b) := by gcongr
      _ = _ := by ring
  have hLb : L * b ≤ 2 / 5 * b := mul_le_mul_of_nonneg_right hLL hb0
  -- the cost, at its largest, against the budget
  have hpos : ∀ x : ℝ, 0 ≤ x → x * k ≤ x * ((1 / 5) ^ 4 * (2 / 5) * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hk' hx
  have hpos2 : ∀ x : ℝ, 0 ≤ x → x * (L * b) ≤ x * (2 / 5 * b) :=
    fun x hx => mul_le_mul_of_nonneg_left hLb hx
  have hcost : 0.05 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (12 - 6.5) * (L * b)) + 0.05 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11.5 - 6.5) * (L * b)) + 0.06 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11 - 6.5) * (L * b)) + 0.08 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10.5 - 6.5) * (L * b)) + 0.07 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10 - 6.5) * (L * b)) + 0.06 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9.5 - 6.5) * (L * b)) + 0.06 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9 - 6.5) * (L * b)) + 0.08 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8.5 - 6.5) * (L * b)) + 0.1 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8 - 6.5) * (L * b)) + 0.11 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7.5 - 6.5) * (L * b)) + 0.12 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7 - 6.5) * (L * b)) + 0.11 * (k * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5))) + 0.15 * (k * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.2 * (k * (2 * (1225 / 4096 * 5.5 ^ 5 / 5 + 525 / 512 * 5.5 ^ 3 / 3 + 225 / 256 * 5.5))) + 0.22 * (k * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.26 * (k * (2 * (1225 / 4096 * 4.5 ^ 5 / 5 + 525 / 512 * 4.5 ^ 3 / 3 + 225 / 256 * 4.5))) + 0.39 * (k * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 0.51 * (k * (2 * (1225 / 4096 * 3.5 ^ 5 / 5 + 525 / 512 * 3.5 ^ 3 / 3 + 225 / 256 * 3.5))) + 0.79 * (k * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + 1.32 * (k * (2 * (1225 / 4096 * 2.5 ^ 5 / 5 + 525 / 512 * 2.5 ^ 3 / 3 + 225 / 256 * 2.5))) + (2 * Real.pi - 4.24) * (k * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) ≤ 0.05 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (12 - 6.5) * (2 / 5 * b)) + 0.05 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11.5 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11 - 6.5) * (2 / 5 * b)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10.5 - 6.5) * (2 / 5 * b)) + 0.07 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9.5 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9 - 6.5) * (2 / 5 * b)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8.5 - 6.5) * (2 / 5 * b)) + 0.1 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8 - 6.5) * (2 / 5 * b)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7.5 - 6.5) * (2 / 5 * b)) + 0.12 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7 - 6.5) * (2 / 5 * b)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5))) + 0.15 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.2 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 5.5 ^ 5 / 5 + 525 / 512 * 5.5 ^ 3 / 3 + 225 / 256 * 5.5))) + 0.22 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.26 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 4.5 ^ 5 / 5 + 525 / 512 * 4.5 ^ 3 / 3 + 225 / 256 * 4.5))) + 0.39 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 0.51 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 3.5 ^ 5 / 5 + 525 / 512 * 3.5 ^ 3 / 3 + 225 / 256 * 3.5))) + 0.79 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + 1.32 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 2.5 ^ 5 / 5 + 525 / 512 * 2.5 ^ 3 / 3 + 225 / 256 * 2.5))) + (2 * Real.pi - 4.24) * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) := by
    gcongr
  have hfin : 0.05 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (12 - 6.5) * (2 / 5 * b)) + 0.05 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11.5 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11 - 6.5) * (2 / 5 * b)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10.5 - 6.5) * (2 / 5 * b)) + 0.07 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9.5 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9 - 6.5) * (2 / 5 * b)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8.5 - 6.5) * (2 / 5 * b)) + 0.1 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8 - 6.5) * (2 / 5 * b)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7.5 - 6.5) * (2 / 5 * b)) + 0.12 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7 - 6.5) * (2 / 5 * b)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5))) + 0.15 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.2 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 5.5 ^ 5 / 5 + 525 / 512 * 5.5 ^ 3 / 3 + 225 / 256 * 5.5))) + 0.22 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.26 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 4.5 ^ 5 / 5 + 525 / 512 * 4.5 ^ 3 / 3 + 225 / 256 * 4.5))) + 0.39 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 0.51 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 3.5 ^ 5 / 5 + 525 / 512 * 3.5 ^ 3 / 3 + 225 / 256 * 3.5))) + 0.79 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + 1.32 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 2.5 ^ 5 / 5 + 525 / 512 * 2.5 ^ 3 / 3 + 225 / 256 * 2.5))) + (2 * Real.pi - 4.24) * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) ≤ 0.55 * (2 * Real.pi * b) := by
    have e : 0.05 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (12 - 6.5) * (2 / 5 * b)) + 0.05 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11.5 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11 - 6.5) * (2 / 5 * b)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10.5 - 6.5) * (2 / 5 * b)) + 0.07 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9.5 - 6.5) * (2 / 5 * b)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9 - 6.5) * (2 / 5 * b)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8.5 - 6.5) * (2 / 5 * b)) + 0.1 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8 - 6.5) * (2 / 5 * b)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7.5 - 6.5) * (2 / 5 * b)) + 0.12 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7 - 6.5) * (2 / 5 * b)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5))) + 0.15 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.2 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 5.5 ^ 5 / 5 + 525 / 512 * 5.5 ^ 3 / 3 + 225 / 256 * 5.5))) + 0.22 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.26 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 4.5 ^ 5 / 5 + 525 / 512 * 4.5 ^ 3 / 3 + 225 / 256 * 4.5))) + 0.39 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 0.51 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 3.5 ^ 5 / 5 + 525 / 512 * 3.5 ^ 3 / 3 + 225 / 256 * 3.5))) + 0.79 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + 1.32 * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 2.5 ^ 5 / 5 + 525 / 512 * 2.5 ^ 3 / 3 + 225 / 256 * 2.5))) + (2 * Real.pi - 4.24) * (((1 / 5) ^ 4 * (2 / 5) * b) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2))) = (0.05 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (12 - 6.5) * (2 / 5)) + 0.05 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11.5 - 6.5) * (2 / 5)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (11 - 6.5) * (2 / 5)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10.5 - 6.5) * (2 / 5)) + 0.07 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (10 - 6.5) * (2 / 5)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9.5 - 6.5) * (2 / 5)) + 0.06 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (9 - 6.5) * (2 / 5)) + 0.08 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8.5 - 6.5) * (2 / 5)) + 0.1 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (8 - 6.5) * (2 / 5)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7.5 - 6.5) * (2 / 5)) + 0.12 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5)) + 2 * (7 - 6.5) * (2 / 5)) + 0.11 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6.5 ^ 5 / 5 + 525 / 512 * 6.5 ^ 3 / 3 + 225 / 256 * 6.5))) + 0.15 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 6 ^ 5 / 5 + 525 / 512 * 6 ^ 3 / 3 + 225 / 256 * 6))) + 0.2 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 5.5 ^ 5 / 5 + 525 / 512 * 5.5 ^ 3 / 3 + 225 / 256 * 5.5))) + 0.22 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 5 ^ 5 / 5 + 525 / 512 * 5 ^ 3 / 3 + 225 / 256 * 5))) + 0.26 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 4.5 ^ 5 / 5 + 525 / 512 * 4.5 ^ 3 / 3 + 225 / 256 * 4.5))) + 0.39 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 4 ^ 5 / 5 + 525 / 512 * 4 ^ 3 / 3 + 225 / 256 * 4))) + 0.51 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 3.5 ^ 5 / 5 + 525 / 512 * 3.5 ^ 3 / 3 + 225 / 256 * 3.5))) + 0.79 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 3 ^ 5 / 5 + 525 / 512 * 3 ^ 3 / 3 + 225 / 256 * 3))) + 1.32 * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 2.5 ^ 5 / 5 + 525 / 512 * 2.5 ^ 3 / 3 + 225 / 256 * 2.5))) + (2 * Real.pi - 4.24) * (((1 / 5) ^ 4 * (2 / 5)) * (2 * (1225 / 4096 * 2 ^ 5 / 5 + 525 / 512 * 2 ^ 3 / 3 + 225 / 256 * 2)))) * b := by ring
    rw [e, show 0.55 * (2 * Real.pi * b) = (0.55 * (2 * Real.pi)) * b by ring]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    norm_num
    nlinarith
  linarith

/-- **Positivity at reach 2/5.** -/
theorem posAt_climb11 : PosAt (2 / 5) := by
  intro f hf hfs
  have hlog : (2 / 5 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  exact (short_reach hf hlog hfs).mpr
    (space_positive_climb11 hf (by norm_num) le_rfl hfs)

#print axioms posAt_climb11

end
end N.Climb
