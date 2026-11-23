import Prelude

/-! **126, the climb to reach 0.69.** The optimal single-frequency bound (`KernInt`), certified at the
midpoints of 42 frequency bands of width 1/4 up to 10.5 (`trig_cert`, `hyp_cert`, `kint_bound`),
moved across each band (`G_band`), and the complex-Stirling slowing as a step function with the same
bands (≥ 0.39 above 10.5). Space alone is positive on every pole-free curve of reach 0.69, so
positivity holds at reach 0.69 (just below log 2 ≈ 0.6931, where the first birth is read). -/

namespace N.Climb

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection
open scoped FourierTransform

noncomputable section

set_option maxHeartbeats 0 in
theorem slowing_step12 (r : ℝ) :
    (39 / 100 : ℝ) - ((1 / 25 : ℝ) * (if |r| < (21 / 2 : ℝ) then 1 else 0) + (1 / 25 : ℝ) * (if |r| < (41 / 4 : ℝ) then 1 else 0) + (1 / 25 : ℝ) * (if |r| < (10 : ℝ) then 1 else 0) + (3 / 100 : ℝ) * (if |r| < (39 / 4 : ℝ) then 1 else 0) + (3 / 100 : ℝ) * (if |r| < (19 / 2 : ℝ) then 1 else 0) + (3 / 100 : ℝ) * (if |r| < (37 / 4 : ℝ) then 1 else 0) + (3 / 100 : ℝ) * (if |r| < (9 : ℝ) then 1 else 0) + (3 / 100 : ℝ) * (if |r| < (35 / 4 : ℝ) then 1 else 0) + (1 / 25 : ℝ) * (if |r| < (17 / 2 : ℝ) then 1 else 0) + (1 / 25 : ℝ) * (if |r| < (33 / 4 : ℝ) then 1 else 0) + (1 / 20 : ℝ) * (if |r| < (8 : ℝ) then 1 else 0) + (1 / 20 : ℝ) * (if |r| < (31 / 4 : ℝ) then 1 else 0) + (1 / 20 : ℝ) * (if |r| < (15 / 2 : ℝ) then 1 else 0) + (3 / 50 : ℝ) * (if |r| < (29 / 4 : ℝ) then 1 else 0) + (7 / 100 : ℝ) * (if |r| < (7 : ℝ) then 1 else 0) + (1 / 20 : ℝ) * (if |r| < (27 / 4 : ℝ) then 1 else 0) + (1 / 20 : ℝ) * (if |r| < (13 / 2 : ℝ) then 1 else 0) + (3 / 50 : ℝ) * (if |r| < (25 / 4 : ℝ) then 1 else 0) + (7 / 100 : ℝ) * (if |r| < (6 : ℝ) then 1 else 0) + (2 / 25 : ℝ) * (if |r| < (23 / 4 : ℝ) then 1 else 0) + (9 / 100 : ℝ) * (if |r| < (11 / 2 : ℝ) then 1 else 0) + (11 / 100 : ℝ) * (if |r| < (21 / 4 : ℝ) then 1 else 0) + (3 / 25 : ℝ) * (if |r| < (5 : ℝ) then 1 else 0) + (1 / 10 : ℝ) * (if |r| < (19 / 4 : ℝ) then 1 else 0) + (3 / 25 : ℝ) * (if |r| < (9 / 2 : ℝ) then 1 else 0) + (7 / 50 : ℝ) * (if |r| < (17 / 4 : ℝ) then 1 else 0) + (9 / 50 : ℝ) * (if |r| < (4 : ℝ) then 1 else 0) + (21 / 100 : ℝ) * (if |r| < (15 / 4 : ℝ) then 1 else 0) + (6 / 25 : ℝ) * (if |r| < (7 / 2 : ℝ) then 1 else 0) + (27 / 100 : ℝ) * (if |r| < (13 / 4 : ℝ) then 1 else 0) + (17 / 50 : ℝ) * (if |r| < (3 : ℝ) then 1 else 0) + (9 / 20 : ℝ) * (if |r| < (11 / 4 : ℝ) then 1 else 0) + (29 / 50 : ℝ) * (if |r| < (5 / 2 : ℝ) then 1 else 0) + (37 / 50 : ℝ) * (if |r| < (9 / 4 : ℝ) then 1 else 0) + (2 * Real.pi - (106 / 25 : ℝ)) * (if |r| < (2 : ℝ) then 1 else 0)) ≤ EF.gammaBracket r := by
  have gg := gammaBracket_gt r
  have hpi := Real.pi_gt_d2
  rcases lt_or_ge |r| (2 : ℝ) with c0 | d0
  · rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_pos (show |r| < (13 / 4 : ℝ) by linarith), if_pos (show |r| < (3 : ℝ) by linarith), if_pos (show |r| < (11 / 4 : ℝ) by linarith), if_pos (show |r| < (5 / 2 : ℝ) by linarith), if_pos (show |r| < (9 / 4 : ℝ) by linarith), if_pos (show |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (9 / 4 : ℝ) with c1 | d1
  · have h1 := slowC (r := r) (1 : ℝ) (by norm_num) (by linarith) 0
    have h2 : (-106 / 25 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 / 16 + (1 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (1 : ℝ) ^ 2) - 3 / (1 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_pos (show |r| < (13 / 4 : ℝ) by linarith), if_pos (show |r| < (3 : ℝ) by linarith), if_pos (show |r| < (11 / 4 : ℝ) by linarith), if_pos (show |r| < (5 / 2 : ℝ) by linarith), if_pos (show |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (5 / 2 : ℝ) with c2 | d2
  · have h1 := slowC (r := r) (9 / 8 : ℝ) (by norm_num) (by linarith) 0
    have h2 : (-7 / 2 : ℝ) ≤ (1 / 2) * ((0 : ℕ) * 0.6931471803 + (1 - 2 ^ 0 / (1 / 16 + (9 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (9 / 8 : ℝ) ^ 2) - 3 / (9 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_pos (show |r| < (13 / 4 : ℝ) by linarith), if_pos (show |r| < (3 : ℝ) by linarith), if_pos (show |r| < (11 / 4 : ℝ) by linarith), if_pos (show |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (11 / 4 : ℝ) with c3 | d3
  · have h1 := slowC (r := r) (5 / 4 : ℝ) (by norm_num) (by linarith) 1
    have h2 : (-73 / 25 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (5 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5 / 4 : ℝ) ^ 2) - 3 / (5 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_pos (show |r| < (13 / 4 : ℝ) by linarith), if_pos (show |r| < (3 : ℝ) by linarith), if_pos (show |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (3 : ℝ) with c4 | d4
  · have h1 := slowC (r := r) (11 / 8 : ℝ) (by norm_num) (by linarith) 1
    have h2 : (-247 / 100 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (11 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (11 / 8 : ℝ) ^ 2) - 3 / (11 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_pos (show |r| < (13 / 4 : ℝ) by linarith), if_pos (show |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (13 / 4 : ℝ) with c5 | d5
  · have h1 := slowC (r := r) (3 / 2 : ℝ) (by norm_num) (by linarith) 1
    have h2 : (-213 / 100 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (3 / 2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3 / 2 : ℝ) ^ 2) - 3 / (3 / 2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_pos (show |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (7 / 2 : ℝ) with c6 | d6
  · have h1 := slowC (r := r) (13 / 8 : ℝ) (by norm_num) (by linarith) 1
    have h2 : (-93 / 50 : ℝ) ≤ (1 / 2) * ((1 : ℕ) * 0.6931471803 + (1 - 2 ^ 1 / (1 / 16 + (13 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (13 / 8 : ℝ) ^ 2) - 3 / (13 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_pos (show |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (15 / 4 : ℝ) with c7 | d7
  · have h1 := slowC (r := r) (7 / 4 : ℝ) (by norm_num) (by linarith) 2
    have h2 : (-81 / 50 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (7 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (7 / 4 : ℝ) ^ 2) - 3 / (7 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_pos (show |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (4 : ℝ) with c8 | d8
  · have h1 := slowC (r := r) (15 / 8 : ℝ) (by norm_num) (by linarith) 2
    have h2 : (-141 / 100 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (15 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (15 / 8 : ℝ) ^ 2) - 3 / (15 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_pos (show |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (17 / 4 : ℝ) with c9 | d9
  · have h1 := slowC (r := r) (2 : ℝ) (by norm_num) (by linarith) 2
    have h2 : (-123 / 100 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (2 : ℝ) ^ 2) - 3 / (2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_pos (show |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (9 / 2 : ℝ) with c10 | d10
  · have h1 := slowC (r := r) (17 / 8 : ℝ) (by norm_num) (by linarith) 2
    have h2 : (-109 / 100 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (17 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (17 / 8 : ℝ) ^ 2) - 3 / (17 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_pos (show |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (19 / 4 : ℝ) with c11 | d11
  · have h1 := slowC (r := r) (9 / 4 : ℝ) (by norm_num) (by linarith) 2
    have h2 : (-97 / 100 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (9 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (9 / 4 : ℝ) ^ 2) - 3 / (9 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_pos (show |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (5 : ℝ) with c12 | d12
  · have h1 := slowC (r := r) (19 / 8 : ℝ) (by norm_num) (by linarith) 2
    have h2 : (-87 / 100 : ℝ) ≤ (1 / 2) * ((2 : ℕ) * 0.6931471803 + (1 - 2 ^ 2 / (1 / 16 + (19 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (19 / 8 : ℝ) ^ 2) - 3 / (19 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_pos (show |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (21 / 4 : ℝ) with c13 | d13
  · have h1 := slowC (r := r) (5 / 2 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-3 / 4 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (5 / 2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5 / 2 : ℝ) ^ 2) - 3 / (5 / 2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_pos (show |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (11 / 2 : ℝ) with c14 | d14
  · have h1 := slowC (r := r) (21 / 8 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-16 / 25 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (21 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (21 / 8 : ℝ) ^ 2) - 3 / (21 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_pos (show |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (23 / 4 : ℝ) with c15 | d15
  · have h1 := slowC (r := r) (11 / 4 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-11 / 20 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (11 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (11 / 4 : ℝ) ^ 2) - 3 / (11 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_pos (show |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (6 : ℝ) with c16 | d16
  · have h1 := slowC (r := r) (23 / 8 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-47 / 100 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (23 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (23 / 8 : ℝ) ^ 2) - 3 / (23 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_pos (show |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (25 / 4 : ℝ) with c17 | d17
  · have h1 := slowC (r := r) (3 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-2 / 5 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (3 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (3 : ℝ) ^ 2) - 3 / (3 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_pos (show |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (13 / 2 : ℝ) with c18 | d18
  · have h1 := slowC (r := r) (25 / 8 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-17 / 50 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (25 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (25 / 8 : ℝ) ^ 2) - 3 / (25 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_pos (show |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (27 / 4 : ℝ) with c19 | d19
  · have h1 := slowC (r := r) (13 / 4 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-29 / 100 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (13 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (13 / 4 : ℝ) ^ 2) - 3 / (13 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_pos (show |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (7 : ℝ) with c20 | d20
  · have h1 := slowC (r := r) (27 / 8 : ℝ) (by norm_num) (by linarith) 3
    have h2 : (-6 / 25 : ℝ) ≤ (1 / 2) * ((3 : ℕ) * 0.6931471803 + (1 - 2 ^ 3 / (1 / 16 + (27 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (27 / 8 : ℝ) ^ 2) - 3 / (27 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_pos (show |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (29 / 4 : ℝ) with c21 | d21
  · have h1 := slowC (r := r) (7 / 2 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (-17 / 100 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (7 / 2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (7 / 2 : ℝ) ^ 2) - 3 / (7 / 2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_pos (show |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (15 / 2 : ℝ) with c22 | d22
  · have h1 := slowC (r := r) (29 / 8 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (-11 / 100 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (29 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (29 / 8 : ℝ) ^ 2) - 3 / (29 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_pos (show |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (31 / 4 : ℝ) with c23 | d23
  · have h1 := slowC (r := r) (15 / 4 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (-3 / 50 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (15 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (15 / 4 : ℝ) ^ 2) - 3 / (15 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_pos (show |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (8 : ℝ) with c24 | d24
  · have h1 := slowC (r := r) (31 / 8 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (-1 / 100 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (31 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (31 / 8 : ℝ) ^ 2) - 3 / (31 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_pos (show |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (33 / 4 : ℝ) with c25 | d25
  · have h1 := slowC (r := r) (4 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (1 / 25 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (4 : ℝ) ^ 2) - 3 / (4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_pos (show |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (17 / 2 : ℝ) with c26 | d26
  · have h1 := slowC (r := r) (33 / 8 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (2 / 25 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (33 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (33 / 8 : ℝ) ^ 2) - 3 / (33 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_pos (show |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (35 / 4 : ℝ) with c27 | d27
  · have h1 := slowC (r := r) (17 / 4 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (3 / 25 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (17 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (17 / 4 : ℝ) ^ 2) - 3 / (17 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_pos (show |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (9 : ℝ) with c28 | d28
  · have h1 := slowC (r := r) (35 / 8 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (3 / 20 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (35 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (35 / 8 : ℝ) ^ 2) - 3 / (35 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_pos (show |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (37 / 4 : ℝ) with c29 | d29
  · have h1 := slowC (r := r) (9 / 2 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (9 / 50 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (9 / 2 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (9 / 2 : ℝ) ^ 2) - 3 / (9 / 2 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_pos (show |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (19 / 2 : ℝ) with c30 | d30
  · have h1 := slowC (r := r) (37 / 8 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (21 / 100 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (37 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (37 / 8 : ℝ) ^ 2) - 3 / (37 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_pos (show |r| < (19 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (39 / 4 : ℝ) with c31 | d31
  · have h1 := slowC (r := r) (19 / 4 : ℝ) (by norm_num) (by linarith) 4
    have h2 : (6 / 25 : ℝ) ≤ (1 / 2) * ((4 : ℕ) * 0.6931471803 + (1 - 2 ^ 4 / (1 / 16 + (19 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (19 / 4 : ℝ) ^ 2) - 3 / (19 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_pos (show |r| < (39 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (10 : ℝ) with c32 | d32
  · have h1 := slowC (r := r) (39 / 8 : ℝ) (by norm_num) (by linarith) 5
    have h2 : (27 / 100 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (39 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (39 / 8 : ℝ) ^ 2) - 3 / (39 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_pos (show |r| < (10 : ℝ) by linarith), if_neg (show ¬ |r| < (39 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (41 / 4 : ℝ) with c33 | d33
  · have h1 := slowC (r := r) (5 : ℝ) (by norm_num) (by linarith) 5
    have h2 : (31 / 100 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (5 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (5 : ℝ) ^ 2) - 3 / (5 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_pos (show |r| < (41 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (10 : ℝ) by linarith), if_neg (show ¬ |r| < (39 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  rcases lt_or_ge |r| (21 / 2 : ℝ) with c34 | d34
  · have h1 := slowC (r := r) (41 / 8 : ℝ) (by norm_num) (by linarith) 5
    have h2 : (7 / 20 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (41 / 8 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (41 / 8 : ℝ) ^ 2) - 3 / (41 / 8 : ℝ) ^ 2 - 1.15 := by norm_num
    rw [if_pos (show |r| < (21 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (41 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (10 : ℝ) by linarith), if_neg (show ¬ |r| < (39 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
    linarith
  have h1 := slowC (r := r) (21 / 4 : ℝ) (by norm_num) (by linarith) 5
  have h2 : (39 / 100 : ℝ) ≤ (1 / 2) * ((5 : ℕ) * 0.6931471803 + (1 - 2 ^ 5 / (1 / 16 + (21 / 4 : ℝ) ^ 2))) - (1 / 8) / (1 / 16 + (21 / 4 : ℝ) ^ 2) - 3 / (21 / 4 : ℝ) ^ 2 - 1.15 := by norm_num
  rw [if_neg (show ¬ |r| < (21 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (41 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (10 : ℝ) by linarith), if_neg (show ¬ |r| < (39 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (37 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 : ℝ) by linarith), if_neg (show ¬ |r| < (35 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (33 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (8 : ℝ) by linarith), if_neg (show ¬ |r| < (31 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (29 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 : ℝ) by linarith), if_neg (show ¬ |r| < (27 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (25 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (6 : ℝ) by linarith), if_neg (show ¬ |r| < (23 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (21 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 : ℝ) by linarith), if_neg (show ¬ |r| < (19 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (17 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (4 : ℝ) by linarith), if_neg (show ¬ |r| < (15 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (7 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (13 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (3 : ℝ) by linarith), if_neg (show ¬ |r| < (11 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (5 / 2 : ℝ) by linarith), if_neg (show ¬ |r| < (9 / 4 : ℝ) by linarith), if_neg (show ¬ |r| < (2 : ℝ) by linarith)]
  linarith

set_option maxHeartbeats 0 in
/-- **Space alone is positive on pole-free curves of reach 0.69.** -/
theorem space_positive_climb12 {f : ℝ → ℂ} (hf : PoleFree f)
    (hfs : tsupport f ⊆ Set.Icc (-(69 / 200 : ℝ)) (69 / 200)) :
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
  have hh : (0 : ℝ) < 69 / 200 := by norm_num
  have hch : |Real.cosh ((69 / 200 : ℝ) / 2) - Ch8 ((69 / 200 : ℝ) / 2)| ≤ 1 / 10 ^ 9 := by
    have := (hyp_cert (x := (69 / 200 : ℝ) / 2) (by norm_num [abs_le])).1
    refine this.trans ?_; norm_num
  have hsh : |Real.sinh ((69 / 200 : ℝ) / 2) - Sh8 ((69 / 200 : ℝ) / 2)| ≤ 1 / 10 ^ 9 := by
    have := (hyp_cert (x := (69 / 200 : ℝ) / 2) (by norm_num [abs_le])).2
    refine this.trans ?_; norm_num
  have hSh : Real.sinh (69 / 200 : ℝ) ≤ Sh8 (69 / 200 : ℝ) + 1 / 10 ^ 8 := by
    have := (hyp_cert (x := (69 / 200 : ℝ)) (by norm_num [abs_le])).2
    have h2 : |(69 / 200 : ℝ)| ^ 8 * (9 / 322560) ≤ 1 / 10 ^ 8 := by norm_num
    linarith [(abs_le.mp (this.trans h2)).2]
  have k0 : Kint (69 / 200) (1 / 8 : ℝ) (199 / 200 : ℝ) (249 / 1000 : ℝ) ≤ (1 / 2500 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (1 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m0 : ∀ r : ℝ, (0 : ℝ) ≤ |r| → |r| < (1 / 4 : ℝ) → G r ≤ b * (13 / 2500 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (1 / 8 : ℝ) (199 / 200 : ℝ) (249 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (1 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (1 / 8 : ℝ) (199 / 200 : ℝ) (249 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (1 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (13 / 2500 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (1 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k1 : Kint (69 / 200) (3 / 8 : ℝ) (124 / 125 : ℝ) (747 / 1000 : ℝ) ≤ (1 / 2000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (3 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m1 : ∀ r : ℝ, (1 / 4 : ℝ) ≤ |r| → |r| < (1 / 2 : ℝ) → G r ≤ b * (53 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (3 / 8 : ℝ) (124 / 125 : ℝ) (747 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (3 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (3 / 8 : ℝ) (124 / 125 : ℝ) (747 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (3 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (53 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (3 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k2 : Kint (69 / 200) (5 / 8 : ℝ) (987 / 1000 : ℝ) (31 / 25 : ℝ) ≤ (1 / 2000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (5 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m2 : ∀ r : ℝ, (1 / 2 : ℝ) ≤ |r| → |r| < (3 / 4 : ℝ) → G r ≤ b * (53 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (5 / 8 : ℝ) (987 / 1000 : ℝ) (31 / 25 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (5 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (5 / 8 : ℝ) (987 / 1000 : ℝ) (31 / 25 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (5 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (53 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (5 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k3 : Kint (69 / 200) (7 / 8 : ℝ) (49 / 50 : ℝ) (1729 / 1000 : ℝ) ≤ (7 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (7 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m3 : ∀ r : ℝ, (3 / 4 : ℝ) ≤ |r| → |r| < (1 : ℝ) → G r ≤ b * (11 / 2000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (7 / 8 : ℝ) (49 / 50 : ℝ) (1729 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (7 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (7 / 8 : ℝ) (49 / 50 : ℝ) (1729 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (7 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (11 / 2000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (7 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k4 : Kint (69 / 200) (9 / 8 : ℝ) (97 / 100 : ℝ) (221 / 100 : ℝ) ≤ (9 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (9 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m4 : ∀ r : ℝ, (1 : ℝ) ≤ |r| → |r| < (5 / 4 : ℝ) → G r ≤ b * (57 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (9 / 8 : ℝ) (97 / 100 : ℝ) (221 / 100 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (9 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (9 / 8 : ℝ) (97 / 100 : ℝ) (221 / 100 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (9 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (57 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (9 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k5 : Kint (69 / 200) (11 / 8 : ℝ) (479 / 500 : ℝ) (2681 / 1000 : ℝ) ≤ (7 / 5000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (11 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m5 : ∀ r : ℝ, (5 / 4 : ℝ) ≤ |r| → |r| < (3 / 2 : ℝ) → G r ≤ b * (63 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (11 / 8 : ℝ) (479 / 500 : ℝ) (2681 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (11 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (11 / 8 : ℝ) (479 / 500 : ℝ) (2681 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (11 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (63 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (11 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k6 : Kint (69 / 200) (13 / 8 : ℝ) (118 / 125 : ℝ) (157 / 50 : ℝ) ≤ (21 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (13 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m6 : ∀ r : ℝ, (3 / 2 : ℝ) ≤ |r| → |r| < (7 / 4 : ℝ) → G r ≤ b * (71 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (13 / 8 : ℝ) (118 / 125 : ℝ) (157 / 50 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (13 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (13 / 8 : ℝ) (118 / 125 : ℝ) (157 / 50 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (13 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (71 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (13 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k7 : Kint (69 / 200) (15 / 8 : ℝ) (927 / 1000 : ℝ) (717 / 200 : ℝ) ≤ (33 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (15 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m7 : ∀ r : ℝ, (7 / 4 : ℝ) ≤ |r| → |r| < (2 : ℝ) → G r ≤ b * (21 / 2500 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (15 / 8 : ℝ) (927 / 1000 : ℝ) (717 / 200 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (15 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (15 / 8 : ℝ) (927 / 1000 : ℝ) (717 / 200 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (15 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (21 / 2500 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (15 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k8 : Kint (69 / 200) (17 / 8 : ℝ) (227 / 250 : ℝ) (2007 / 500 : ℝ) ≤ (1 / 200 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (17 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m8 : ∀ r : ℝ, (2 : ℝ) ≤ |r| → |r| < (9 / 4 : ℝ) → G r ≤ b * (103 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (17 / 8 : ℝ) (227 / 250 : ℝ) (2007 / 500 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (17 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (17 / 8 : ℝ) (227 / 250 : ℝ) (2007 / 500 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (17 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (103 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (17 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k9 : Kint (69 / 200) (19 / 8 : ℝ) (887 / 1000 : ℝ) (177 / 40 : ℝ) ≤ (73 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (19 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m9 : ∀ r : ℝ, (9 / 4 : ℝ) ≤ |r| → |r| < (5 / 2 : ℝ) → G r ≤ b * (8 / 625 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (19 / 8 : ℝ) (887 / 1000 : ℝ) (177 / 40 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (19 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (19 / 8 : ℝ) (887 / 1000 : ℝ) (177 / 40 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (19 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (8 / 625 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (19 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k10 : Kint (69 / 200) (21 / 8 : ℝ) (108 / 125 : ℝ) (4817 / 1000 : ℝ) ≤ (13 / 1250 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (21 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m10 : ∀ r : ℝ, (5 / 2 : ℝ) ≤ |r| → |r| < (11 / 4 : ℝ) → G r ≤ b * (81 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (21 / 8 : ℝ) (108 / 125 : ℝ) (4817 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (21 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (21 / 8 : ℝ) (108 / 125 : ℝ) (4817 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (21 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (81 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (21 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k11 : Kint (69 / 200) (23 / 8 : ℝ) (839 / 1000 : ℝ) (1297 / 250 : ℝ) ≤ (143 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (23 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m11 : ∀ r : ℝ, (11 / 4 : ℝ) ≤ |r| → |r| < (3 : ℝ) → G r ≤ b * (41 / 2000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (23 / 8 : ℝ) (839 / 1000 : ℝ) (1297 / 250 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (23 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (23 / 8 : ℝ) (839 / 1000 : ℝ) (1297 / 250 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (23 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (41 / 2000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (23 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k12 : Kint (69 / 200) (25 / 8 : ℝ) (203 / 250 : ℝ) (692 / 125 : ℝ) ≤ (193 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (25 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m12 : ∀ r : ℝ, (3 : ℝ) ≤ |r| → |r| < (13 / 4 : ℝ) → G r ≤ b * (13 / 500 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (25 / 8 : ℝ) (203 / 250 : ℝ) (692 / 125 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (25 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (25 / 8 : ℝ) (203 / 250 : ℝ) (692 / 125 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (25 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (13 / 500 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (25 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k13 : Kint (69 / 200) (27 / 8 : ℝ) (98 / 125 : ℝ) (293 / 50 : ℝ) ≤ (127 / 5000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (27 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m13 : ∀ r : ℝ, (13 / 4 : ℝ) ≤ |r| → |r| < (7 / 2 : ℝ) → G r ≤ b * (327 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (27 / 8 : ℝ) (98 / 125 : ℝ) (293 / 50 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (27 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (27 / 8 : ℝ) (98 / 125 : ℝ) (293 / 50 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (27 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (327 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (27 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k14 : Kint (69 / 200) (29 / 8 : ℝ) (377 / 500 : ℝ) (6159 / 1000 : ℝ) ≤ (327 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (29 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m14 : ∀ r : ℝ, (7 / 2 : ℝ) ≤ |r| → |r| < (15 / 4 : ℝ) → G r ≤ b * (407 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (29 / 8 : ℝ) (377 / 500 : ℝ) (6159 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (29 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (29 / 8 : ℝ) (377 / 500 : ℝ) (6159 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (29 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (407 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (29 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k15 : Kint (69 / 200) (31 / 8 : ℝ) (723 / 1000 : ℝ) (6431 / 1000 : ℝ) ≤ (413 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (31 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m15 : ∀ r : ℝ, (15 / 4 : ℝ) ≤ |r| → |r| < (4 : ℝ) → G r ≤ b * (251 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (31 / 8 : ℝ) (723 / 1000 : ℝ) (6431 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (31 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (31 / 8 : ℝ) (723 / 1000 : ℝ) (6431 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (31 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (251 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (31 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k16 : Kint (69 / 200) (33 / 8 : ℝ) (69 / 100 : ℝ) (267 / 40 : ℝ) ≤ (257 / 5000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (33 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m16 : ∀ r : ℝ, (4 : ℝ) ≤ |r| → |r| < (17 / 4 : ℝ) → G r ≤ b * (613 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (33 / 8 : ℝ) (69 / 100 : ℝ) (267 / 40 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (33 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (33 / 8 : ℝ) (69 / 100 : ℝ) (267 / 40 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (33 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (613 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (33 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k17 : Kint (69 / 200) (35 / 8 : ℝ) (657 / 1000 : ℝ) (6891 / 1000 : ℝ) ≤ (629 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (35 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m17 : ∀ r : ℝ, (17 / 4 : ℝ) ≤ |r| → |r| < (9 / 2 : ℝ) → G r ≤ b * (739 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (35 / 8 : ℝ) (657 / 1000 : ℝ) (6891 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (35 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (35 / 8 : ℝ) (657 / 1000 : ℝ) (6891 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (35 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (739 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (35 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k18 : Kint (69 / 200) (37 / 8 : ℝ) (311 / 500 : ℝ) (7077 / 1000 : ℝ) ≤ (759 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (37 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m18 : ∀ r : ℝ, (9 / 2 : ℝ) ≤ |r| → |r| < (19 / 4 : ℝ) → G r ≤ b * (441 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (37 / 8 : ℝ) (311 / 500 : ℝ) (7077 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (37 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (37 / 8 : ℝ) (311 / 500 : ℝ) (7077 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (37 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (441 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (37 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k19 : Kint (69 / 200) (39 / 8 : ℝ) (293 / 500 : ℝ) (3617 / 500 : ℝ) ≤ (113 / 1250 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (39 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m19 : ∀ r : ℝ, (19 / 4 : ℝ) ≤ |r| → |r| < (5 : ℝ) → G r ≤ b * (521 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (39 / 8 : ℝ) (293 / 500 : ℝ) (3617 / 500 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (39 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (39 / 8 : ℝ) (293 / 500 : ℝ) (3617 / 500 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (39 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (521 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (39 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k20 : Kint (69 / 200) (41 / 8 : ℝ) (11 / 20 : ℝ) (184 / 25 : ℝ) ≤ (133 / 1250 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (41 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m20 : ∀ r : ℝ, (5 : ℝ) ≤ |r| → |r| < (21 / 4 : ℝ) → G r ≤ b * (609 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (41 / 8 : ℝ) (11 / 20 : ℝ) (184 / 25 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (41 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (41 / 8 : ℝ) (11 / 20 : ℝ) (184 / 25 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (41 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (609 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (41 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k21 : Kint (69 / 200) (43 / 8 : ℝ) (513 / 1000 : ℝ) (932 / 125 : ℝ) ≤ (1239 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (43 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m21 : ∀ r : ℝ, (21 / 4 : ℝ) ≤ |r| → |r| < (11 / 2 : ℝ) → G r ≤ b * (141 / 1000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (43 / 8 : ℝ) (513 / 1000 : ℝ) (932 / 125 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (43 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (43 / 8 : ℝ) (513 / 1000 : ℝ) (932 / 125 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (43 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (141 / 1000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (43 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k22 : Kint (69 / 200) (45 / 8 : ℝ) (119 / 250 : ℝ) (7521 / 1000 : ℝ) ≤ (1429 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (45 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m22 : ∀ r : ℝ, (11 / 2 : ℝ) ≤ |r| → |r| < (23 / 4 : ℝ) → G r ≤ b * (1619 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (45 / 8 : ℝ) (119 / 250 : ℝ) (7521 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (45 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (45 / 8 : ℝ) (119 / 250 : ℝ) (7521 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (45 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1619 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (45 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k23 : Kint (69 / 200) (47 / 8 : ℝ) (439 / 1000 : ℝ) (1511 / 200 : ℝ) ≤ (102 / 625 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (47 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m23 : ∀ r : ℝ, (23 / 4 : ℝ) ≤ |r| → |r| < (6 : ℝ) → G r ≤ b * (1843 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (47 / 8 : ℝ) (439 / 1000 : ℝ) (1511 / 200 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (47 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (47 / 8 : ℝ) (439 / 1000 : ℝ) (1511 / 200 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (47 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1843 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (47 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k24 : Kint (69 / 200) (49 / 8 : ℝ) (401 / 1000 : ℝ) (7559 / 1000 : ℝ) ≤ (1847 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (49 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m24 : ∀ r : ℝ, (6 : ℝ) ≤ |r| → |r| < (25 / 4 : ℝ) → G r ≤ b * (2079 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (49 / 8 : ℝ) (401 / 1000 : ℝ) (7559 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (49 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (49 / 8 : ℝ) (401 / 1000 : ℝ) (7559 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (49 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (2079 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (49 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k25 : Kint (69 / 200) (51 / 8 : ℝ) (91 / 250 : ℝ) (7533 / 1000 : ℝ) ≤ (83 / 400 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (51 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m25 : ∀ r : ℝ, (25 / 4 : ℝ) ≤ |r| → |r| < (13 / 2 : ℝ) → G r ≤ b * (233 / 1000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (51 / 8 : ℝ) (91 / 250 : ℝ) (7533 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (51 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (51 / 8 : ℝ) (91 / 250 : ℝ) (7533 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (51 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (233 / 1000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (51 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k26 : Kint (69 / 200) (53 / 8 : ℝ) (163 / 500 : ℝ) (7477 / 1000 : ℝ) ≤ (289 / 1250 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (53 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m26 : ∀ r : ℝ, (13 / 2 : ℝ) ≤ |r| → |r| < (27 / 4 : ℝ) → G r ≤ b * (2591 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (53 / 8 : ℝ) (163 / 500 : ℝ) (7477 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (53 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (53 / 8 : ℝ) (163 / 500 : ℝ) (7477 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (53 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (2591 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (53 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k27 : Kint (69 / 200) (55 / 8 : ℝ) (29 / 100 : ℝ) (924 / 125 : ℝ) ≤ (2557 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (55 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m27 : ∀ r : ℝ, (27 / 4 : ℝ) ≤ |r| → |r| < (7 : ℝ) → G r ≤ b * (143 / 500 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (55 / 8 : ℝ) (29 / 100 : ℝ) (924 / 125 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (55 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (55 / 8 : ℝ) (29 / 100 : ℝ) (924 / 125 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (55 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (143 / 500 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (55 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k28 : Kint (69 / 200) (57 / 8 : ℝ) (253 / 1000 : ℝ) (3639 / 500 : ℝ) ≤ (2809 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (57 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m28 : ∀ r : ℝ, (7 : ℝ) ≤ |r| → |r| < (29 / 4 : ℝ) → G r ≤ b * (3137 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (57 / 8 : ℝ) (253 / 1000 : ℝ) (3639 / 500 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (57 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (57 / 8 : ℝ) (253 / 1000 : ℝ) (3639 / 500 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (57 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (3137 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (57 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k29 : Kint (69 / 200) (59 / 8 : ℝ) (217 / 1000 : ℝ) (3569 / 500 : ℝ) ≤ (1533 / 5000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (59 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m29 : ∀ r : ℝ, (29 / 4 : ℝ) ≤ |r| → |r| < (15 / 2 : ℝ) → G r ≤ b * (171 / 500 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (59 / 8 : ℝ) (217 / 1000 : ℝ) (3569 / 500 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (59 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (59 / 8 : ℝ) (217 / 1000 : ℝ) (3569 / 500 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (59 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (171 / 500 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (59 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k30 : Kint (69 / 200) (61 / 8 : ℝ) (91 / 500 : ℝ) (6971 / 1000 : ℝ) ≤ (1663 / 5000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (61 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m30 : ∀ r : ℝ, (15 / 2 : ℝ) ≤ |r| → |r| < (31 / 4 : ℝ) → G r ≤ b * (1853 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (61 / 8 : ℝ) (91 / 500 : ℝ) (6971 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (61 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (61 / 8 : ℝ) (91 / 500 : ℝ) (6971 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (61 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1853 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (61 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k31 : Kint (69 / 200) (63 / 8 : ℝ) (37 / 250 : ℝ) (6779 / 1000 : ℝ) ≤ (1793 / 5000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (63 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m31 : ∀ r : ℝ, (31 / 4 : ℝ) ≤ |r| → |r| < (8 : ℝ) → G r ≤ b * (499 / 1250 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (63 / 8 : ℝ) (37 / 250 : ℝ) (6779 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (63 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (63 / 8 : ℝ) (37 / 250 : ℝ) (6779 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (63 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (499 / 1250 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (63 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k32 : Kint (69 / 200) (65 / 8 : ℝ) (23 / 200 : ℝ) (6563 / 1000 : ℝ) ≤ (769 / 2000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (65 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m32 : ∀ r : ℝ, (8 : ℝ) ≤ |r| → |r| < (33 / 4 : ℝ) → G r ≤ b * (4277 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (65 / 8 : ℝ) (23 / 200 : ℝ) (6563 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (65 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (65 / 8 : ℝ) (23 / 200 : ℝ) (6563 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (65 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (4277 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (65 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k33 : Kint (69 / 200) (67 / 8 : ℝ) (83 / 1000 : ℝ) (253 / 40 : ℝ) ≤ (4101 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (67 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m33 : ∀ r : ℝ, (33 / 4 : ℝ) ≤ |r| → |r| < (17 / 2 : ℝ) → G r ≤ b * (4559 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (67 / 8 : ℝ) (83 / 1000 : ℝ) (253 / 40 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (67 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (67 / 8 : ℝ) (83 / 1000 : ℝ) (253 / 40 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (67 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (4559 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (67 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k34 : Kint (69 / 200) (69 / 8 : ℝ) (13 / 250 : ℝ) (3033 / 500 : ℝ) ≤ (4351 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (69 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m34 : ∀ r : ℝ, (17 / 2 : ℝ) ≤ |r| → |r| < (35 / 4 : ℝ) → G r ≤ b * (2417 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (69 / 8 : ℝ) (13 / 250 : ℝ) (3033 / 500 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (69 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (69 / 8 : ℝ) (13 / 250 : ℝ) (3033 / 500 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (69 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (2417 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (69 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k35 : Kint (69 / 200) (71 / 8 : ℝ) (23 / 1000 : ℝ) (5787 / 1000 : ℝ) ≤ (4593 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (71 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m35 : ∀ r : ℝ, (35 / 4 : ℝ) ≤ |r| → |r| < (9 : ℝ) → G r ≤ b * (51 / 100 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (71 / 8 : ℝ) (23 / 1000 : ℝ) (5787 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (71 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (71 / 8 : ℝ) (23 / 1000 : ℝ) (5787 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (71 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (51 / 100 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (71 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k36 : Kint (69 / 200) (73 / 8 : ℝ) (-1 / 200 : ℝ) (5491 / 1000 : ℝ) ≤ (4827 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (73 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m36 : ∀ r : ℝ, (9 : ℝ) ≤ |r| → |r| < (37 / 4 : ℝ) → G r ≤ b * (5357 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (73 / 8 : ℝ) (-1 / 200 : ℝ) (5491 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (73 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (73 / 8 : ℝ) (-1 / 200 : ℝ) (5491 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (73 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (5357 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (73 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k37 : Kint (69 / 200) (75 / 8 : ℝ) (-4 / 125 : ℝ) (2589 / 500 : ℝ) ≤ (5049 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (75 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m37 : ∀ r : ℝ, (37 / 4 : ℝ) ≤ |r| → |r| < (19 / 2 : ℝ) → G r ≤ b * (5601 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (75 / 8 : ℝ) (-4 / 125 : ℝ) (2589 / 500 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (75 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (75 / 8 : ℝ) (-4 / 125 : ℝ) (2589 / 500 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (75 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (5601 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (75 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k38 : Kint (69 / 200) (77 / 8 : ℝ) (-7 / 125 : ℝ) (1213 / 250 : ℝ) ≤ (263 / 500 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (77 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m38 : ∀ r : ℝ, (19 / 2 : ℝ) ≤ |r| → |r| < (39 / 4 : ℝ) → G r ≤ b * (2917 / 5000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (77 / 8 : ℝ) (-7 / 125 : ℝ) (1213 / 250 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (77 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (77 / 8 : ℝ) (-7 / 125 : ℝ) (1213 / 250 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (77 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (2917 / 5000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (77 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k39 : Kint (69 / 200) (79 / 8 : ℝ) (-2 / 25 : ℝ) (4513 / 1000 : ℝ) ≤ (341 / 625 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (79 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m39 : ∀ r : ℝ, (39 / 4 : ℝ) ≤ |r| → |r| < (10 : ℝ) → G r ≤ b * (6049 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (79 / 8 : ℝ) (-2 / 25 : ℝ) (4513 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (79 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (79 / 8 : ℝ) (-2 / 25 : ℝ) (4513 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (79 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (6049 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (79 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k40 : Kint (69 / 200) (81 / 8 : ℝ) (-101 / 1000 : ℝ) (1041 / 250 : ℝ) ≤ (5637 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (81 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m40 : ∀ r : ℝ, (10 : ℝ) ≤ |r| → |r| < (41 / 4 : ℝ) → G r ≤ b * (781 / 1250 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (81 / 8 : ℝ) (-101 / 1000 : ℝ) (1041 / 250 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (81 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (81 / 8 : ℝ) (-101 / 1000 : ℝ) (1041 / 250 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (81 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (781 / 1250 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (81 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have k41 : Kint (69 / 200) (83 / 8 : ℝ) (-121 / 1000 : ℝ) (3807 / 1000 : ℝ) ≤ (5803 / 10000 : ℝ) := by
    rw [kint_closed _ _ _ hh.le]
    have ht := trig_cert (θ := (83 / 8 : ℝ) * (69 / 200)) (by norm_num [abs_le])
    exact kint_bound hh.le ht.2 ht.1 hch hsh hSh (by norm_num [Ts, Tc, Ch8, Sh8])
  have m41 : ∀ r : ℝ, (41 / 4 : ℝ) ≤ |r| → |r| < (21 / 2 : ℝ) → G r ≤ b * (6431 / 10000 : ℝ) := by
    intro r h1 h2
    have hg := G_band hf hh hfs (83 / 8 : ℝ) (-121 / 1000 : ℝ) (3807 / 1000 : ℝ) (ε := 1 / 10) (by norm_num) r
    have hd : (|r| - (83 / 8 : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hm : (1 + 1 / 10) * Kint (69 / 200) (83 / 8 : ℝ) (-121 / 1000 : ℝ) (3807 / 1000 : ℝ) + (1 + 1 / (1 / 10)) * (|r| - (83 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (6431 / 10000 : ℝ) := by
      have : (1 + 1 / (1 / 10 : ℝ)) * (|r| - (83 / 8 : ℝ)) ^ 2 * (2 * (69 / 200) ^ 3 / 3) ≤ (1 + 1 / (1 / 10 : ℝ)) * (1 / 8) ^ 2 * (2 * (69 / 200) ^ 3 / 3) := by gcongr
      norm_num at this ⊢; linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hm hb0)
  have B1 : ∫ r in Ioo (-(1 / 4 : ℝ)) (1 / 4 : ℝ), G r ≤ b * (13 / 5000 : ℝ) := by
    have := int_annulus' hG (R0 := (0 : ℝ)) (R := (1 / 4 : ℝ)) (M := b * (13 / 2500 : ℝ)) (by norm_num) (by norm_num) m0
    simp only [neg_zero, Set.Ioo_self, Measure.restrict_empty, integral_zero_measure] at this
    have hb' := hb0
    linarith only [this, hb']
  have B2 : ∫ r in Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ), G r ≤ b * (21 / 4000 : ℝ) := by
    have := int_annulus' hG (R0 := (1 / 4 : ℝ)) (R := (1 / 2 : ℝ)) (M := b * (53 / 10000 : ℝ)) (by norm_num) (by norm_num) m1
    have hb' := hb0
    linarith only [B1, this, hb']
  have B3 : ∫ r in Ioo (-(3 / 4 : ℝ)) (3 / 4 : ℝ), G r ≤ b * (79 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (1 / 2 : ℝ)) (R := (3 / 4 : ℝ)) (M := b * (53 / 10000 : ℝ)) (by norm_num) (by norm_num) m2
    have hb' := hb0
    linarith only [B2, this, hb']
  have B4 : ∫ r in Ioo (-(1 : ℝ)) (1 : ℝ), G r ≤ b * (213 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (3 / 4 : ℝ)) (R := (1 : ℝ)) (M := b * (11 / 2000 : ℝ)) (by norm_num) (by norm_num) m3
    have hb' := hb0
    linarith only [B3, this, hb']
  have B5 : ∫ r in Ioo (-(5 / 4 : ℝ)) (5 / 4 : ℝ), G r ≤ b * (27 / 2000 : ℝ) := by
    have := int_annulus' hG (R0 := (1 : ℝ)) (R := (5 / 4 : ℝ)) (M := b * (57 / 10000 : ℝ)) (by norm_num) (by norm_num) m4
    have hb' := hb0
    linarith only [B4, this, hb']
  have B6 : ∫ r in Ioo (-(3 / 2 : ℝ)) (3 / 2 : ℝ), G r ≤ b * (333 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (5 / 4 : ℝ)) (R := (3 / 2 : ℝ)) (M := b * (63 / 10000 : ℝ)) (by norm_num) (by norm_num) m5
    have hb' := hb0
    linarith only [B5, this, hb']
  have B7 : ∫ r in Ioo (-(7 / 4 : ℝ)) (7 / 4 : ℝ), G r ≤ b * (101 / 5000 : ℝ) := by
    have := int_annulus' hG (R0 := (3 / 2 : ℝ)) (R := (7 / 4 : ℝ)) (M := b * (71 / 10000 : ℝ)) (by norm_num) (by norm_num) m6
    have hb' := hb0
    linarith only [B6, this, hb']
  have B8 : ∫ r in Ioo (-(2 : ℝ)) (2 : ℝ), G r ≤ b * (61 / 2500 : ℝ) := by
    have := int_annulus' hG (R0 := (7 / 4 : ℝ)) (R := (2 : ℝ)) (M := b * (21 / 2500 : ℝ)) (by norm_num) (by norm_num) m7
    have hb' := hb0
    linarith only [B7, this, hb']
  have B9 : ∫ r in Ioo (-(9 / 4 : ℝ)) (9 / 4 : ℝ), G r ≤ b * (591 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (2 : ℝ)) (R := (9 / 4 : ℝ)) (M := b * (103 / 10000 : ℝ)) (by norm_num) (by norm_num) m8
    have hb' := hb0
    linarith only [B8, this, hb']
  have B10 : ∫ r in Ioo (-(5 / 2 : ℝ)) (5 / 2 : ℝ), G r ≤ b * (719 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (9 / 4 : ℝ)) (R := (5 / 2 : ℝ)) (M := b * (8 / 625 : ℝ)) (by norm_num) (by norm_num) m9
    have hb' := hb0
    linarith only [B9, this, hb']
  have B11 : ∫ r in Ioo (-(11 / 4 : ℝ)) (11 / 4 : ℝ), G r ≤ b * (881 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (5 / 2 : ℝ)) (R := (11 / 4 : ℝ)) (M := b * (81 / 5000 : ℝ)) (by norm_num) (by norm_num) m10
    have hb' := hb0
    linarith only [B10, this, hb']
  have B12 : ∫ r in Ioo (-(3 : ℝ)) (3 : ℝ), G r ≤ b * (543 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (11 / 4 : ℝ)) (R := (3 : ℝ)) (M := b * (41 / 2000 : ℝ)) (by norm_num) (by norm_num) m11
    have hb' := hb0
    linarith only [B11, this, hb']
  have B13 : ∫ r in Ioo (-(13 / 4 : ℝ)) (13 / 4 : ℝ), G r ≤ b * (673 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (3 : ℝ)) (R := (13 / 4 : ℝ)) (M := b * (13 / 500 : ℝ)) (by norm_num) (by norm_num) m12
    have hb' := hb0
    linarith only [B12, this, hb']
  have B14 : ∫ r in Ioo (-(7 / 2 : ℝ)) (7 / 2 : ℝ), G r ≤ b * (1673 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (13 / 4 : ℝ)) (R := (7 / 2 : ℝ)) (M := b * (327 / 10000 : ℝ)) (by norm_num) (by norm_num) m13
    have hb' := hb0
    linarith only [B13, this, hb']
  have B15 : ∫ r in Ioo (-(15 / 4 : ℝ)) (15 / 4 : ℝ), G r ≤ b * (13 / 125 : ℝ) := by
    have := int_annulus' hG (R0 := (7 / 2 : ℝ)) (R := (15 / 4 : ℝ)) (M := b * (407 / 10000 : ℝ)) (by norm_num) (by norm_num) m14
    have hb' := hb0
    linarith only [B14, this, hb']
  have B16 : ∫ r in Ioo (-(4 : ℝ)) (4 : ℝ), G r ≤ b * (1291 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (15 / 4 : ℝ)) (R := (4 : ℝ)) (M := b * (251 / 5000 : ℝ)) (by norm_num) (by norm_num) m15
    have hb' := hb0
    linarith only [B15, this, hb']
  have B17 : ∫ r in Ioo (-(17 / 4 : ℝ)) (17 / 4 : ℝ), G r ≤ b * (639 / 4000 : ℝ) := by
    have := int_annulus' hG (R0 := (4 : ℝ)) (R := (17 / 4 : ℝ)) (M := b * (613 / 10000 : ℝ)) (by norm_num) (by norm_num) m16
    have hb' := hb0
    linarith only [B16, this, hb']
  have B18 : ∫ r in Ioo (-(9 / 2 : ℝ)) (9 / 2 : ℝ), G r ≤ b * (1967 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (17 / 4 : ℝ)) (R := (9 / 2 : ℝ)) (M := b * (739 / 10000 : ℝ)) (by norm_num) (by norm_num) m17
    have hb' := hb0
    linarith only [B17, this, hb']
  have B19 : ∫ r in Ioo (-(19 / 4 : ℝ)) (19 / 4 : ℝ), G r ≤ b * (301 / 1250 : ℝ) := by
    have := int_annulus' hG (R0 := (9 / 2 : ℝ)) (R := (19 / 4 : ℝ)) (M := b * (441 / 5000 : ℝ)) (by norm_num) (by norm_num) m18
    have hb' := hb0
    linarith only [B18, this, hb']
  have B20 : ∫ r in Ioo (-(5 : ℝ)) (5 : ℝ), G r ≤ b * (2929 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (19 / 4 : ℝ)) (R := (5 : ℝ)) (M := b * (521 / 5000 : ℝ)) (by norm_num) (by norm_num) m19
    have hb' := hb0
    linarith only [B19, this, hb']
  have B21 : ∫ r in Ioo (-(21 / 4 : ℝ)) (21 / 4 : ℝ), G r ≤ b * (1769 / 5000 : ℝ) := by
    have := int_annulus' hG (R0 := (5 : ℝ)) (R := (21 / 4 : ℝ)) (M := b * (609 / 5000 : ℝ)) (by norm_num) (by norm_num) m20
    have hb' := hb0
    linarith only [B20, this, hb']
  have B22 : ∫ r in Ioo (-(11 / 2 : ℝ)) (11 / 2 : ℝ), G r ≤ b * (4243 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (21 / 4 : ℝ)) (R := (11 / 2 : ℝ)) (M := b * (141 / 1000 : ℝ)) (by norm_num) (by norm_num) m21
    have hb' := hb0
    linarith only [B21, this, hb']
  have B23 : ∫ r in Ioo (-(23 / 4 : ℝ)) (23 / 4 : ℝ), G r ≤ b * (2021 / 4000 : ℝ) := by
    have := int_annulus' hG (R0 := (11 / 2 : ℝ)) (R := (23 / 4 : ℝ)) (M := b * (1619 / 10000 : ℝ)) (by norm_num) (by norm_num) m22
    have hb' := hb0
    linarith only [B22, this, hb']
  have B24 : ∫ r in Ioo (-(6 : ℝ)) (6 : ℝ), G r ≤ b * (2987 / 5000 : ℝ) := by
    have := int_annulus' hG (R0 := (23 / 4 : ℝ)) (R := (6 : ℝ)) (M := b * (1843 / 10000 : ℝ)) (by norm_num) (by norm_num) m23
    have hb' := hb0
    linarith only [B23, this, hb']
  have B25 : ∫ r in Ioo (-(25 / 4 : ℝ)) (25 / 4 : ℝ), G r ≤ b * (14027 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (6 : ℝ)) (R := (25 / 4 : ℝ)) (M := b * (2079 / 10000 : ℝ)) (by norm_num) (by norm_num) m24
    have hb' := hb0
    linarith only [B24, this, hb']
  have B26 : ∫ r in Ioo (-(13 / 2 : ℝ)) (13 / 2 : ℝ), G r ≤ b * (16357 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (25 / 4 : ℝ)) (R := (13 / 2 : ℝ)) (M := b * (233 / 1000 : ℝ)) (by norm_num) (by norm_num) m25
    have hb' := hb0
    linarith only [B25, this, hb']
  have B27 : ∫ r in Ioo (-(27 / 4 : ℝ)) (27 / 4 : ℝ), G r ≤ b * (4737 / 5000 : ℝ) := by
    have := int_annulus' hG (R0 := (13 / 2 : ℝ)) (R := (27 / 4 : ℝ)) (M := b * (2591 / 10000 : ℝ)) (by norm_num) (by norm_num) m26
    have hb' := hb0
    linarith only [B26, this, hb']
  have B28 : ∫ r in Ioo (-(7 : ℝ)) (7 : ℝ), G r ≤ b * (1363 / 1250 : ℝ) := by
    have := int_annulus' hG (R0 := (27 / 4 : ℝ)) (R := (7 : ℝ)) (M := b * (143 / 500 : ℝ)) (by norm_num) (by norm_num) m27
    have hb' := hb0
    linarith only [B27, this, hb']
  have B29 : ∫ r in Ioo (-(29 / 4 : ℝ)) (29 / 4 : ℝ), G r ≤ b * (4989 / 4000 : ℝ) := by
    have := int_annulus' hG (R0 := (7 : ℝ)) (R := (29 / 4 : ℝ)) (M := b * (3137 / 10000 : ℝ)) (by norm_num) (by norm_num) m28
    have hb' := hb0
    linarith only [B28, this, hb']
  have B30 : ∫ r in Ioo (-(15 / 2 : ℝ)) (15 / 2 : ℝ), G r ≤ b * (5673 / 4000 : ℝ) := by
    have := int_annulus' hG (R0 := (29 / 4 : ℝ)) (R := (15 / 2 : ℝ)) (M := b * (171 / 500 : ℝ)) (by norm_num) (by norm_num) m29
    have hb' := hb0
    linarith only [B29, this, hb']
  have B31 : ∫ r in Ioo (-(31 / 4 : ℝ)) (31 / 4 : ℝ), G r ≤ b * (32071 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (15 / 2 : ℝ)) (R := (31 / 4 : ℝ)) (M := b * (1853 / 5000 : ℝ)) (by norm_num) (by norm_num) m30
    have hb' := hb0
    linarith only [B30, this, hb']
  have B32 : ∫ r in Ioo (-(8 : ℝ)) (8 : ℝ), G r ≤ b * (36063 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (31 / 4 : ℝ)) (R := (8 : ℝ)) (M := b * (499 / 1250 : ℝ)) (by norm_num) (by norm_num) m31
    have hb' := hb0
    linarith only [B31, this, hb']
  have B33 : ∫ r in Ioo (-(33 / 4 : ℝ)) (33 / 4 : ℝ), G r ≤ b * (2017 / 1000 : ℝ) := by
    have := int_annulus' hG (R0 := (8 : ℝ)) (R := (33 / 4 : ℝ)) (M := b * (4277 / 10000 : ℝ)) (by norm_num) (by norm_num) m32
    have hb' := hb0
    linarith only [B32, this, hb']
  have B34 : ∫ r in Ioo (-(17 / 2 : ℝ)) (17 / 2 : ℝ), G r ≤ b * (44899 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (33 / 4 : ℝ)) (R := (17 / 2 : ℝ)) (M := b * (4559 / 10000 : ℝ)) (by norm_num) (by norm_num) m33
    have hb' := hb0
    linarith only [B33, this, hb']
  have B35 : ∫ r in Ioo (-(35 / 4 : ℝ)) (35 / 4 : ℝ), G r ≤ b * (49733 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (17 / 2 : ℝ)) (R := (35 / 4 : ℝ)) (M := b * (2417 / 5000 : ℝ)) (by norm_num) (by norm_num) m34
    have hb' := hb0
    linarith only [B34, this, hb']
  have B36 : ∫ r in Ioo (-(9 : ℝ)) (9 : ℝ), G r ≤ b * (54833 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (35 / 4 : ℝ)) (R := (9 : ℝ)) (M := b * (51 / 100 : ℝ)) (by norm_num) (by norm_num) m35
    have hb' := hb0
    linarith only [B35, this, hb']
  have B37 : ∫ r in Ioo (-(37 / 4 : ℝ)) (37 / 4 : ℝ), G r ≤ b * (6019 / 2000 : ℝ) := by
    have := int_annulus' hG (R0 := (9 : ℝ)) (R := (37 / 4 : ℝ)) (M := b * (5357 / 10000 : ℝ)) (by norm_num) (by norm_num) m36
    have hb' := hb0
    linarith only [B36, this, hb']
  have B38 : ∫ r in Ioo (-(19 / 2 : ℝ)) (19 / 2 : ℝ), G r ≤ b * (65791 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (37 / 4 : ℝ)) (R := (19 / 2 : ℝ)) (M := b * (5601 / 10000 : ℝ)) (by norm_num) (by norm_num) m37
    have hb' := hb0
    linarith only [B37, this, hb']
  have B39 : ∫ r in Ioo (-(39 / 4 : ℝ)) (39 / 4 : ℝ), G r ≤ b * (573 / 160 : ℝ) := by
    have := int_annulus' hG (R0 := (19 / 2 : ℝ)) (R := (39 / 4 : ℝ)) (M := b * (2917 / 5000 : ℝ)) (by norm_num) (by norm_num) m38
    have hb' := hb0
    linarith only [B38, this, hb']
  have B40 : ∫ r in Ioo (-(10 : ℝ)) (10 : ℝ), G r ≤ b * (38837 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (39 / 4 : ℝ)) (R := (10 : ℝ)) (M := b * (6049 / 10000 : ℝ)) (by norm_num) (by norm_num) m39
    have hb' := hb0
    linarith only [B39, this, hb']
  have B41 : ∫ r in Ioo (-(41 / 4 : ℝ)) (41 / 4 : ℝ), G r ≤ b * (41961 / 10000 : ℝ) := by
    have := int_annulus' hG (R0 := (10 : ℝ)) (R := (41 / 4 : ℝ)) (M := b * (781 / 1250 : ℝ)) (by norm_num) (by norm_num) m40
    have hb' := hb0
    linarith only [B40, this, hb']
  have B42 : ∫ r in Ioo (-(21 / 2 : ℝ)) (21 / 2 : ℝ), G r ≤ b * (90353 / 20000 : ℝ) := by
    have := int_annulus' hG (R0 := (41 / 4 : ℝ)) (R := (21 / 2 : ℝ)) (M := b * (6431 / 10000 : ℝ)) (by norm_num) (by norm_num) m41
    have hb' := hb0
    linarith only [B41, this, hb']
  have hi : ∀ R : ℝ, Integrable (fun r => (Ioo (-R) R).indicator G r) :=
    fun R => hG.indicator measurableSet_Ioo
  set H : ℝ → ℝ := fun r => (1 / 25 : ℝ) * (Ioo (-(21 / 2 : ℝ)) (21 / 2 : ℝ)).indicator G r + (1 / 25 : ℝ) * (Ioo (-(41 / 4 : ℝ)) (41 / 4 : ℝ)).indicator G r + (1 / 25 : ℝ) * (Ioo (-(10 : ℝ)) (10 : ℝ)).indicator G r + (3 / 100 : ℝ) * (Ioo (-(39 / 4 : ℝ)) (39 / 4 : ℝ)).indicator G r + (3 / 100 : ℝ) * (Ioo (-(19 / 2 : ℝ)) (19 / 2 : ℝ)).indicator G r + (3 / 100 : ℝ) * (Ioo (-(37 / 4 : ℝ)) (37 / 4 : ℝ)).indicator G r + (3 / 100 : ℝ) * (Ioo (-(9 : ℝ)) (9 : ℝ)).indicator G r + (3 / 100 : ℝ) * (Ioo (-(35 / 4 : ℝ)) (35 / 4 : ℝ)).indicator G r + (1 / 25 : ℝ) * (Ioo (-(17 / 2 : ℝ)) (17 / 2 : ℝ)).indicator G r + (1 / 25 : ℝ) * (Ioo (-(33 / 4 : ℝ)) (33 / 4 : ℝ)).indicator G r + (1 / 20 : ℝ) * (Ioo (-(8 : ℝ)) (8 : ℝ)).indicator G r + (1 / 20 : ℝ) * (Ioo (-(31 / 4 : ℝ)) (31 / 4 : ℝ)).indicator G r + (1 / 20 : ℝ) * (Ioo (-(15 / 2 : ℝ)) (15 / 2 : ℝ)).indicator G r + (3 / 50 : ℝ) * (Ioo (-(29 / 4 : ℝ)) (29 / 4 : ℝ)).indicator G r + (7 / 100 : ℝ) * (Ioo (-(7 : ℝ)) (7 : ℝ)).indicator G r + (1 / 20 : ℝ) * (Ioo (-(27 / 4 : ℝ)) (27 / 4 : ℝ)).indicator G r + (1 / 20 : ℝ) * (Ioo (-(13 / 2 : ℝ)) (13 / 2 : ℝ)).indicator G r + (3 / 50 : ℝ) * (Ioo (-(25 / 4 : ℝ)) (25 / 4 : ℝ)).indicator G r + (7 / 100 : ℝ) * (Ioo (-(6 : ℝ)) (6 : ℝ)).indicator G r + (2 / 25 : ℝ) * (Ioo (-(23 / 4 : ℝ)) (23 / 4 : ℝ)).indicator G r + (9 / 100 : ℝ) * (Ioo (-(11 / 2 : ℝ)) (11 / 2 : ℝ)).indicator G r + (11 / 100 : ℝ) * (Ioo (-(21 / 4 : ℝ)) (21 / 4 : ℝ)).indicator G r + (3 / 25 : ℝ) * (Ioo (-(5 : ℝ)) (5 : ℝ)).indicator G r + (1 / 10 : ℝ) * (Ioo (-(19 / 4 : ℝ)) (19 / 4 : ℝ)).indicator G r + (3 / 25 : ℝ) * (Ioo (-(9 / 2 : ℝ)) (9 / 2 : ℝ)).indicator G r + (7 / 50 : ℝ) * (Ioo (-(17 / 4 : ℝ)) (17 / 4 : ℝ)).indicator G r + (9 / 50 : ℝ) * (Ioo (-(4 : ℝ)) (4 : ℝ)).indicator G r + (21 / 100 : ℝ) * (Ioo (-(15 / 4 : ℝ)) (15 / 4 : ℝ)).indicator G r + (6 / 25 : ℝ) * (Ioo (-(7 / 2 : ℝ)) (7 / 2 : ℝ)).indicator G r + (27 / 100 : ℝ) * (Ioo (-(13 / 4 : ℝ)) (13 / 4 : ℝ)).indicator G r + (17 / 50 : ℝ) * (Ioo (-(3 : ℝ)) (3 : ℝ)).indicator G r + (9 / 20 : ℝ) * (Ioo (-(11 / 4 : ℝ)) (11 / 4 : ℝ)).indicator G r + (29 / 50 : ℝ) * (Ioo (-(5 / 2 : ℝ)) (5 / 2 : ℝ)).indicator G r + (37 / 50 : ℝ) * (Ioo (-(9 / 4 : ℝ)) (9 / 4 : ℝ)).indicator G r + (2 * Real.pi - (106 / 25 : ℝ)) * (Ioo (-(2 : ℝ)) (2 : ℝ)).indicator G r with hH
  have hHi : Integrable H := ((((((((((((((((((((((((((((((((((((hi (21 / 2 : ℝ)).const_mul _).add ((hi (41 / 4 : ℝ)).const_mul _)).add ((hi (10 : ℝ)).const_mul _)).add ((hi (39 / 4 : ℝ)).const_mul _)).add ((hi (19 / 2 : ℝ)).const_mul _)).add ((hi (37 / 4 : ℝ)).const_mul _)).add ((hi (9 : ℝ)).const_mul _)).add ((hi (35 / 4 : ℝ)).const_mul _)).add ((hi (17 / 2 : ℝ)).const_mul _)).add ((hi (33 / 4 : ℝ)).const_mul _)).add ((hi (8 : ℝ)).const_mul _)).add ((hi (31 / 4 : ℝ)).const_mul _)).add ((hi (15 / 2 : ℝ)).const_mul _)).add ((hi (29 / 4 : ℝ)).const_mul _)).add ((hi (7 : ℝ)).const_mul _)).add ((hi (27 / 4 : ℝ)).const_mul _)).add ((hi (13 / 2 : ℝ)).const_mul _)).add ((hi (25 / 4 : ℝ)).const_mul _)).add ((hi (6 : ℝ)).const_mul _)).add ((hi (23 / 4 : ℝ)).const_mul _)).add ((hi (11 / 2 : ℝ)).const_mul _)).add ((hi (21 / 4 : ℝ)).const_mul _)).add ((hi (5 : ℝ)).const_mul _)).add ((hi (19 / 4 : ℝ)).const_mul _)).add ((hi (9 / 2 : ℝ)).const_mul _)).add ((hi (17 / 4 : ℝ)).const_mul _)).add ((hi (4 : ℝ)).const_mul _)).add ((hi (15 / 4 : ℝ)).const_mul _)).add ((hi (7 / 2 : ℝ)).const_mul _)).add ((hi (13 / 4 : ℝ)).const_mul _)).add ((hi (3 : ℝ)).const_mul _)).add ((hi (11 / 4 : ℝ)).const_mul _)).add ((hi (5 / 2 : ℝ)).const_mul _)).add ((hi (9 / 4 : ℝ)).const_mul _)).add ((hi (2 : ℝ)).const_mul _))
  have hmono : ∫ r, ((39 / 100 : ℝ) * G r - H r) ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono ((hG.const_mul _).sub hHi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    have hs := mul_le_mul_of_nonneg_left (slowing_step12 r) hG0
    simp only [hH, ind_eq]
    nlinarith
  have hHint : ∫ r, H r = (1 / 25 : ℝ) * (∫ r in Ioo (-(21 / 2 : ℝ)) (21 / 2 : ℝ), G r) + (1 / 25 : ℝ) * (∫ r in Ioo (-(41 / 4 : ℝ)) (41 / 4 : ℝ), G r) + (1 / 25 : ℝ) * (∫ r in Ioo (-(10 : ℝ)) (10 : ℝ), G r) + (3 / 100 : ℝ) * (∫ r in Ioo (-(39 / 4 : ℝ)) (39 / 4 : ℝ), G r) + (3 / 100 : ℝ) * (∫ r in Ioo (-(19 / 2 : ℝ)) (19 / 2 : ℝ), G r) + (3 / 100 : ℝ) * (∫ r in Ioo (-(37 / 4 : ℝ)) (37 / 4 : ℝ), G r) + (3 / 100 : ℝ) * (∫ r in Ioo (-(9 : ℝ)) (9 : ℝ), G r) + (3 / 100 : ℝ) * (∫ r in Ioo (-(35 / 4 : ℝ)) (35 / 4 : ℝ), G r) + (1 / 25 : ℝ) * (∫ r in Ioo (-(17 / 2 : ℝ)) (17 / 2 : ℝ), G r) + (1 / 25 : ℝ) * (∫ r in Ioo (-(33 / 4 : ℝ)) (33 / 4 : ℝ), G r) + (1 / 20 : ℝ) * (∫ r in Ioo (-(8 : ℝ)) (8 : ℝ), G r) + (1 / 20 : ℝ) * (∫ r in Ioo (-(31 / 4 : ℝ)) (31 / 4 : ℝ), G r) + (1 / 20 : ℝ) * (∫ r in Ioo (-(15 / 2 : ℝ)) (15 / 2 : ℝ), G r) + (3 / 50 : ℝ) * (∫ r in Ioo (-(29 / 4 : ℝ)) (29 / 4 : ℝ), G r) + (7 / 100 : ℝ) * (∫ r in Ioo (-(7 : ℝ)) (7 : ℝ), G r) + (1 / 20 : ℝ) * (∫ r in Ioo (-(27 / 4 : ℝ)) (27 / 4 : ℝ), G r) + (1 / 20 : ℝ) * (∫ r in Ioo (-(13 / 2 : ℝ)) (13 / 2 : ℝ), G r) + (3 / 50 : ℝ) * (∫ r in Ioo (-(25 / 4 : ℝ)) (25 / 4 : ℝ), G r) + (7 / 100 : ℝ) * (∫ r in Ioo (-(6 : ℝ)) (6 : ℝ), G r) + (2 / 25 : ℝ) * (∫ r in Ioo (-(23 / 4 : ℝ)) (23 / 4 : ℝ), G r) + (9 / 100 : ℝ) * (∫ r in Ioo (-(11 / 2 : ℝ)) (11 / 2 : ℝ), G r) + (11 / 100 : ℝ) * (∫ r in Ioo (-(21 / 4 : ℝ)) (21 / 4 : ℝ), G r) + (3 / 25 : ℝ) * (∫ r in Ioo (-(5 : ℝ)) (5 : ℝ), G r) + (1 / 10 : ℝ) * (∫ r in Ioo (-(19 / 4 : ℝ)) (19 / 4 : ℝ), G r) + (3 / 25 : ℝ) * (∫ r in Ioo (-(9 / 2 : ℝ)) (9 / 2 : ℝ), G r) + (7 / 50 : ℝ) * (∫ r in Ioo (-(17 / 4 : ℝ)) (17 / 4 : ℝ), G r) + (9 / 50 : ℝ) * (∫ r in Ioo (-(4 : ℝ)) (4 : ℝ), G r) + (21 / 100 : ℝ) * (∫ r in Ioo (-(15 / 4 : ℝ)) (15 / 4 : ℝ), G r) + (6 / 25 : ℝ) * (∫ r in Ioo (-(7 / 2 : ℝ)) (7 / 2 : ℝ), G r) + (27 / 100 : ℝ) * (∫ r in Ioo (-(13 / 4 : ℝ)) (13 / 4 : ℝ), G r) + (17 / 50 : ℝ) * (∫ r in Ioo (-(3 : ℝ)) (3 : ℝ), G r) + (9 / 20 : ℝ) * (∫ r in Ioo (-(11 / 4 : ℝ)) (11 / 4 : ℝ), G r) + (29 / 50 : ℝ) * (∫ r in Ioo (-(5 / 2 : ℝ)) (5 / 2 : ℝ), G r) + (37 / 50 : ℝ) * (∫ r in Ioo (-(9 / 4 : ℝ)) (9 / 4 : ℝ), G r) + (2 * Real.pi - (106 / 25 : ℝ)) * (∫ r in Ioo (-(2 : ℝ)) (2 : ℝ), G r) := by
    simp only [hH]
    repeat rw [integral_add]
    all_goals first
      | simp only [integral_const_mul, integral_indicator measurableSet_Ioo]
      | (apply Integrable.const_mul; exact hi _)
      | (repeat apply Integrable.add) <;> (apply Integrable.const_mul; exact hi _)
  rw [integral_sub (hG.const_mul _) hHi, integral_const_mul, hPl, hHint] at hmono
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hc2 : 0 ≤ 2 * Real.pi - (106 / 25 : ℝ) := by linarith
  have n42 := mul_le_mul_of_nonneg_left B42 (show (0 : ℝ) ≤ (1 / 25 : ℝ) by norm_num)
  have n41 := mul_le_mul_of_nonneg_left B41 (show (0 : ℝ) ≤ (1 / 25 : ℝ) by norm_num)
  have n40 := mul_le_mul_of_nonneg_left B40 (show (0 : ℝ) ≤ (1 / 25 : ℝ) by norm_num)
  have n39 := mul_le_mul_of_nonneg_left B39 (show (0 : ℝ) ≤ (3 / 100 : ℝ) by norm_num)
  have n38 := mul_le_mul_of_nonneg_left B38 (show (0 : ℝ) ≤ (3 / 100 : ℝ) by norm_num)
  have n37 := mul_le_mul_of_nonneg_left B37 (show (0 : ℝ) ≤ (3 / 100 : ℝ) by norm_num)
  have n36 := mul_le_mul_of_nonneg_left B36 (show (0 : ℝ) ≤ (3 / 100 : ℝ) by norm_num)
  have n35 := mul_le_mul_of_nonneg_left B35 (show (0 : ℝ) ≤ (3 / 100 : ℝ) by norm_num)
  have n34 := mul_le_mul_of_nonneg_left B34 (show (0 : ℝ) ≤ (1 / 25 : ℝ) by norm_num)
  have n33 := mul_le_mul_of_nonneg_left B33 (show (0 : ℝ) ≤ (1 / 25 : ℝ) by norm_num)
  have n32 := mul_le_mul_of_nonneg_left B32 (show (0 : ℝ) ≤ (1 / 20 : ℝ) by norm_num)
  have n31 := mul_le_mul_of_nonneg_left B31 (show (0 : ℝ) ≤ (1 / 20 : ℝ) by norm_num)
  have n30 := mul_le_mul_of_nonneg_left B30 (show (0 : ℝ) ≤ (1 / 20 : ℝ) by norm_num)
  have n29 := mul_le_mul_of_nonneg_left B29 (show (0 : ℝ) ≤ (3 / 50 : ℝ) by norm_num)
  have n28 := mul_le_mul_of_nonneg_left B28 (show (0 : ℝ) ≤ (7 / 100 : ℝ) by norm_num)
  have n27 := mul_le_mul_of_nonneg_left B27 (show (0 : ℝ) ≤ (1 / 20 : ℝ) by norm_num)
  have n26 := mul_le_mul_of_nonneg_left B26 (show (0 : ℝ) ≤ (1 / 20 : ℝ) by norm_num)
  have n25 := mul_le_mul_of_nonneg_left B25 (show (0 : ℝ) ≤ (3 / 50 : ℝ) by norm_num)
  have n24 := mul_le_mul_of_nonneg_left B24 (show (0 : ℝ) ≤ (7 / 100 : ℝ) by norm_num)
  have n23 := mul_le_mul_of_nonneg_left B23 (show (0 : ℝ) ≤ (2 / 25 : ℝ) by norm_num)
  have n22 := mul_le_mul_of_nonneg_left B22 (show (0 : ℝ) ≤ (9 / 100 : ℝ) by norm_num)
  have n21 := mul_le_mul_of_nonneg_left B21 (show (0 : ℝ) ≤ (11 / 100 : ℝ) by norm_num)
  have n20 := mul_le_mul_of_nonneg_left B20 (show (0 : ℝ) ≤ (3 / 25 : ℝ) by norm_num)
  have n19 := mul_le_mul_of_nonneg_left B19 (show (0 : ℝ) ≤ (1 / 10 : ℝ) by norm_num)
  have n18 := mul_le_mul_of_nonneg_left B18 (show (0 : ℝ) ≤ (3 / 25 : ℝ) by norm_num)
  have n17 := mul_le_mul_of_nonneg_left B17 (show (0 : ℝ) ≤ (7 / 50 : ℝ) by norm_num)
  have n16 := mul_le_mul_of_nonneg_left B16 (show (0 : ℝ) ≤ (9 / 50 : ℝ) by norm_num)
  have n15 := mul_le_mul_of_nonneg_left B15 (show (0 : ℝ) ≤ (21 / 100 : ℝ) by norm_num)
  have n14 := mul_le_mul_of_nonneg_left B14 (show (0 : ℝ) ≤ (6 / 25 : ℝ) by norm_num)
  have n13 := mul_le_mul_of_nonneg_left B13 (show (0 : ℝ) ≤ (27 / 100 : ℝ) by norm_num)
  have n12 := mul_le_mul_of_nonneg_left B12 (show (0 : ℝ) ≤ (17 / 50 : ℝ) by norm_num)
  have n11 := mul_le_mul_of_nonneg_left B11 (show (0 : ℝ) ≤ (9 / 20 : ℝ) by norm_num)
  have n10 := mul_le_mul_of_nonneg_left B10 (show (0 : ℝ) ≤ (29 / 50 : ℝ) by norm_num)
  have n9 := mul_le_mul_of_nonneg_left B9 (show (0 : ℝ) ≤ (37 / 50 : ℝ) by norm_num)
  have n8 := mul_le_mul_of_nonneg_left B8 hc2
  have pb1 : 3.14 * b ≤ Real.pi * b := mul_le_mul_of_nonneg_right hpi'.le hb0
  have pb2 : Real.pi * b ≤ 3.15 * b := mul_le_mul_of_nonneg_right hpi.le hb0
  linarith only [hmono, hb0, pb1, pb2, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8]

/-- **Positivity at reach 0.69.** -/
theorem posAt_climb12 : PosAt (69 / 100) := by
  intro f hf hfs
  have hlog : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hfs' : tsupport f ⊆ Set.Icc (-(69 / 200 : ℝ)) (69 / 200) := by
    refine hfs.trans (le_of_eq ?_); norm_num
  exact (short_reach hf hlog hfs).mpr (space_positive_climb12 hf hfs')

#print axioms posAt_climb12

end
end N.Climb
