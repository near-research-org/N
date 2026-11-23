import Mathlib.Tactic

namespace RationalScoreboard

noncomputable def targetB : ℝ := 34995 / 40000
noncomputable def lengthL : ℝ := 1003 / 6000
noncomputable def lengthB : ℝ := 247 / 2000
noncomputable def momentK : ℝ := 3 / 4
noncomputable def c : ℝ := 2 / (3 * momentK)
noncomputable def D (x : ℝ) : ℝ := 3 - (1 + c) * x
noncomputable def P (x : ℝ) : ℝ := (2 - c * x) * (1 - x)
noncomputable def J (δ x : ℝ) : ℝ := (5 / 6 - δ) * D x + δ * P x
noncomputable def countR (δ x : ℝ) : ℝ :=
  1 - δ + (99 / 100) * (5 / 6 - δ) * δ * P x / (2 * J δ x)
noncomputable def centralE (δ x : ℝ) : ℝ :=
  -1 / 4 + lengthB / 6 + 5 * lengthL / 4 + (1 / 2 + lengthL) * δ +
    lengthL * x * δ - ((1 + lengthB + 3 * lengthL) / 2) * (1 - countR δ x)

private noncomputable def QA (y : ℝ) : ℝ :=
  -48144000 * y ^ 3 - 139632000 * y ^ 2 - 193633500 * y - 75786750
private noncomputable def QB (y : ℝ) : ℝ :=
  5378288 * y ^ 2 + 92174786 * y + 58657461
private noncomputable def QC (y : ℝ) : ℝ := -10433240 * y - 11353820

private theorem quadratic_neg (A B C d : ℝ) (hA : A < 0)
    (hdisc : B ^ 2 - 4 * A * C < 0) : A * d ^ 2 + B * d + C < 0 := by
  by_contra h
  have hp : A * (A * d ^ 2 + B * d + C) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hA.le (le_of_not_gt h)
  nlinarith [sq_nonneg (2 * A * d + B)]

private theorem QA_neg (y : ℝ) (hy : 0 ≤ y) : QA y < 0 := by
  unfold QA
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy _
  linarith

private theorem discriminant_neg (y : ℝ) (hy : 0 ≤ y) :
    QB y ^ 2 - 4 * QA y * QC y < 0 := by
  have hid : 4 * QA y * QC y - QB y ^ 2 =
      1980265644429056 * y ^ 4 + 7022244820147264 * y ^ 3 +
      5295180875760668 * y ^ 2 + 1143247196203308 * y + 1178740573479 := by
    unfold QA QB QC
    ring
  have hp : 0 < 4 * QA y * QC y - QB y ^ 2 := by
    rw [hid]
    positivity
  linarith

theorem J_pos {δ x : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6)
    (_hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < J δ x := by
  have hD : 0 < D x := by
    unfold D c momentK
    norm_num
    linarith
  have hP : 0 < P x := by
    unfold P c momentK
    apply mul_pos
    · norm_num
      linarith
    · linarith
  unfold J
  by_cases hzero : δ = 0
  · rw [hzero]
    positivity
  · have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hzero)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ1) hD.le)
      (mul_pos hδp hP)

private theorem numerator_identity (δ x : ℝ) (hJ : J δ x ≠ 0) :
    324000000 * J δ x * (centralE δ x + 1 / 1000000) =
      QA (1 / 2 - x) * δ ^ 2 + QB (1 / 2 - x) * δ + QC (1 / 2 - x) := by
  unfold centralE countR lengthB lengthL
  field_simp [hJ]
  unfold J D P c momentK QA QB QC
  ring

theorem one_percent_uniform_saving {δ x : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    centralE δ x < -1 / 1000000 := by
  have hj := J_pos hδ hδ1 hx hx1
  have hy : 0 ≤ 1 / 2 - x := sub_nonneg.mpr hx1
  have hn := quadratic_neg (QA (1 / 2 - x)) (QB (1 / 2 - x)) (QC (1 / 2 - x)) δ
    (QA_neg _ hy) (discriminant_neg _ hy)
  rw [← numerator_identity δ x (ne_of_gt hj)] at hn
  have hc : 0 < (324000000 : ℝ) * J δ x := by positivity
  have hsum : centralE δ x + 1 / 1000000 < 0 := by
    by_contra h
    exact (not_lt_of_ge (mul_nonneg hc.le (le_of_not_gt h))) hn
  linarith

theorem one_percent_central_comparison {δ x : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    centralE δ x < 0 := by
  have h := one_percent_uniform_saving hδ hδ1 hx hx1
  linarith

theorem target_formula : targetB = 11 / 12 - lengthL / 4 := by
  norm_num [targetB, lengthL]

theorem target_bootstrap : 2 * targetB - 1 < momentK := by
  norm_num [targetB, momentK]

theorem target_below_liu_bracket :
    targetB < (874957019420098946 : ℝ) / 1000000000000000000 := by
  norm_num [targetB]

theorem basic_admissibility :
    0 < lengthB ∧ 0 < lengthL ∧ (13 / 18 : ℝ) ≤ momentK ∧ momentK ≤ 3 / 4 ∧
    lengthL < (1 - lengthB - lengthL) / 2 ∧
    lengthL < (1 + lengthB - lengthL) / 2 ∧
    (1 / 5 : ℝ) < lengthL / ((1 + lengthB + 3 * lengthL) / 2) := by
  norm_num [lengthB, lengthL, momentK]

end RationalScoreboard

#print axioms RationalScoreboard.one_percent_uniform_saving
#print axioms RationalScoreboard.one_percent_central_comparison
#print axioms RationalScoreboard.target_formula
#print axioms RationalScoreboard.target_bootstrap
#print axioms RationalScoreboard.target_below_liu_bracket
#print axioms RationalScoreboard.basic_admissibility
