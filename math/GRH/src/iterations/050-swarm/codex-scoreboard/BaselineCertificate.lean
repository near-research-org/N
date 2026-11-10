import RationalCertificate

namespace BaselineScoreboard

open RationalScoreboard

noncomputable def countR (δ x : ℝ) : ℝ :=
  1 - δ + (5 / 6 - δ) * δ * P x / (2 * J δ x)
noncomputable def centralE (δ x : ℝ) : ℝ :=
  -1 / 4 + (1 / 8) / 6 + 5 * (1 / 6) / 4 + (1 / 2 + 1 / 6) * δ +
    (1 / 6) * x * δ - ((1 + 1 / 8 + 3 * (1 / 6)) / 2) * (1 - countR δ x)

private noncomputable def QA (y : ℝ) : ℝ :=
  -240000 * y ^ 3 - 705000 * y ^ 2 - 982500 * y - 382500
private noncomputable def QB (y : ℝ) : ℝ := 32644 * y ^ 2 + 471268 * y + 296043
private noncomputable def QC (y : ℝ) : ℝ := -52870 * y - 57535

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
      49689569264 * y ^ 4 + 173558854816 * y ^ 3 + 128606216792 * y ^ 2 +
      27972464952 * y + 387092151 := by
    unfold QA QB QC
    ring
  have hp : 0 < 4 * QA y * QC y - QB y ^ 2 := by
    rw [hid]
    positivity
  linarith

private theorem numerator_identity (δ x : ℝ) (hJ : J δ x ≠ 0) :
    1620000 * J δ x * (centralE δ x + 1 / 10000) =
      QA (1 / 2 - x) * δ ^ 2 + QB (1 / 2 - x) * δ + QC (1 / 2 - x) := by
  unfold centralE countR
  field_simp [hJ]
  unfold J D P c momentK QA QB QC
  ring

theorem baseline_uniform_saving {δ x : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    centralE δ x < -1 / 10000 := by
  have hj := J_pos hδ hδ1 hx hx1
  have hy : 0 ≤ 1 / 2 - x := sub_nonneg.mpr hx1
  have hn := quadratic_neg (QA (1 / 2 - x)) (QB (1 / 2 - x)) (QC (1 / 2 - x)) δ
    (QA_neg _ hy) (discriminant_neg _ hy)
  rw [← numerator_identity δ x (ne_of_gt hj)] at hn
  have hc : 0 < (1620000 : ℝ) * J δ x := by positivity
  have hsum : centralE δ x + 1 / 10000 < 0 := by
    by_contra h
    exact (not_lt_of_ge (mul_nonneg hc.le (le_of_not_gt h))) hn
  linarith

end BaselineScoreboard

#print axioms BaselineScoreboard.baseline_uniform_saving
