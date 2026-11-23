import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace JointDetector

noncomputable def centralExponent (b l δ x R : ℝ) : ℝ :=
  -1 / 4 + b / 6 + 5 * l / 4 + (1 / 2 + l) * δ + l * x * δ -
    ((1 + b + 3 * l) / 2) * (1 - R)

theorem density_central_floor (b l : ℝ)
    (h : centralExponent b l (1 / 3) (1 / 2) (2 / 3) ≤ 0) :
    (13 / 15 : ℝ) ≤ 11 / 12 - l / 4 := by
  unfold centralExponent at h
  nlinarith

theorem density_endpoint_feasible (δ x : ℝ) (hδ : 0 ≤ δ) (hx : x ≤ 1 / 2) :
    centralExponent 0 (1 / 5) δ x (1 - δ) ≤ 0 := by
  unfold centralExponent
  nlinarith [mul_nonneg hδ (show 0 ≤ 1 / 2 - x by linarith)]

theorem crossing_after_saving (a b C r η : ℝ) (hab : a + b ≠ 0) :
    C - a * ((r - η / (a + b)) - r) - η = C - b * η / (a + b) ∧
    C + b * ((r - η / (a + b)) - r) = C - b * η / (a + b) := by
  constructor <;> field_simp <;> ring

theorem min_upper_after_saving (a b C r η v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    min (C - a * (v - r) - η) (C + b * (v - r)) ≤ C - b * η / (a + b) := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  obtain ⟨hI, hS⟩ := crossing_after_saving a b C r η hab
  by_cases hv : v ≤ r - η / (a + b)
  · apply (min_le_right _ _).trans
    rw [← hS]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hv)]
  · apply (min_le_left _ _).trans
    rw [← hI]
    nlinarith [mul_nonneg ha.le (show 0 ≤ v - (r - η / (a + b)) by linarith)]

theorem max_lower_after_saving (a b C r η v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    C - b * η / (a + b) ≤ max (C - a * (v - r) - η) (C + b * (v - r)) := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  obtain ⟨hI, hS⟩ := crossing_after_saving a b C r η hab
  by_cases hv : v ≤ r - η / (a + b)
  · apply le_trans _ (le_max_left _ _)
    rw [← hI]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hv)]
  · apply le_trans _ (le_max_right _ _)
    rw [← hS]
    nlinarith [mul_nonneg hb.le (show 0 ≤ v - (r - η / (a + b)) by linarith)]

theorem two_rebalances (a b s q C t η : ℝ) (hsq : s + q ≠ 0) :
    let gain := b * η / (a + b)
    let t' := t - gain / (s + q)
    max (C - s * (t' - t) - gain) (C + q * (t' - t)) =
      C - (q / (s + q)) * (b / (a + b)) * η := by
  dsimp
  obtain ⟨hS, hL⟩ := crossing_after_saving s q C t (b * η / (a + b)) hsq
  rw [hS, hL, max_self]
  ring

theorem holder_exponent_comparison (A R P q : ℝ) (hq : 0 < q) :
    R * (1 - 1 / q) + A / q < R + P ↔ A < R + q * P := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have heq : R * (1 - 1 / q) + A / q - (R + P) =
      (A - R - q * P) / q := by field_simp; ring
  rw [← sub_neg, heq, div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem raw_gain_after_two_rebalances (a b δ q η : ℝ)
    (hD : a + b ≠ 0) (_hJ : q * (a + b) + δ * a * b ≠ 0) :
    (q / (δ * a * b / (a + b) + q)) * (b / (a + b)) * η =
      b * q * η / (q * (a + b) + δ * a * b) := by
  have hden : δ * a * b / (a + b) + q =
      (q * (a + b) + δ * a * b) / (a + b) := by
    field_simp [hD]
    ring
  rw [hden]
  field_simp [hD]

theorem fraction_of_loss_from_raw_gain (a b δ q ρ : ℝ)
    (hD : a + b ≠ 0) (hJ : q * (a + b) + δ * a * b ≠ 0) :
    (q / (δ * a * b / (a + b) + q)) * (b / (a + b)) * (ρ * δ * a / 2) =
      ρ * (q * δ * a * b / (2 * (q * (a + b) + δ * a * b))) := by
  rw [raw_gain_after_two_rebalances a b δ q _ hD hJ]
  field_simp [hJ]

theorem density_interpolation_from_raw_gain (a b δ q ρ : ℝ)
    (hD : a + b ≠ 0) (hJ : q * (a + b) + δ * a * b ≠ 0) :
    let loss := q * δ * a * b / (2 * (q * (a + b) + δ * a * b))
    1 - δ + loss -
      (q / (δ * a * b / (a + b) + q)) * (b / (a + b)) * (ρ * δ * a / 2) =
      1 - δ + (1 - ρ) * loss := by
  dsimp
  rw [fraction_of_loss_from_raw_gain a b δ q ρ hD hJ]
  ring

noncomputable def inverseCount (δ x r : ℝ) : ℝ := 1 - δ * (x + (1 - x) * r)
noncomputable def plainCount (δ c x m : ℝ) : ℝ :=
  1 - δ * (2 * m + (c / 2) * x * (1 - 2 * m))
noncomputable def longCount (α δ t : ℝ) : ℝ := 1 - α + (α - δ) * t

theorem interpolated_count_branches (α δ c x R r m t ρ : ℝ)
    (hI : inverseCount δ x r = R) (hS : plainCount δ c x m = R)
    (hL : longCount α δ t = R) :
    inverseCount δ x ((1 - ρ) * r + ρ / 2) - ρ * δ * (1 - x) / 2 =
        1 - δ + (1 - ρ) * (R - (1 - δ)) ∧
    plainCount δ c x ((1 - ρ) * m + ρ / 2) =
        1 - δ + (1 - ρ) * (R - (1 - δ)) ∧
    longCount α δ (1 + (1 - ρ) * (t - 1)) =
        1 - δ + (1 - ρ) * (R - (1 - δ)) := by
  constructor
  · rw [← hI]
    unfold inverseCount
    ring
  constructor
  · rw [← hS]
    unfold plainCount
    ring
  · rw [← hL]
    unfold longCount
    ring

theorem interpolated_length_sum (r m t ρ : ℝ) (h : r + m = t) :
    ((1 - ρ) * r + ρ / 2) + ((1 - ρ) * m + ρ / 2) =
      1 + (1 - ρ) * (t - 1) := by
  rw [← h]
  ring

theorem interpolated_length_bounds (r m t ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) (ht0 : 1 ≤ t) (ht1 : t ≤ 3 / 2) :
    1 / 2 ≤ (1 - ρ) * r + ρ / 2 ∧ (1 - ρ) * r + ρ / 2 ≤ 1 ∧
    0 ≤ (1 - ρ) * m + ρ / 2 ∧ (1 - ρ) * m + ρ / 2 ≤ 1 / 2 ∧
    1 ≤ 1 + (1 - ρ) * (t - 1) ∧ 1 + (1 - ρ) * (t - 1) ≤ 3 / 2 := by
  have hρ : 0 ≤ 1 - ρ := by linarith
  have hr := mul_nonneg hρ (show 0 ≤ r - 1 / 2 by linarith)
  have hr' := mul_nonneg hρ (show 0 ≤ 1 - r by linarith)
  have hm := mul_nonneg hρ hm0
  have hm' := mul_nonneg hρ (show 0 ≤ 1 / 2 - m by linarith)
  have ht := mul_nonneg hρ (show 0 ≤ t - 1 by linarith)
  have ht' := mul_nonneg hρ (show 0 ≤ 3 / 2 - t by linarith)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end JointDetector

#print axioms JointDetector.density_central_floor
#print axioms JointDetector.density_endpoint_feasible
#print axioms JointDetector.min_upper_after_saving
#print axioms JointDetector.max_lower_after_saving
#print axioms JointDetector.two_rebalances
#print axioms JointDetector.holder_exponent_comparison

#print axioms JointDetector.raw_gain_after_two_rebalances
#print axioms JointDetector.fraction_of_loss_from_raw_gain
#print axioms JointDetector.density_interpolation_from_raw_gain

#print axioms JointDetector.interpolated_count_branches
#print axioms JointDetector.interpolated_length_sum
#print axioms JointDetector.interpolated_length_bounds
