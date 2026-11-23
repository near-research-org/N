import CountGain
import SystemLowerBound
import RationalCertificate

namespace Scoreboard

noncomputable def boundary (l : ℝ) : ℝ := 11 / 12 - l / 4
noncomputable def c (κ : ℝ) : ℝ := 2 / (3 * κ)
noncomputable def D (κ x : ℝ) : ℝ := 3 - (1 + c κ) * x
noncomputable def P (κ x : ℝ) : ℝ := (2 - c κ * x) * (1 - x)
noncomputable def J (κ δ x : ℝ) : ℝ := (5 / 6 - δ) * D κ x + δ * P κ x
noncomputable def loss (κ δ x : ℝ) : ℝ :=
  (5 / 6 - δ) * δ * P κ x / (2 * J κ δ x)
noncomputable def count (share κ δ x : ℝ) : ℝ := 1 - δ + share * loss κ δ x

def CentralFeasible (share κ b l : ℝ) : Prop :=
  ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 5 / 6 → 0 ≤ x → x ≤ 1 / 2 →
    JointDetector.centralExponent b l δ x (count share κ δ x) ≤ 0

theorem c_bounds {κ : ℝ} (hκ : 13 / 18 ≤ κ) : 0 < c κ ∧ c κ < 1 := by
  have hκ0 : 0 < κ := by linarith
  constructor
  · unfold c
    positivity
  · unfold c
    apply (div_lt_one (by positivity)).mpr
    linarith

theorem DP_positive {κ x : ℝ} (hκ : 13 / 18 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < D κ x ∧ 0 < P κ x := by
  obtain ⟨hc0, hc1⟩ := c_bounds hκ
  have hprod := mul_nonneg (show 0 ≤ 1 - c κ by linarith) hx0
  have hsum := mul_nonneg (show 0 ≤ 1 + c κ by linarith) (show 0 ≤ 1 / 2 - x by linarith)
  constructor
  · unfold D
    nlinarith
  · unfold P
    apply mul_pos <;> nlinarith

theorem J_positive {κ δ x : ℝ} (hκ : 13 / 18 ≤ κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < J κ δ x := by
  obtain ⟨hD, hP⟩ := DP_positive hκ hx0 hx1
  have hfirst := mul_nonneg (show 0 ≤ 5 / 6 - δ by linarith) hD.le
  unfold J
  by_cases hδ : δ = 0
  · subst δ
    positivity
  · exact add_pos_of_nonneg_of_pos hfirst (mul_pos (lt_of_le_of_ne hδ0 (Ne.symm hδ)) hP)

theorem loss_nonnegative {κ δ x : ℝ} (hκ : 13 / 18 ≤ κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ loss κ δ x := by
  have hP := (DP_positive hκ hx0 hx1).2
  have hJ := J_positive hκ hδ0 hδ1 hx0 hx1
  unfold loss
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hδ0) hP.le) (by positivity)

theorem count_monotone_share {share₁ share₂ κ δ x : ℝ} (hshare : share₁ ≤ share₂)
    (hκ : 13 / 18 ≤ κ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    count share₁ κ δ x ≤ count share₂ κ δ x := by
  have h := mul_le_mul_of_nonneg_right hshare (loss_nonnegative hκ hδ0 hδ1 hx0 hx1)
  unfold count
  linarith

theorem central_monotone_count {b l δ x R₁ R₂ : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hR : R₁ ≤ R₂) :
    JointDetector.centralExponent b l δ x R₁ ≤ JointDetector.centralExponent b l δ x R₂ := by
  have h := mul_nonneg (show 0 ≤ (1 + b + 3 * l) / 2 by positivity) (sub_nonneg.mpr hR)
  unfold JointDetector.centralExponent
  nlinarith

theorem feasible_monotone_share {share₁ share₂ κ b l : ℝ} (hshare : share₁ ≤ share₂)
    (hκ : 13 / 18 ≤ κ) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h : CentralFeasible share₂ κ b l) : CentralFeasible share₁ κ b l := by
  intro δ x hδ0 hδ1 hx0 hx1
  exact (central_monotone_count hb hl
    (count_monotone_share hshare hκ hδ0 hδ1 hx0 hx1)).trans (h δ x hδ0 hδ1 hx0 hx1)

theorem density_floor {share κ b l : ℝ} (hshare : 0 ≤ share) (hκ : 13 / 18 ≤ κ)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (h : CentralFeasible share κ b l) :
    (13 / 15 : ℝ) ≤ boundary l := by
  have hpoint := h (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcount := count_monotone_share hshare hκ
    (δ := 1 / 3) (x := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzero : count 0 κ (1 / 3) (1 / 2) = 2 / 3 := by unfold count; norm_num
  rw [hzero] at hcount
  exact JointDetector.density_central_floor b l ((central_monotone_count hb hl hcount).trans hpoint)

theorem density_endpoint (κ : ℝ) : CentralFeasible 0 κ 0 (1 / 5) := by
  intro δ x hδ0 _ _ hx1
  simpa only [count, zero_mul, add_zero] using JointDetector.density_endpoint_feasible δ x hδ0 hx1

theorem density_endpoint_boundary : boundary (1 / 5) = 13 / 15 := by
  unfold boundary
  norm_num

theorem critical_count (κ δ : ℝ) (hκ : 13 / 18 ≤ κ)
    (hδ : δ ∈ Set.Icc (19 / 50 : ℝ) (39 / 100))
    (hroot : Liu.critical κ δ = 0) : count 1 κ δ (1 / 2) = 2 / 3 := by
  have hκ0 : κ ≠ 0 := by have := hκ; linarith
  have hJ : J κ δ (1 / 2) ≠ 0 := ne_of_gt (J_positive hκ
    (by linarith [hδ.1]) (by linarith [hδ.2]) (by norm_num) (by norm_num))
  have hid : 216 * κ * J κ δ (1 / 2) * (count 1 κ δ (1 / 2) - 2 / 3) =
      Liu.critical κ δ := by
    unfold count loss
    field_simp [hJ]
    unfold J D P c Liu.critical
    field_simp [hκ0]
    ring
  have hc : 216 * κ * J κ δ (1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hκ0) hJ
  rw [hroot] at hid
  have hzero := (mul_eq_zero.mp hid).resolve_left hc
  linarith

theorem original_system_lower_bound (κ b l : ℝ)
    (hκ : κ ∈ Set.Icc (13 / 18 : ℝ) 1)
    (hcompat : 2 * boundary l - 1 ≤ κ) (h : CentralFeasible 1 κ b l) :
    Liu.boundary Liu.xiInf ≤ boundary l := by
  obtain ⟨δ, hδ, hroot⟩ := Liu.critical_root_exists κ hκ
  have hcount := critical_count κ δ hκ.1 hδ hroot
  have hpoint := h δ (1 / 2) (by linarith [hδ.1])
    (by linarith [hδ.2]) (by norm_num) (by norm_num)
  rw [hcount] at hpoint
  have h₀ : Liu.low₀ (1 - l) l ≤ boundary l := by
    unfold Liu.low₀ boundary
    linarith
  have hK : Liu.lowK (1 - l) l ≤ boundary l := by
    unfold Liu.lowK boundary
    linarith
  have hH : Liu.high δ (1 - l) l ≤ boundary l := by
    unfold JointDetector.centralExponent at hpoint
    unfold Liu.high boundary
    nlinarith
  exact (Liu.endpoint_compatible_optimality κ δ (1 - l) l (boundary l)
    hδ hroot h₀ hK hH (by linarith)).2

theorem rational_central_eq (δ x : ℝ) :
    RationalScoreboard.centralE δ x =
      JointDetector.centralExponent (247 / 2000) (1003 / 6000) δ x
        (count (99 / 100) (3 / 4) δ x) := by
  unfold RationalScoreboard.centralE RationalScoreboard.countR
    RationalScoreboard.lengthB RationalScoreboard.lengthL RationalScoreboard.J
    RationalScoreboard.D RationalScoreboard.P RationalScoreboard.c RationalScoreboard.momentK
    JointDetector.centralExponent count loss J D P c
  ring

theorem one_percent_certificate : CentralFeasible (99 / 100) (3 / 4) (247 / 2000) (1003 / 6000) := by
  intro δ x hδ0 hδ1 hx0 hx1
  rw [← rational_central_eq]
  exact (RationalScoreboard.one_percent_central_comparison hδ0 hδ1 hx0 hx1).le

theorem one_percent_target_below_liu : boundary (1003 / 6000) < Liu.boundary Liu.xiInf := by
  have hliu := Liu.boundary_decimal_bracket.1
  norm_num at hliu
  norm_num [boundary]
  linarith

theorem uniform_margin_for_at_least_one_percent {share δ x : ℝ} (hshare : share ≤ 99 / 100)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    JointDetector.centralExponent (247 / 2000) (1003 / 6000) δ x
      (count share (3 / 4) δ x) < -1 / 1000000 := by
  have hmono := central_monotone_count (b := 247 / 2000) (l := 1003 / 6000) (δ := δ) (x := x)
    (by norm_num) (by norm_num)
    (count_monotone_share hshare (by norm_num : (13 / 18 : ℝ) ≤ 3 / 4) hδ0 hδ1 hx0 hx1)
  rw [← rational_central_eq] at hmono
  exact lt_of_le_of_lt hmono (RationalScoreboard.one_percent_uniform_saving hδ0 hδ1 hx0 hx1)

end Scoreboard

#print axioms Scoreboard.feasible_monotone_share
#print axioms Scoreboard.density_floor
#print axioms Scoreboard.density_endpoint
#print axioms Scoreboard.density_endpoint_boundary

#print axioms Scoreboard.critical_count
#print axioms Scoreboard.original_system_lower_bound
#print axioms Scoreboard.one_percent_certificate
#print axioms Scoreboard.one_percent_target_below_liu
#print axioms Scoreboard.uniform_margin_for_at_least_one_percent
