import Scoreboard
import BaselineCertificate

namespace Scoreboard

noncomputable def curveB (share : ℝ) : ℝ := 13 / 15 + share / 120
noncomputable def curveLength (share : ℝ) : ℝ := 1 / 5 - share / 30
noncomputable def curveDifference (share : ℝ) : ℝ := share / 8

theorem curve_boundary (share : ℝ) : boundary (curveLength share) = curveB share := by
  unfold boundary curveLength curveB
  ring

theorem baseline_central_eq (δ x : ℝ) :
    BaselineScoreboard.centralE δ x =
      JointDetector.centralExponent (1 / 8) (1 / 6) δ x (count 1 (3 / 4) δ x) := by
  unfold BaselineScoreboard.centralE BaselineScoreboard.countR
    RationalScoreboard.J RationalScoreboard.D RationalScoreboard.P RationalScoreboard.c
    RationalScoreboard.momentK JointDetector.centralExponent count loss J D P c
  ring

theorem curve_central_identity (share δ x : ℝ) :
    JointDetector.centralExponent (curveDifference share) (curveLength share) δ x
      (count share (3 / 4) δ x) =
      (1 - share) * JointDetector.centralExponent 0 (1 / 5) δ x (1 - δ) +
      share * JointDetector.centralExponent (1 / 8) (1 / 6) δ x (count 1 (3 / 4) δ x) -
      share * (1 - share) * loss (3 / 4) δ x / 80 := by
  unfold curveDifference curveLength JointDetector.centralExponent count
  ring

theorem curve_uniform_margin {share δ x : ℝ} (hshare0 : 0 ≤ share) (hshare1 : share ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    JointDetector.centralExponent (curveDifference share) (curveLength share) δ x
      (count share (3 / 4) δ x) ≤ -share / 10000 := by
  have hzero := JointDetector.density_endpoint_feasible δ x hδ0 hx1
  have hbase := (BaselineScoreboard.baseline_uniform_saving hδ0 hδ1 hx0 hx1).le
  rw [baseline_central_eq] at hbase
  have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - share by linarith) hzero
  have hb := mul_le_mul_of_nonneg_left hbase hshare0
  have hloss := loss_nonnegative (κ := 3 / 4) (by norm_num) hδ0 hδ1 hx0 hx1
  have hprod := mul_nonneg (mul_nonneg hshare0 (show 0 ≤ 1 - share by linarith)) hloss
  rw [curve_central_identity]
  nlinarith

theorem curve_certificate {share : ℝ} (hshare0 : 0 ≤ share) (hshare1 : share ≤ 1) :
    CentralFeasible share (3 / 4) (curveDifference share) (curveLength share) := by
  intro δ x hδ0 hδ1 hx0 hx1
  exact (curve_uniform_margin hshare0 hshare1 hδ0 hδ1 hx0 hx1).trans (by linarith)

theorem curve_moment_compatible {share : ℝ} (hshare1 : share ≤ 1) :
    2 * curveB share - 1 ≤ 3 / 4 := by
  unfold curveB
  linarith

theorem curve_basic_admissibility {share : ℝ} (hshare0 : 0 ≤ share) (hshare1 : share ≤ 1) :
    0 ≤ curveDifference share ∧ 0 < curveLength share ∧
    curveLength share < (1 - curveDifference share - curveLength share) / 2 ∧
    curveLength share < (1 + curveDifference share - curveLength share) / 2 ∧
    (1 / 5 : ℝ) < curveLength share / ((1 + curveDifference share + 3 * curveLength share) / 2) := by
  have hd : 0 < (1 + curveDifference share + 3 * curveLength share) / 2 := by
    unfold curveDifference curveLength
    linarith
  unfold curveDifference curveLength
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · apply (lt_div_iff₀ hd).mpr
    unfold curveDifference curveLength
    linarith

theorem curve_zero_endpoint : curveB 0 = 13 / 15 := by norm_num [curveB]
theorem curve_one_endpoint : curveB 1 = 7 / 8 := by norm_num [curveB]

end Scoreboard

#print axioms Scoreboard.curve_boundary
#print axioms Scoreboard.curve_central_identity
#print axioms Scoreboard.curve_uniform_margin
#print axioms Scoreboard.curve_certificate
#print axioms Scoreboard.curve_moment_compatible
#print axioms Scoreboard.curve_basic_admissibility
#print axioms Scoreboard.curve_zero_endpoint
#print axioms Scoreboard.curve_one_endpoint
