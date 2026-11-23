import Climb9

/-! **126: a sharper slowing from the complex Stirling estimate.** For w = 1/4 + it,
‖ψ(w) − log w + 1/(2w)‖ ≤ 3/t², so Re ψ(w) ≥ ½ log(1/16 + t²) − (1/8)/(1/16 + t²) − 3/t². -/

namespace N.Climb

open Complex Zeta23

noncomputable section

lemma slowC {r : ℝ} (t0 : ℝ) (ht0 : 1 / 2 ≤ t0) (hr : 2 * t0 ≤ |r|) (n : ℕ) :
    (1 / 2) * (n * 0.6931471803 + (1 - 2 ^ n / (1 / 16 + t0 ^ 2))) - (1 / 8) / (1 / 16 + t0 ^ 2)
      - 3 / t0 ^ 2 - 1.15 ≤ EF.gammaBracket r := by
  set t := r / 2 with htdef
  have ht : t0 ≤ |t| := by rw [htdef, abs_div]; norm_num; linarith
  set w : ℂ := ((1 / 4 : ℝ) : ℂ) + I * ((t : ℝ) : ℂ) with hw
  have hre : w.re = 1 / 4 := by simp [hw]
  have him : w.im = t := by simp [hw]
  have hst := StirlingVert.digamma_stirling (w := w) (by rw [hre]; norm_num) (by rw [him]; linarith)
  have heq : EF.gammaBracket r = (Complex.digamma w).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    simp only [hw, htdef]
    push_cast
    ring
  have hns : Complex.normSq w = 1 / 16 + t ^ 2 := by
    rw [Complex.normSq_apply, hre, him]; ring
  have hns0 : 0 < Complex.normSq w := by rw [hns]; positivity
  have hlogre : (Complex.log w).re = (1 / 2) * Real.log (1 / 16 + t ^ 2) := by
    rw [Complex.log_re, ← hns, Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring
  have hinvre : ((1 / 2 : ℂ) / w).re = (1 / 8) / (1 / 16 + t ^ 2) := by
    rw [Complex.div_re, hre, him, hns]; simp; ring
  have hz := Complex.abs_re_le_norm (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w)
  simp only [Complex.add_re, Complex.sub_re] at hz
  rw [hlogre, hinvre] at hz
  have hz' := (abs_le.mp (hz.trans hst)).1
  rw [him] at hz'
  have ht2 : t0 ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; gcongr
  have hq0 : 0 < 1 / 16 + t0 ^ 2 := by positivity
  have hlog : Real.log (1 / 16 + t0 ^ 2) ≤ Real.log (1 / 16 + t ^ 2) :=
    Real.log_le_log hq0 (by linarith)
  have hl := log_ge_pow_two (x := 1 / 16 + t0 ^ 2) hq0 n
  have h2 := Real.log_two_gt_d9
  have hn : (n : ℝ) * 0.6931471803 ≤ n * Real.log 2 := by gcongr
  have hinv : (1 / 8) / (1 / 16 + t ^ 2) ≤ (1 / 8) / (1 / 16 + t0 ^ 2) := by gcongr
  have h3 : 3 / t ^ 2 ≤ 3 / t0 ^ 2 := by gcongr
  have hpi := log_pi_le
  rw [heq]
  nlinarith

#print axioms slowC

end
end N.Climb
