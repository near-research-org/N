import Optimal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! **126: the kernel integral in closed form.**
∫_{−h}^{h} ((cos ru − p cosh(u/2))² + (sin ru − q sinh(u/2))²) du
  = 2h − 2pP(r) + p²(h + sinh h) − 2qQ(r) + q²(sinh h − h). -/

namespace N.Climb

open Real MeasureTheory Set

noncomputable section

def Pk (r h : ℝ) : ℝ := 2 * (r * sin (r * h) * cosh (h / 2) + 1 / 2 * cos (r * h) * sinh (h / 2)) / (r ^ 2 + 1 / 4)
def Qk (r h : ℝ) : ℝ := 2 * (1 / 2 * sin (r * h) * cosh (h / 2) - r * cos (r * h) * sinh (h / 2)) / (r ^ 2 + 1 / 4)

/-- The antiderivative. -/
def Fk (r p q : ℝ) (u : ℝ) : ℝ :=
  u - 2 * p * ((r * sin (r * u) * cosh (u / 2) + 1 / 2 * cos (r * u) * sinh (u / 2)) / (r ^ 2 + 1 / 4))
    - 2 * q * ((1 / 2 * sin (r * u) * cosh (u / 2) - r * cos (r * u) * sinh (u / 2)) / (r ^ 2 + 1 / 4))
    + p ^ 2 * (u / 2 + sinh (u / 2) * cosh (u / 2)) + q ^ 2 * (sinh (u / 2) * cosh (u / 2) - u / 2)

lemma hasDerivAt_Fk (r p q u : ℝ) :
    HasDerivAt (Fk r p q) ((cos (r * u) - p * cosh (u / 2)) ^ 2 + (sin (r * u) - q * sinh (u / 2)) ^ 2) u := by
  have hr : (r ^ 2 + 1 / 4) ≠ 0 := by positivity
  have hs := ((hasDerivAt_id u).const_mul r).sin
  have hc := ((hasDerivAt_id u).const_mul r).cos
  have hd2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have hsh : HasDerivAt (fun x : ℝ => sinh (x / 2)) (cosh (u / 2) * (1 / 2)) u :=
    hd2.sinh
  have hch : HasDerivAt (fun x : ℝ => cosh (x / 2)) (sinh (u / 2) * (1 / 2)) u :=
    hd2.cosh
  simp only [id] at hs hc
  have hA := (((hs.const_mul r).mul hch).add ((hc.const_mul (1 / 2)).mul hsh)).div_const (r ^ 2 + 1 / 4)
  have hB := (((hs.const_mul (1 / 2)).mul hch).sub ((hc.const_mul r).mul hsh)).div_const (r ^ 2 + 1 / 4)
  have hC := (hsh.mul hch)
  have h := (((((hasDerivAt_id u).sub (hA.const_mul (2 * p))).sub (hB.const_mul (2 * q))).add
    ((hd2.add hC).const_mul (p ^ 2))).add
    ((hC.sub hd2).const_mul (q ^ 2)))
  unfold Fk
  convert h using 1
  · funext v; simp only [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · have e1 := cosh_sq (u / 2)
    have e2 := sin_sq_add_cos_sq (r * u)
    field_simp
    linear_combination (8 * r ^ 2 + 2) * e2 + (4 * r ^ 2 + 1) * (p ^ 2 - q ^ 2) * e1

/-- **The kernel integral in closed form.** -/
theorem kern_integral (r p q : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ u in Icc (-h) h, ‖kern r p q u‖ ^ 2 =
      2 * h - 2 * p * Pk r h + p ^ 2 * (h + sinh h) - 2 * q * Qk r h + q ^ 2 * (sinh h - h) := by
  have hc : Continuous (fun u : ℝ => (cos (r * u) - p * cosh (u / 2)) ^ 2 + (sin (r * u) - q * sinh (u / 2)) ^ 2) := by
    fun_prop
  rw [setIntegral_congr_fun measurableSet_Icc (fun u _ => norm_kern_sq r p q u),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_Fk r p q u) (hc.intervalIntegrable _ _)]
  have hs2 : sinh h = 2 * sinh (h / 2) * cosh (h / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  unfold Fk Pk Qk
  rw [hs2]
  simp only [mul_neg, neg_div, Real.sin_neg, Real.cos_neg, Real.sinh_neg, Real.cosh_neg]
  ring

#print axioms kern_integral

/-- **The optimal single-frequency bound.** For a pole-free f of reach 2h,
|F(r)|² ≤ ∫|f|² · (2h − P(r)²/(h + sinh h) − Q(r)²/(sinh h − h)). -/
theorem norm_paperFT_sq_optimal {f : ℝ → ℂ} (hf : N.Chain.PoleFree f) {h : ℝ} (hh : 0 < h)
    (hfs : tsupport f ⊆ Icc (-h) h) (r : ℝ) :
    ‖Zeta23.paperFT f r‖ ^ 2 ≤ (∫ u, ‖f u‖ ^ 2) *
      (2 * h - Pk r h ^ 2 / (h + sinh h) - Qk r h ^ 2 / (sinh h - h)) := by
  have hC : 0 < h + sinh h := by have := Real.sinh_pos_iff.mpr hh; linarith
  have hS : 0 < sinh h - h := by have := Real.self_lt_sinh_iff.mpr hh; linarith
  have h1 := norm_paperFT_sq_le_kern hf hh hfs r (Pk r h / (h + sinh h)) (Qk r h / (sinh h - h))
  rw [kern_integral _ _ _ hh.le] at h1
  convert h1 using 2
  field_simp
  ring

#print axioms norm_paperFT_sq_optimal

end
end N.Climb
