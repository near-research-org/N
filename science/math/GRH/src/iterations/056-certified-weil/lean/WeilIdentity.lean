import FiniteReduction
import Archimedean

open MeasureTheory Set
open scoped FourierTransform

namespace CertifiedWeil

noncomputable def angularFourierSchwartz (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 ((-2 * Real.pi)⁻¹) (by positivity)) : ℝ ≃L[ℝ] ℝ) (𝓕 f)

theorem angularFourierSchwartz_apply (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    angularFourierSchwartz f t = angularFourier f t := by
  change (𝓕 f) (((-2 * Real.pi)⁻¹) * t) = (𝓕 f) (t / (-2 * Real.pi))
  congr 1
  ring

theorem integrable_symbol_mul_schwartz_sq (g : SchwartzMap ℝ ℂ) (symbol : ℝ → ℝ)
    (hcont : Continuous symbol) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t, |symbol t| ≤ C * (|t| + 2)) :
    Integrable (fun t => symbol t * ‖g t‖ ^ 2) := by
  let K := SchwartzMap.seminorm ℝ 0 0 g
  have hK : 0 ≤ K := apply_nonneg _ _
  have hbase : Integrable (fun t : ℝ => ‖t‖ * ‖g t‖ + 2 * ‖g t‖) := by
    apply ((g.integrable_pow_mul volume 1).add (g.integrable.norm.const_mul 2)).congr
    filter_upwards with t
    simp
  apply (hbase.const_mul (C * K)).mono'
    ((hcont.mul (g.continuous.norm.pow 2)).aestronglyMeasurable)
  filter_upwards with t
  have hg := SchwartzMap.norm_le_seminorm ℝ g t
  have hg2 : ‖g t‖ ^ 2 ≤ K * ‖g t‖ := by
    dsimp [K]
    nlinarith [norm_nonneg (g t)]
  calc
    ‖symbol t * ‖g t‖ ^ 2‖ = |symbol t| * ‖g t‖ ^ 2 := by
      simp [norm_mul]
    _ ≤ (C * (|t| + 2)) * (K * ‖g t‖) :=
      mul_le_mul (hbound t) hg2 (sq_nonneg _) (by positivity)
    _ = C * K * (‖t‖ * ‖g t‖ + 2 * ‖g t‖) := by rw [Real.norm_eq_abs]; ring

theorem gammaMultiplier_continuous :
    Continuous (fun t : ℝ => (Complex.digamma (gammaPoint (1 / 4) t)).re) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp : 0 < (gammaPoint (1 / 4) t).re := by norm_num [gammaPoint]
  have hpoint : ContinuousAt (fun t : ℝ => gammaPoint (1 / 4) t) t := by
    unfold gammaPoint
    fun_prop
  exact Complex.continuous_re.continuousAt.comp
    ((Complex.continuousAt_digamma_of_re_pos hp).comp hpoint)

theorem gammaMultiplier_linear_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      |(Complex.digamma (gammaPoint (1 / 4) t)).re| ≤ C * (|t| + 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    Complex.exists_norm_digamma_le_log (a := 1 / 4) (b := 1 / 4) (by norm_num)
  refine ⟨C, hC.le, ?_⟩
  intro t
  have hb := hbound (gammaPoint (1 / 4) t) (by simp [gammaPoint]) (by simp [gammaPoint])
  have him : |(gammaPoint (1 / 4) t).im| = |t| / 2 := by
    simp [gammaPoint, abs_div]
  have hlog : Real.log (|t| / 2 + 2) ≤ |t| + 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < |t| / 2 + 2)
    linarith [abs_nonneg t]
  rw [him] at hb
  exact (Complex.abs_re_le_norm _).trans (hb.trans (mul_le_mul_of_nonneg_left hlog hC.le))

theorem integrable_gammaMultiplier (f : SchwartzMap ℝ ℂ) :
    Integrable (fun t => (Complex.digamma (gammaPoint (1 / 4) t)).re *
      ‖angularFourier f t‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := gammaMultiplier_linear_bound
  simpa only [angularFourierSchwartz_apply] using
    integrable_symbol_mul_schwartz_sq (angularFourierSchwartz f) _
      gammaMultiplier_continuous hC hbound

#print axioms integrable_symbol_mul_schwartz_sq
#print axioms gammaMultiplier_linear_bound
#print axioms integrable_gammaMultiplier

end CertifiedWeil
