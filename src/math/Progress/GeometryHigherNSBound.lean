import GeometryHigherLocal
import GeometryHigherBalanceStatic
import GeometryHigherBalanceHessian
import GeometryHigherTimeEnergy
import GeometryHigherEstimate
import GeometryHigherControl

/-! Actual gradient energy and conditional strain control for an existing local
smooth periodic NS solution. No global solution or continuation theorem is
assumed. The finite accumulated strain bound is an explicit unresolved input. -/
open Set MeasureTheory ContDiff InnerProductSpace
open scoped Laplacian

namespace Benchmarks.NSHigherEquation
open NSViscous (Space)
open NSEnergyCube (cube)
open NSHigherLocal (Solution)
open NSHigherTime (gradientEnergy)
open NSHigher (cubicStretch CompressionBound)

noncomputable def laplaceDissipation (v : Space → ℝ → Space) (t : ℝ) : ℝ :=
  ∫ x in cube, ‖Δ (fun y => v y t) x‖ ^ 2

noncomputable def gradientRate (ν : ℝ) (v : Space → ℝ → Space) (t : ℝ) : ℝ :=
  -ν * laplaceDissipation v t - ∫ x in cube, cubicStretch (fun y => v y t) x

theorem gradient_energy_hasDerivAt {ν v p S} (h : Solution ν v p S)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (gradientEnergy v) (gradientRate ν v t) t := by
  have hd := NSHigherTime.gradientEnergy_hasDerivAt_on h.time_open h.velocity_smooth ht
  have ha := NSHigherTimeMixed.time_derivative_space_smooth_on
    h.time_open h.velocity_smooth ht
  have hb := NSHigherBalance.instantaneous_gradient_balance ν
    (fun x => v x t) (fun x => deriv (v x) t) (fun x => p x t)
    (h.velocity_space_smooth ht) (ha.of_le (by simp))
    ((h.pressure_space_smooth ht).of_le (by simp))
    (h.velocity_periodic t ht)
    (NSHigherTime.acceleration_periodic_on h.time_open h.velocity_periodic ht)
    (h.pressure_periodic t ht) (h.divergence_free t ht) (h.equation t ht)
  have he : (∫ x in cube, NSHigherIBP.gradientPair
      (fun y => v y t) (fun y => deriv (v y) t) x) = gradientRate ν v t := by
    unfold gradientRate laplaceDissipation
    linarith
  change HasDerivAt (gradientEnergy v)
    (∫ x in cube, NSHigherIBP.gradientPair
      (fun y => v y t) (fun y => deriv (v y) t) x) t at hd
  rwa [he] at hd

/-- Exact gradient-energy equation for the actual PDE, including its
sign-indefinite nonlinear stretching term. -/
theorem gradient_energy_balance {ν v p S} (h : Solution ν v p S)
    {t : ℝ} (ht : t ∈ S) :
    deriv (gradientEnergy v) t + ν * laplaceDissipation v t =
      -(∫ x in cube, cubicStretch (fun y => v y t) x) := by
  rw [(gradient_energy_hasDerivAt h ht).deriv]
  unfold gradientRate
  ring

/-- The same identity with the full squared spatial Hessian as the viscous
dissipation, using proved periodic integration by parts. -/
theorem gradient_energy_hessian_balance {ν v p S} (h : Solution ν v p S)
    {t : ℝ} (ht : t ∈ S) :
    deriv (gradientEnergy v) t + ν *
      (∫ x in cube, NSHigherHessian.hessianDissipation (fun y => v y t) x) =
      -(∫ x in cube, cubicStretch (fun y => v y t) x) := by
  have he := NSHigherHessian.integral_laplacian_sq_eq_hessian
    (h.velocity_space_smooth ht) (h.velocity_periodic t ht)
  have hb := gradient_energy_balance h ht
  simpa only [laplaceDissipation, he] using hb

theorem laplaceDissipation_nonneg (v : Space → ℝ → Space) (t : ℝ) :
    0 ≤ laplaceDissipation v t := integral_nonneg (fun x => sq_nonneg _)

theorem gradient_rate_bound {ν v p S} (h : Solution ν v p S)
    {t K : ℝ} (ht : t ∈ S)
    (hK : ∀ x ∈ cube, CompressionBound (fderiv ℝ (fun y => v y t) x) K) :
    gradientRate ν v t + ν * laplaceDissipation v t ≤ 2 * K * gradientEnergy v t := by
  calc
    gradientRate ν v t + ν * laplaceDissipation v t
      = -(∫ x in cube, cubicStretch (fun y => v y t) x) := by unfold gradientRate; ring
    _ ≤ K * ∫ x in cube, NSViscous.dissipation (fun y => v y t) x :=
      NSHigher.integral_neg_cubic_le ((h.velocity_space_smooth ht).of_le (by simp)) hK
    _ = 2 * K * gradientEnergy v t := by
      rw [NSHigherTime.gradientEnergy_eq_half_integral]
      ring

/-- Conditional gradient control on any closed interval strictly inside the
local solution's open time domain. The coefficient 2 comes from the exact
half-gradient-energy normalization, not a dimensional overestimate. -/
theorem gradient_control {ν v p S} (h : Solution ν v p S) (hν : 0 ≤ ν)
    {a b : ℝ} (hab : a ≤ b) (hwindow : Icc a b ⊆ S) {K : ℝ → ℝ}
    (hK : ContinuousOn K (Icc a b))
    (hstrain : ∀ t ∈ Ioo a b, ∀ x ∈ cube,
      CompressionBound (fderiv ℝ (fun y => v y t) x) (K t)) :
    ∀ t ∈ Icc a b, gradientEnergy v t ≤
      gradientEnergy v a * Real.exp (2 * ∫ s in a..t, K s) := by
  apply NSHigherControl.dissipative_rate_bound hab hν hK
    (Y' := gradientRate ν v) (D := laplaceDissipation v)
  · intro t ht
    exact (gradient_energy_hasDerivAt h (hwindow ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact gradient_energy_hasDerivAt h (hwindow ⟨ht.1.le, ht.2.le⟩)
  · intro t ht
    exact laplaceDissipation_nonneg v t
  · intro t ht
    exact gradient_rate_bound h (hwindow ⟨ht.1.le, ht.2.le⟩) (hstrain t ht)

theorem gradient_control_of_strain_norm {ν v p S} (h : Solution ν v p S)
    (hν : 0 ≤ ν) {a b : ℝ} (hab : a ≤ b) (hwindow : Icc a b ⊆ S)
    {K : ℝ → ℝ} (hK : ContinuousOn K (Icc a b))
    (hstrain : ∀ t ∈ Ioo a b, ∀ x ∈ cube,
      ‖NSHigher.strain (fderiv ℝ (fun y => v y t) x)‖ ≤ K t) :
    ∀ t ∈ Icc a b, gradientEnergy v t ≤
      gradientEnergy v a * Real.exp (2 * ∫ s in a..t, K s) :=
  gradient_control h hν hab hwindow hK (fun t ht x hx =>
    NSHigher.compressionBound_of_strain_norm (hstrain t ht x hx))

/-- A finite accumulated compression bound controls gradient energy on the
whole interval. Establishing that bound independently of approaching a
possible terminal time, and a local existence/continuation theorem, remain
separate obligations. -/
theorem gradient_uniform_bound {ν v p S} (h : Solution ν v p S) (hν : 0 ≤ ν)
    {a b M : ℝ} (hab : a ≤ b) (hwindow : Icc a b ⊆ S) {K : ℝ → ℝ}
    (hK : ContinuousOn K (Icc a b))
    (hstrain : ∀ t ∈ Ioo a b, ∀ x ∈ cube,
      CompressionBound (fderiv ℝ (fun y => v y t) x) (K t))
    (hacc : ∀ t ∈ Icc a b, (∫ s in a..t, K s) ≤ M) :
    ∀ t ∈ Icc a b, gradientEnergy v t ≤ gradientEnergy v a * Real.exp (2 * M) := by
  intro t ht
  apply (gradient_control h hν hab hwindow hK hstrain t ht).trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hacc t ht) (by norm_num)))
    (NSHigherTime.gradientEnergy_nonneg v a)

end Benchmarks.NSHigherEquation

#print axioms Benchmarks.NSHigherEquation.gradient_energy_hasDerivAt
#print axioms Benchmarks.NSHigherEquation.gradient_energy_balance
#print axioms Benchmarks.NSHigherEquation.gradient_energy_hessian_balance
#print axioms Benchmarks.NSHigherEquation.gradient_rate_bound
#print axioms Benchmarks.NSHigherEquation.gradient_control
#print axioms Benchmarks.NSHigherEquation.gradient_control_of_strain_norm
#print axioms Benchmarks.NSHigherEquation.gradient_uniform_bound
