import GeometryHigherBalanceTransport
import GeometryHigherBalanceIBP
import GeometryHigherBalanceLaplacianProperties
import GeometryHigherStretching

/-! Exact gradient-energy work at an instant of the genuine Navier–Stokes
equation. Transport and pressure cancel by proved periodic identities; cubic
stretching remains. No solution existence or continuation claim is assumed. -/
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace Benchmarks.NSHigherBalance
open NSViscous (Space basis)
open NSEnergyCube (cube continuous_integrableOn_cube integral_divergence_cube continuous_divergence)
open NSHigherTransport (convection partialField)
open NSHigherIBP (gradientPair)
open NSHigher (cubicStretch)

theorem integral_gradient_convection {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hup : NavierStokes.IsOnePeriodic u)
    (hd : ∀ x, NavierStokes.divergence u x = 0) :
    (∫ x in cube, gradientPair u (convection u) x) = ∫ x in cube, cubicStretch u x := by
  have hw : ∀ i : Fin 3, Continuous (partialField u i) :=
    fun i => (NSHigherTransport.smooth_partial hu i).continuous
  have hc := NSHigherTransport.smooth_convection hu
  have hcder : Continuous (fderiv ℝ (convection u)) := hc.continuous_fderiv (by simp)
  have huder : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hi1 : ∀ i : Fin 3, IntegrableOn
      (fun x => inner ℝ (partialField u i x) (partialField (convection u) i x)) cube := by
    intro i
    exact continuous_integrableOn_cube ((hw i).inner (hcder.clm_apply continuous_const))
  have hi2 : ∀ i : Fin 3, IntegrableOn
      (fun x => inner ℝ (partialField u i x) (fderiv ℝ u x (partialField u i x))) cube := by
    intro i
    exact continuous_integrableOn_cube ((hw i).inner (huder.clm_apply (hw i)))
  change (∫ x in cube, ∑ i : Fin 3,
    inner ℝ (partialField u i x) (partialField (convection u) i x)) =
      ∫ x in cube, ∑ i : Fin 3,
        inner ℝ (partialField u i x) (fderiv ℝ u x (partialField u i x))
  rw [integral_finsetSum _ (fun i _ => hi1 i), integral_finsetSum _ (fun i _ => hi2 i)]
  apply Finset.sum_congr rfl
  intro i hi
  exact NSHigherTransport.integral_partial_convection hu hup hd i

theorem integral_convection_laplacian {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hup : NavierStokes.IsOnePeriodic u)
    (hd : ∀ x, NavierStokes.divergence u x = 0) :
    (∫ x in cube, inner ℝ (convection u x) (Δ u x)) =
      -(∫ x in cube, cubicStretch u x) := by
  rw [NSHigherIBP.integral_cross_laplacian (hu.of_le (by simp))
    ((NSHigherTransport.smooth_convection hu).of_le (by simp))
    hup (NSHigherTransport.periodic_convection hup), integral_gradient_convection hu hup hd]

/-- The actual nonlinear gradient-energy balance. The sign-indefinite cubic
term cannot be removed by the lower-order kinetic-energy cancellation. -/
theorem instantaneous_gradient_balance (ν : ℝ) (u a : Space → Space) (p : Space → ℝ)
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ 1 a) (hp : ContDiff ℝ 1 p)
    (hup : NavierStokes.IsOnePeriodic u) (hap : NavierStokes.IsOnePeriodic a)
    (hpp : NavierStokes.IsOnePeriodic p)
    (hd : ∀ x, NavierStokes.divergence u x = 0)
    (hPDE : ∀ x, a x + fderiv ℝ u x (u x) = ν • Δ u x - gradient p x) :
    (∫ x in cube, gradientPair u a x) + ν * (∫ x in cube, ‖Δ u x‖ ^ 2) =
      -(∫ x in cube, cubicStretch u x) := by
  have hLs := NSHigherLaplacian.laplacian_smooth hu
  have hLp := NSHigherLaplacian.laplacian_periodic hu hup
  have hLd := NSHigherLaplacian.laplacian_divergence_free hu hd
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  let flux : Space → Space := fun x => p x • Δ u x
  have hf : ContDiff ℝ 1 flux := hp.smul (hLs.of_le (by simp))
  have hfp : NavierStokes.IsOnePeriodic flux := by
    intro x i
    simp only [flux, hpp x i, hLp x i]
  have hfzero := integral_divergence_cube flux hf hfp
  have hiD : IntegrableOn (fun x => ‖Δ u x‖ ^ 2) cube :=
    continuous_integrableOn_cube (hLs.continuous.norm.pow 2)
  have hiC := continuous_integrableOn_cube
    (NSHigherIBP.cross_laplacian_work_continuous hu2
      ((NSHigherTransport.smooth_convection hu).of_le (by simp)))
  have hiF := continuous_integrableOn_cube (continuous_divergence flux hf)
  have he : (fun x => inner ℝ (a x) (Δ u x)) =
      fun x => ν * ‖Δ u x‖ ^ 2 - inner ℝ (convection u x) (Δ u x) -
        NavierStokes.divergence flux x := by
    funext x
    have hflux : NavierStokes.divergence flux x = inner ℝ (gradient p x) (Δ u x) := by
      rw [NSNonlinear.pressure_flux_divergence
        (hLs.differentiable (by simp) x) (hp.differentiable (by norm_num) x) (hLd x)]
      exact real_inner_comm _ _
    have h := congrArg (fun w => inner ℝ w (Δ u x)) (hPDE x)
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h
    rw [hflux]
    change inner ℝ (a x) (Δ u x) =
      ν * ‖Δ u x‖ ^ 2 - inner ℝ (fderiv ℝ u x (u x)) (Δ u x) -
        inner ℝ (gradient p x) (Δ u x)
    linarith
  have hi := congrArg (fun f : Space → ℝ => ∫ x in cube, f x) he
  have hiS : IntegrableOn (fun x => ν * ‖Δ u x‖ ^ 2 -
      inner ℝ (convection u x) (Δ u x)) cube := (hiD.const_mul ν).sub hiC
  rw [integral_sub hiS hiF,
    integral_sub (hiD.const_mul ν) hiC, integral_const_mul, hfzero,
    NSHigherIBP.integral_cross_laplacian hu2 ha hup hap,
    integral_convection_laplacian hu hup hd] at hi
  linarith

end Benchmarks.NSHigherBalance

#print axioms Benchmarks.NSHigherBalance.integral_gradient_convection
#print axioms Benchmarks.NSHigherBalance.integral_convection_laplacian
#print axioms Benchmarks.NSHigherBalance.instantaneous_gradient_balance
