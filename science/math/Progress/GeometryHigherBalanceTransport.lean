import GeometryNonlinearEnergy

/-! The part of differentiated convection that is transported cancels under
periodic incompressible integration. The remaining cubic stretching term is
retained explicitly. No vanishing nonlinearity is assumed. -/
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace Benchmarks.NSHigherTransport
open NSViscous (Space basis)
open NSEnergyCube (cube integral_divergence_cube continuous_integrableOn_cube)
open NSNonlinear (energyDensity)

theorem integral_advected_energy_zero (u w : Space → Space)
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (hup : NavierStokes.IsOnePeriodic u) (hwp : NavierStokes.IsOnePeriodic w)
    (hdiv : ∀ x, NavierStokes.divergence u x = 0) :
    (∫ x in cube, inner ℝ (w x) (fderiv ℝ w x (u x))) = 0 := by
  have hflux : NavierStokes.IsOnePeriodic (fun x => energyDensity w x • u x) := by
    intro x i
    simp only [energyDensity, hup x i, hwp x i]
  have heq : (fun x => inner ℝ (w x) (fderiv ℝ w x (u x))) =
      NavierStokes.divergence (fun x => energyDensity w x • u x) := by
    funext x
    rw [NSNonlinear.divergence_smul_fun
      (hu.differentiable (by norm_num) x)
      (NSNonlinear.differentiable_energy (hw.differentiable (by norm_num) x)),
      NSNonlinear.fderiv_energy (hw.differentiable (by norm_num) x),
      hdiv x, mul_zero, add_zero]
  rw [heq]
  exact integral_divergence_cube _ ((NSEnergy.smooth_energy hw).smul hu) hflux

noncomputable def partialField (u : Space → Space) (i : Fin 3) (x : Space) : Space :=
  fderiv ℝ u x (basis i)

theorem smooth_partial {u : Space → Space} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (partialField u i) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem periodic_partial {u : Space → Space}
    (hup : NavierStokes.IsOnePeriodic u) (i : Fin 3) :
    NavierStokes.IsOnePeriodic (partialField u i) := by
  intro x j
  simp only [partialField, NSViscous.fderiv_one_periodic hup x j]

noncomputable def convection (u : Space → Space) (x : Space) : Space :=
  fderiv ℝ u x (u x)

theorem smooth_convection {u : Space → Space} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (convection u) :=
  (hu.fderiv_right (by simp)).clm_apply hu

theorem periodic_convection {u : Space → Space}
    (hup : NavierStokes.IsOnePeriodic u) :
    NavierStokes.IsOnePeriodic (convection u) := by
  intro x j
  simp only [convection, NSViscous.fderiv_one_periodic hup x j, hup x j]

/-- Differentiating convection creates both a transported derivative and a
cubic stretching contribution. Mixed derivatives commute by actual C² regularity. -/
theorem partial_convection {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (i : Fin 3) (x : Space) :
    partialField (convection u) i x =
      fderiv ℝ (partialField u i) x (u x) + fderiv ℝ u x (partialField u i x) := by
  have hud := hu.differentiable (by simp) x
  have hcd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hdd := hcd.differentiable (by simp) x
  unfold partialField convection
  rw [fderiv_clm_apply hdd hud, fderiv_clm_apply hdd (differentiableAt_const _)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const, ContinuousLinearMap.zero_apply, map_zero, add_zero]
  rw [hu.contDiffAt.isSymmSndFDerivAt (by simp) (basis i) (u x)]
  simp [add_comm]

/-- The integrated derivative-convection work contains precisely stretching;
transport of each derivative's own energy cancels, even for interacting fields. -/
theorem integral_partial_convection {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hup : NavierStokes.IsOnePeriodic u)
    (hdiv : ∀ x, NavierStokes.divergence u x = 0) (i : Fin 3) :
    (∫ x in cube, inner ℝ (partialField u i x) (partialField (convection u) i x)) =
      ∫ x in cube, inner ℝ (partialField u i x) (fderiv ℝ u x (partialField u i x)) := by
  have hw := smooth_partial hu i
  have htransport := integral_advected_energy_zero u (partialField u i)
    (hu.of_le (by simp)) (hw.of_le (by simp)) hup (periodic_partial hup i) hdiv
  have hi1 := continuous_integrableOn_cube
    (hw.continuous.inner ((hw.continuous_fderiv (by simp)).clm_apply hu.continuous))
  have hi2 := continuous_integrableOn_cube
    (hw.continuous.inner ((hu.continuous_fderiv (by simp)).clm_apply hw.continuous))
  have he : (fun x => inner ℝ (partialField u i x) (partialField (convection u) i x)) =
      fun x => inner ℝ (partialField u i x) (fderiv ℝ (partialField u i) x (u x)) +
        inner ℝ (partialField u i x) (fderiv ℝ u x (partialField u i x)) := by
    funext x
    rw [partial_convection hu i x, inner_add_right]
  rw [he, integral_add hi1 hi2, htransport, zero_add]

end Benchmarks.NSHigherTransport

#print axioms Benchmarks.NSHigherTransport.integral_advected_energy_zero
#print axioms Benchmarks.NSHigherTransport.partial_convection
#print axioms Benchmarks.NSHigherTransport.integral_partial_convection
