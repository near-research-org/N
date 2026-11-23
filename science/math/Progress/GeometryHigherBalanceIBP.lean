import GeometryNonlinearEnergyCube
import GeometryNonlinearEnergyViscous

/-! Cross integration by parts for the actual periodic vector Laplacian.
The boundary cancellation is proved using periodicity; neither field is
assumed to solve a PDE or to have vanishing nonlinear transport. -/
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace Benchmarks.NSHigherIBP
open NSViscous (Space basis)
open NSEnergyCube (cube integral_divergence_cube continuous_integrableOn_cube
  continuous_divergence)

noncomputable def gradientPair (u a : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, inner ℝ (fderiv ℝ u x (basis i)) (fderiv ℝ a x (basis i))

noncomputable def fluxComponent (u a : Space → Space) (i : Fin 3) (x : Space) : ℝ :=
  inner ℝ (a x) (fderiv ℝ u x (basis i))

noncomputable def crossFlux (u a : Space → Space) (x : Space) : Space :=
  ∑ i : Fin 3, fluxComponent u a i x • basis i

theorem fluxComponent_contDiff_one {u a : Space → Space}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 1 a) (i : Fin 3) :
    ContDiff ℝ 1 (fluxComponent u a i) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact ha.inner ℝ (hd.clm_apply contDiff_const)

theorem fluxComponent_deriv {u a : Space → Space}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 1 a) (i : Fin 3) (x : Space) :
    fderiv ℝ (fluxComponent u a i) x (basis i) =
      inner ℝ (a x) (iteratedFDeriv ℝ 2 u x ![basis i, basis i]) +
      inner ℝ (fderiv ℝ u x (basis i)) (fderiv ℝ a x (basis i)) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda := (ha.differentiable (by norm_num)) x
  have hdd := (hd.differentiable (by norm_num)) x
  unfold fluxComponent
  rw [fderiv_inner_apply ℝ hda (hdd.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hdd (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply, real_inner_comm]

theorem cross_flux_divergence {u a : Space → Space}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 1 a) (x : Space) :
    NavierStokes.divergence (crossFlux u a) x =
      inner ℝ (a x) (Δ u x) + gradientPair u a x := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y => fluxComponent u a i y • basis i) x :=
    fun i => ((fluxComponent_contDiff_one hu ha i).differentiable (by norm_num) x).smul_const _
  have he : NavierStokes.divergence (crossFlux u a) x =
      ∑ i : Fin 3, fderiv ℝ (fluxComponent u a i) x (basis i) := by
    unfold crossFlux NavierStokes.divergence
    rw [fderiv_fun_sum (fun i _ => hd i)]
    simp only [ContinuousLinearMap.toLinearMap_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact NSViscous.divergence_scalar_basis
      ((fluxComponent_contDiff_one hu ha i).differentiable (by norm_num) x) i
  rw [he]
  simp_rw [fluxComponent_deriv hu ha]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ),
    inner_sum]
  simp [basis, EuclideanSpace.basisFun_apply]

theorem crossFlux_contDiff_one {u a : Space → Space}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (crossFlux u a) := by
  unfold crossFlux
  exact ContDiff.sum (fun i _ => (fluxComponent_contDiff_one hu ha i).smul contDiff_const)

theorem crossFlux_periodic {u a : Space → Space}
    (hu : NavierStokes.IsOnePeriodic u) (ha : NavierStokes.IsOnePeriodic a) :
    NavierStokes.IsOnePeriodic (crossFlux u a) := by
  intro x i
  simp only [crossFlux, fluxComponent, ha x i, NSViscous.fderiv_one_periodic hu x i]

theorem gradientPair_continuous {u a : Space → Space}
    (hu : ContDiff ℝ 1 u) (ha : ContDiff ℝ 1 a) : Continuous (gradientPair u a) := by
  unfold gradientPair
  exact continuous_finset_sum _ (fun i _ =>
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem cross_laplacian_work_continuous {u a : Space → Space}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 1 a) :
    Continuous (fun x => inner ℝ (a x) (Δ u x)) := by
  have he : (fun x => inner ℝ (a x) (Δ u x)) =
      fun x => NavierStokes.divergence (crossFlux u a) x - gradientPair u a x := by
    funext x
    rw [cross_flux_divergence hu ha]
    ring
  rw [he]
  exact (continuous_divergence _ (crossFlux_contDiff_one hu ha)).sub
    (gradientPair_continuous (hu.of_le (by norm_num)) ha)

/-- The gradient pairing is transferred from the acceleration/test field to
the actual vector Laplacian without postulating a boundary cancellation. -/
theorem integral_cross_laplacian {u a : Space → Space}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 1 a)
    (hup : NavierStokes.IsOnePeriodic u) (hap : NavierStokes.IsOnePeriodic a) :
    (∫ x in cube, inner ℝ (a x) (Δ u x)) =
      -(∫ x in cube, gradientPair u a x) := by
  have hiw := continuous_integrableOn_cube (cross_laplacian_work_continuous hu ha)
  have hig := continuous_integrableOn_cube (gradientPair_continuous (hu.of_le (by norm_num)) ha)
  have hz := integral_divergence_cube _ (crossFlux_contDiff_one hu ha)
    (crossFlux_periodic hup hap)
  have he : NavierStokes.divergence (crossFlux u a) =
      fun x => inner ℝ (a x) (Δ u x) + gradientPair u a x :=
    funext (cross_flux_divergence hu ha)
  rw [he, integral_add hiw hig] at hz
  linarith

end Benchmarks.NSHigherIBP

#print axioms Benchmarks.NSHigherIBP.cross_flux_divergence
#print axioms Benchmarks.NSHigherIBP.crossFlux_periodic
#print axioms Benchmarks.NSHigherIBP.gradientPair_continuous
#print axioms Benchmarks.NSHigherIBP.cross_laplacian_work_continuous
#print axioms Benchmarks.NSHigherIBP.integral_cross_laplacian
