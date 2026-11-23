import NavierStokesDefinitions

/-! Pointwise viscous energy identity for arbitrary smooth vector fields.
No vanishing convection or special solution ansatz is imposed. -/
open ContDiff InnerProductSpace
open scoped Laplacian

namespace Benchmarks.NSViscous

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def basis (i : Fin 3) : Space := EuclideanSpace.single i 1
noncomputable def fluxComponent (u : Space → Space) (i : Fin 3) (x : Space) : ℝ :=
  inner ℝ (u x) (fderiv ℝ u x (basis i))
noncomputable def viscousFlux (u : Space → Space) (x : Space) : Space :=
  ∑ i : Fin 3, fluxComponent u i x • basis i
noncomputable def dissipation (u : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, ‖fderiv ℝ u x (basis i)‖ ^ 2

theorem fluxComponent_differentiable {u : Space → Space} (hu : ContDiff ℝ 2 u)
    (i : Fin 3) : Differentiable ℝ (fluxComponent u i) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (hu.differentiable (by norm_num)).inner ℝ
    (hd.differentiable (by norm_num) |>.clm_apply (differentiable_const _))

theorem fluxComponent_deriv {u : Space → Space} (hu : ContDiff ℝ 2 u)
    (i : Fin 3) (x : Space) :
    fderiv ℝ (fluxComponent u i) x (basis i) =
      inner ℝ (u x) (iteratedFDeriv ℝ 2 u x ![basis i, basis i]) +
      ‖fderiv ℝ u x (basis i)‖ ^ 2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hdu := (hu.differentiable (by norm_num)) x
  have hdd := (hd.differentiable (by norm_num)) x
  unfold fluxComponent
  rw [fderiv_inner_apply ℝ hdu (hdd.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hdd (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply, real_inner_self_eq_norm_sq]

theorem divergence_scalar_basis {f : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    NavierStokes.divergence (fun y => f y • basis i) x = fderiv ℝ f x (basis i) := by
  rw [NavierStokes.divergence, (hf.hasFDerivAt.smul_const (basis i)).fderiv]
  change LinearMap.trace ℝ Space ((fderiv ℝ f x).toLinearMap.smulRight (basis i)) = _
  exact LinearMap.trace_smulRight _ _

theorem viscous_flux_divergence {u : Space → Space} (hu : ContDiff ℝ 2 u) (x : Space) :
    NavierStokes.divergence (viscousFlux u) x =
      inner ℝ (u x) (Δ u x) + dissipation u x := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y => fluxComponent u i y • basis i) x :=
    fun i => (fluxComponent_differentiable hu i x).smul_const _
  have he : NavierStokes.divergence (viscousFlux u) x =
      ∑ i : Fin 3, fderiv ℝ (fluxComponent u i) x (basis i) := by
    unfold viscousFlux NavierStokes.divergence
    rw [fderiv_fun_sum (fun i _ => hd i)]
    simp only [ContinuousLinearMap.toLinearMap_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact divergence_scalar_basis (fluxComponent_differentiable hu i x) i
  rw [he]
  simp_rw [fluxComponent_deriv hu]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ),
    inner_sum]
  simp [basis, EuclideanSpace.basisFun_apply]

theorem viscousFlux_contDiff_one {u : Space → Space} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (viscousFlux u) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  unfold viscousFlux fluxComponent
  exact ContDiff.sum (fun i _ =>
    ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).inner ℝ
      (hd.clm_apply contDiff_const)).smul contDiff_const)

theorem viscousFlux_smooth {u : Space → Space} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (viscousFlux u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  unfold viscousFlux fluxComponent
  exact ContDiff.sum (fun i _ =>
    (hu.inner ℝ (hd.clm_apply contDiff_const)).smul contDiff_const)

/-- The derivative of a translated periodic field agrees at the two faces;
this uses equality of whole functions, not an assumed boundary derivative. -/
theorem fderiv_one_periodic {u : Space → Space}
    (hp : NavierStokes.IsOnePeriodic u) : NavierStokes.IsOnePeriodic (fderiv ℝ u) := by
  intro x i
  have he : (fun y : Space => u (y + EuclideanSpace.single i 1)) = u :=
    funext (fun y => hp y i)
  have hh := congrArg (fun f : Space → Space => fderiv ℝ f x) he
  simpa only [fderiv_comp_add_right] using hh

theorem viscousFlux_periodic {u : Space → Space}
    (hp : NavierStokes.IsOnePeriodic u) : NavierStokes.IsOnePeriodic (viscousFlux u) := by
  intro x i
  simp only [viscousFlux, fluxComponent, hp x i, fderiv_one_periodic hp x i]

theorem dissipation_nonneg (u : Space → Space) (x : Space) : 0 ≤ dissipation u x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem dissipation_continuous {u : Space → Space} (hu : ContDiff ℝ 1 u) :
    Continuous (dissipation u) := by
  unfold dissipation
  exact continuous_finset_sum _ (fun i _ =>
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)

/-- The viscous work is continuous already at C² regularity. -/
theorem laplacian_work_continuous {u : Space → Space} (hu : ContDiff ℝ 2 u) :
    Continuous (fun x => inner ℝ (u x) (Δ u x)) := by
  have hd : Continuous (NavierStokes.divergence (viscousFlux u)) := by
    have he : NavierStokes.divergence (viscousFlux u) = fun x =>
        ∑ i : Fin 3, (fderiv ℝ (viscousFlux u) x (basis i)) i := by
      funext x
      rw [NavierStokes.divergence, LinearMap.trace_eq_matrix_trace ℝ
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp [Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, basis]
    rw [he]
    apply continuous_finset_sum
    intro i hi
    exact (EuclideanSpace.proj i).continuous.comp
      (((viscousFlux_contDiff_one hu).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have he : (fun x => inner ℝ (u x) (Δ u x)) =
      fun x => NavierStokes.divergence (viscousFlux u) x - dissipation u x := by
    funext x
    rw [viscous_flux_divergence hu]
    ring
  rw [he]
  exact hd.sub (dissipation_continuous (hu.of_le (by norm_num)))

end Benchmarks.NSViscous

#print axioms Benchmarks.NSViscous.viscous_flux_divergence
#print axioms Benchmarks.NSViscous.viscousFlux_contDiff_one
#print axioms Benchmarks.NSViscous.viscousFlux_smooth
#print axioms Benchmarks.NSViscous.fderiv_one_periodic
#print axioms Benchmarks.NSViscous.viscousFlux_periodic
#print axioms Benchmarks.NSViscous.dissipation_nonneg
#print axioms Benchmarks.NSViscous.dissipation_continuous
#print axioms Benchmarks.NSViscous.laplacian_work_continuous
