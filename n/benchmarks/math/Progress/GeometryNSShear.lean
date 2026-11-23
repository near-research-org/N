import NavierStokesDefinitions

/-!
An exact nonconstant periodic solution to the existing Navier–Stokes benchmark:
`v(x,t) = exp(-ν(2π)²t) sin(2π x₁) e₀`, with zero pressure and forcing.
All spatial/time derivatives, the initial condition, and the initial-time
smoothness requirements are checked. This is an admissible solution family,
not a proof for arbitrary initial data or an empirical prediction from FTN.
-/

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry
open scoped Laplacian

namespace Benchmarks.NSShear

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def e : Space := EuclideanSpace.single 0 1
noncomputable def P : Space →L[ℝ] ℝ := EuclideanSpace.proj 1
noncomputable def wave (k : ℝ) (x : Space) : ℝ := Real.sin (k * x 1)

theorem hasFDerivAt_wave (k : ℝ) (x : Space) :
    HasFDerivAt (wave k) (Real.cos (k * x 1) • (k • P)) x := by
  exact ((P.hasFDerivAt).const_mul k).sin

theorem fderiv_wave (k : ℝ) :
    fderiv ℝ (wave k) = fun x => Real.cos (k * x 1) • (k • P) := by
  funext x
  exact (hasFDerivAt_wave k x).fderiv

theorem second_wave (k : ℝ) (x a b : Space) :
    iteratedFDeriv ℝ 2 (wave k) x ![a,b] =
      -(k ^ 2) * wave k x * a 1 * b 1 := by
  rw [iteratedFDeriv_two_apply, fderiv_wave]
  change (fderiv ℝ (fun y => Real.cos (k * P y) • (k • P)) x) a b = _
  have h := (((P.hasFDerivAt (x := x)).const_mul k).cos).smul_const (k • P)
  rw [h.fderiv]
  simp [P, wave]
  ring

theorem laplacian_wave (k : ℝ) (x : Space) :
    Δ (wave k) x = -(k ^ 2) * wave k x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (wave k) (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [second_wave]
  simp [EuclideanSpace.basisFun_apply, Fin.sum_univ_succ]

theorem smooth_wave (k : ℝ) : ContDiff ℝ ∞ (wave k) := by
  unfold wave
  have h : ContDiff ℝ ∞ (fun x => k * P x) := contDiff_const.mul P.contDiff
  exact h.sin

noncomputable def field (k : ℝ) (x : Space) : Space := wave k x • e

theorem fderiv_field (k : ℝ) (x : Space) :
    fderiv ℝ (field k) x = (Real.cos (k*x 1) • (k • P)).smulRight e := by
  exact ((hasFDerivAt_wave k x).smul_const e).fderiv

theorem field_div_free (k : ℝ) (x : Space) : NavierStokes.divergence (field k) x = 0 := by
  rw [NavierStokes.divergence, fderiv_field]
  change LinearMap.trace ℝ Space (((Real.cos (k*x 1) • (k • P)).toLinearMap).smulRight e) = 0
  rw [LinearMap.trace_smulRight]
  simp [P,e]

theorem field_transport_zero (k : ℝ) (x : Space) :
    fderiv ℝ (field k) x (field k x) = 0 := by
  rw [fderiv_field]
  simp [field,P,e]

theorem laplacian_field (k : ℝ) (x : Space) :
    Δ (field k) x = -(k^2) • field k x := by
  have h : ContDiffAt ℝ 2 (wave k) x :=
    (smooth_wave k).contDiffAt.of_le (by norm_num)
  have he := h.laplacian_CLM_comp_left (l := (ContinuousLinearMap.id ℝ ℝ).smulRight e)
  change Δ (field k) x = (Δ (wave k) x) • e at he
  rw [laplacian_wave] at he
  simpa [field,smul_smul] using he

theorem smooth_field (k : ℝ) : ContDiff ℝ ∞ (field k) :=
  (smooth_wave k).smul contDiff_const

theorem field_periodic : NavierStokes.IsOnePeriodic (field (2 * Real.pi)) := by
  intro x i
  by_cases hi : i = 1
  · subst i
    simp [field,wave,mul_add,Real.sin_add_two_pi]
  · have hi' : (1 : Fin 3) ≠ i := Ne.symm hi
    simp [field,wave,hi']

noncomputable def velocity (ν k : ℝ) (x : Space) (t : ℝ) : Space :=
  Real.exp (-ν * k^2 * t) • field k x

theorem velocity_time_deriv (ν k : ℝ) (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (velocity ν k x) (Ici 0) t =
      (-ν * k^2 * Real.exp (-ν * k^2 * t)) • field k x := by
  have h := (((hasDerivAt_id t).const_mul (-ν * k^2)).exp).smul_const (field k x)
  change derivWithin (fun s => Real.exp (-ν * k^2 * s) • field k x) (Ici 0) t = _
  simpa only [id_eq, mul_one, mul_comm] using h.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht)

theorem velocity_transport_zero (ν k : ℝ) (x : Space) (t : ℝ) :
    fderiv ℝ (fun y => velocity ν k y t) x (velocity ν k x t) = 0 := by
  have hd : DifferentiableAt ℝ (field k) x := (smooth_field k).differentiable (by norm_num) x
  simp only [velocity]
  rw [fderiv_fun_const_smul hd]
  simp only [ContinuousLinearMap.smul_apply, map_smul, field_transport_zero, smul_zero]

theorem velocity_laplacian (ν k : ℝ) (x : Space) (t : ℝ) :
    Δ (fun y => velocity ν k y t) x =
      Real.exp (-ν*k^2*t) • (-(k^2) • field k x) := by
  exact (laplacian_smul (Real.exp (-ν*k^2*t))
    ((smooth_field k).contDiffAt.of_le (by norm_num))).trans
    (by rw [laplacian_field])

theorem shear_solution (ν : ℝ) :
    NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν
      (field (2*Real.pi)) 0 (velocity ν (2*Real.pi)) (fun _ _ => 0) where
  navier_stokes := by
    intro x t ht
    rw [velocity_time_deriv ν (2*Real.pi) x ht, velocity_transport_zero,
      velocity_laplacian]
    simp only [add_zero, gradient_fun_const, sub_zero, Pi.zero_apply]
    simp only [smul_smul]
    congr 1
    ring
  div_free := by
    intro x t ht
    change NavierStokes.divergence
      (fun y => Real.exp (-ν*(2*Real.pi)^2*t) • field (2*Real.pi) y) x = 0
    rw [NavierStokes.divergence_smul _
      ((smooth_field _).differentiable (by norm_num) x), field_div_free, mul_zero]
  initial_condition := by intro x; simp [velocity]
  velocity_smooth := by
    apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun z : Space × ℝ =>
      Real.exp (-ν*(2*Real.pi)^2*z.2) • field (2*Real.pi) z.1)
    exact ((contDiff_const.mul contDiff_snd).exp).smul ((smooth_field _).comp contDiff_fst)
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity := by
    intro t ht x i
    simp only [velocity, field_periodic x i]
  isOnePeriodic_pressure := fun _ _ _ _ => rfl

theorem shear_initial_admissible :
    NavierStokes.InitialVelocityConditionPeriodic (field (2*Real.pi)) where
  div_free := field_div_free _
  smooth := smooth_field _
  isOnePeriodic := field_periodic

theorem shear_nonconstant : ∃ x y, field (2*Real.pi) x ≠ field (2*Real.pi) y := by
  refine ⟨0, EuclideanSpace.single 1 (1/4), ?_⟩
  intro h
  have he := congrArg (fun v : Space => v 0) h
  have hp : 2 * Real.pi * (1/4) = Real.pi / 2 := by ring
  norm_num [field,wave,e,hp] at he

theorem exists_nonconstant_periodic_solution (ν : ℝ) :
    ∃ u₀ : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u₀ ∧
      (∃ x y, u₀ x ≠ u₀ y) ∧
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p :=
  ⟨field (2*Real.pi), shear_initial_admissible, shear_nonconstant,
    velocity ν (2*Real.pi), (fun _ _ => 0), shear_solution ν⟩

end Benchmarks.NSShear

#print axioms Benchmarks.NSShear.laplacian_wave
#print axioms Benchmarks.NSShear.field_div_free
#print axioms Benchmarks.NSShear.field_transport_zero
#print axioms Benchmarks.NSShear.laplacian_field
#print axioms Benchmarks.NSShear.shear_solution
#print axioms Benchmarks.NSShear.exists_nonconstant_periodic_solution
