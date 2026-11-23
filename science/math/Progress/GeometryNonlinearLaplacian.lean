import GeometryNonlinearPointwise

/-! Pointwise dissipation identity for general twice-smooth vector fields.
No Navier–Stokes solution, vanishing transport, or energy inequality is assumed. -/
open ContDiff InnerProductSpace
open scoped Laplacian

namespace Benchmarks.NSNonlinearLaplacian

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem second_directional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Space → V) (hf : ContDiff ℝ 2 f) (x a b : Space) :
    iteratedFDeriv ℝ 2 f x ![a,b] =
      fderiv ℝ (fun y => fderiv ℝ f y b) x a := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp hf |>.2.2
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply
    (hdf.differentiable (by norm_num) x) (differentiableAt_const b)]
  simp

theorem first_inner_self (u : Space → Space) (hu : ContDiff ℝ 2 u) (x a : Space) :
    fderiv ℝ (fun y => ⟪u y, u y⟫_ℝ) x a =
      2 * ⟪u x, fderiv ℝ u x a⟫_ℝ := by
  rw [fderiv_inner_apply ℝ (hu.differentiable (by norm_num) x)
    (hu.differentiable (by norm_num) x), real_inner_comm (fderiv ℝ u x a)]
  ring

theorem second_inner_self (u : Space → Space) (hu : ContDiff ℝ 2 u) (x a b : Space) :
    iteratedFDeriv ℝ 2 (fun y => ⟪u y, u y⟫_ℝ) x ![a,b] =
      2 * ⟪u x, iteratedFDeriv ℝ 2 u x ![a,b]⟫_ℝ +
      2 * ⟪fderiv ℝ u x a, fderiv ℝ u x b⟫_ℝ := by
  have hud : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp hu |>.2.2
  have hdb : Differentiable ℝ (fun y => fderiv ℝ u y b) :=
    (hud.differentiable (by norm_num)).clm_apply (differentiable_const b)
  rw [second_directional _ (hu.inner ℝ hu)]
  have hfun : (fun y => fderiv ℝ (fun z => ⟪u z, u z⟫_ℝ) y b) =
      fun y => 2 * ⟪u y, fderiv ℝ u y b⟫_ℝ := by
    funext y
    exact first_inner_self u hu y b
  rw [hfun]
  change (fderiv ℝ (fun y => (2 : ℝ) • ⟪u y, fderiv ℝ u y b⟫_ℝ) x) a = _
  rw [fderiv_fun_const_smul ((hu.differentiable (by norm_num) x).inner ℝ (hdb x))]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ (hu.differentiable (by norm_num) x) (hdb x),
    ← second_directional u hu x a b]
  ring

noncomputable def dissipation (u : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2

theorem dissipation_nonneg (u : Space → Space) (x : Space) :
    0 ≤ dissipation u x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem laplacian_inner_self (u : Space → Space) (hu : ContDiff ℝ 2 u) (x : Space) :
    Δ (fun y => ⟪u y, u y⟫_ℝ) x =
      2 * ⟪u x, Δ u x⟫_ℝ + 2 * dissipation u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [second_inner_self u hu]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [inner_sum, real_inner_self_eq_norm_sq, dissipation]

/-- The exact viscosity decomposition of the actual kinetic energy density:
the nonnegative gradient term cannot be discarded from the local balance. -/
theorem laplacian_energyDensity (u : Space → Space) (hu : ContDiff ℝ 2 u) (x : Space) :
    Δ (Benchmarks.NSNonlinear.energyDensity u) x =
      ⟪u x, Δ u x⟫_ℝ + dissipation u x := by
  change Δ ((1 / 2 : ℝ) • (fun y => ⟪u y, u y⟫_ℝ)) x = _
  rw [laplacian_smul _ (hu.inner ℝ hu).contDiffAt, laplacian_inner_self u hu x]
  simp only [smul_eq_mul]
  ring

/-- Full local kinetic-energy identity for any smooth unforced solution.
The nonlinear convective term is retained as flux; dissipation is explicitly
the sum of squared spatial derivatives, with no regularity estimate assumed. -/
theorem local_dissipation_balance {ν : ℝ} {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ 0 v p)
    (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s => Benchmarks.NSNonlinear.energyDensity (fun y => v y s) x)
        (Set.Ici 0) t +
      NavierStokes.divergence (fun y =>
        (Benchmarks.NSNonlinear.energyDensity (fun z => v z t) y + p y t) • v y t) x +
      ν * dissipation (fun y => v y t) x =
      ν * Δ (Benchmarks.NSNonlinear.energyDensity (fun y => v y t)) x := by
  rw [Benchmarks.NSNonlinear.local_energy_balance h x ht,
    laplacian_energyDensity _ ((Benchmarks.NSNonlinear.velocity_space_smooth h ht).of_le
      (by norm_num))]
  ring

/-- Nonnegative viscosity gives the pointwise energy inequality with its
transport and diffusion terms intact. This is not a global smoothness result. -/
theorem local_energy_inequality {ν : ℝ} {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (hν : 0 ≤ ν)
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ 0 v p)
    (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s => Benchmarks.NSNonlinear.energyDensity (fun y => v y s) x)
        (Set.Ici 0) t +
      NavierStokes.divergence (fun y =>
        (Benchmarks.NSNonlinear.energyDensity (fun z => v z t) y + p y t) • v y t) x ≤
      ν * Δ (Benchmarks.NSNonlinear.energyDensity (fun y => v y t)) x := by
  have he := local_dissipation_balance h x ht
  have hn := mul_nonneg hν (dissipation_nonneg (fun y => v y t) x)
  linarith

end Benchmarks.NSNonlinearLaplacian

#print axioms Benchmarks.NSNonlinearLaplacian.second_inner_self
#print axioms Benchmarks.NSNonlinearLaplacian.dissipation_nonneg
#print axioms Benchmarks.NSNonlinearLaplacian.laplacian_inner_self
#print axioms Benchmarks.NSNonlinearLaplacian.laplacian_energyDensity
#print axioms Benchmarks.NSNonlinearLaplacian.local_dissipation_balance
#print axioms Benchmarks.NSNonlinearLaplacian.local_energy_inequality
