import NavierStokesDefinitions

/-! Local energy transport for arbitrary differentiable velocity fields.
The convective term is retained: no shear or zero-transport ansatz is imposed.
These are consequences of the stated PDE, not a derivation of it from FTN. -/
open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace Benchmarks.NSNonlinear

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def energyDensity (u : Space → Space) (x : Space) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (u x) (u x)

theorem divergence_smul_fun {u : Space → Space} {f : Space → ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f x) :
    NavierStokes.divergence (fun y => f y • u y) x =
      (fderiv ℝ f x) (u x) + f x * NavierStokes.divergence u x := by
  rw [NavierStokes.divergence, fderiv_fun_smul hf hu]
  change LinearMap.trace ℝ Space
    (f x • (fderiv ℝ u x).toLinearMap +
      ((fderiv ℝ f x).toLinearMap).smulRight (u x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  simp [NavierStokes.divergence, add_comm]

theorem differentiable_energy {u : Space → Space} {x : Space}
    (hu : DifferentiableAt ℝ u x) : DifferentiableAt ℝ (energyDensity u) x :=
  (hu.inner ℝ hu).const_mul _

theorem fderiv_energy {u : Space → Space} {x : Space}
    (hu : DifferentiableAt ℝ u x) (y : Space) :
    (fderiv ℝ (energyDensity u) x) y = inner ℝ (u x) ((fderiv ℝ u x) y) := by
  unfold energyDensity
  rw [fderiv_const_mul (hu.inner ℝ hu)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ hu hu, real_inner_comm ((fderiv ℝ u x) y) (u x)]
  ring

theorem kinetic_flux_divergence {u : Space → Space} {x : Space}
    (hu : DifferentiableAt ℝ u x) (hdiv : NavierStokes.divergence u x = 0) :
    NavierStokes.divergence (fun y => energyDensity u y • u y) x =
      inner ℝ (u x) ((fderiv ℝ u x) (u x)) := by
  rw [divergence_smul_fun hu (differentiable_energy hu), fderiv_energy hu, hdiv]
  ring

theorem pressure_flux_divergence {u : Space → Space} {p : Space → ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ p x)
    (hdiv : NavierStokes.divergence u x = 0) :
    NavierStokes.divergence (fun y => p y • u y) x =
      inner ℝ (u x) (gradient p x) := by
  rw [divergence_smul_fun hu hp, hdiv, mul_zero, add_zero]
  rw [inner_gradient_right]
  rfl

theorem velocity_space_smooth {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => v x t) := by
  have hc : ContDiffOn ℝ ∞ (fun x : Space => (x,t)) Set.univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hs := h.velocity_smooth.comp hc (by
    intro x hx
    exact ⟨Set.mem_univ _, ht⟩)
  exact contDiffOn_univ.mp hs

theorem pressure_space_smooth {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => p x t) := by
  have hc : ContDiffOn ℝ ∞ (fun x : Space => (x,t)) Set.univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hs := h.pressure_smooth.comp hc (by
    intro x hx
    exact ⟨Set.mem_univ _, ht⟩)
  exact contDiffOn_univ.mp hs

theorem velocity_time_smooth {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x : Space) : ContDiffOn ℝ ∞ (v x) (Ici 0) := by
  have hc : ContDiffOn ℝ ∞ (fun t : ℝ => (x,t)) (Ici 0) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact h.velocity_smooth.comp hc (by
    intro t ht
    exact ⟨Set.mem_univ _, ht⟩)

/-- The time derivative is justified by the actual solution's smoothness,
including the one-sided derivative at the initial time. -/
theorem energy_time_derivative {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s => energyDensity (fun y => v y s) x) (Ici 0) t =
      inner ℝ (v x t) (derivWithin (v x) (Ici 0) t) := by
  have hd := (velocity_time_smooth h x).differentiableOn (by simp) t ht
  have hi := ((hd.hasDerivWithinAt.inner ℝ hd.hasDerivWithinAt).const_mul (1/2 : ℝ)).derivWithin
    (uniqueDiffOn_Ici 0 t ht)
  change derivWithin (fun s => energyDensity (fun y => v y s) x) (Ici 0) t = _ at hi
  rw [hi, real_inner_comm (derivWithin (v x) (Ici 0) t) (v x t)]
  ring

/-- General local energy balance. Nonlinear transport becomes a flux instead
of being set to zero; integrating this requires a genuine boundary argument. -/
theorem local_energy_balance {ν : ℝ} {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ 0 v p)
    (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s => energyDensity (fun y => v y s) x) (Ici 0) t +
      NavierStokes.divergence
        (fun y => (energyDensity (fun z => v z t) y + p y t) • v y t) x =
      ν * inner ℝ (v x t) (Δ (fun y => v y t) x) := by
  have hu := (velocity_space_smooth h ht).differentiable (by simp) x
  have hp := (pressure_space_smooth h ht).differentiable (by simp) x
  have he := congrArg (fun w => inner ℝ (v x t) w) (h.navier_stokes x t ht)
  simp only [inner_add_right, inner_sub_right, inner_smul_right, Pi.zero_apply,
    inner_zero_right, add_zero] at he
  have hf : DifferentiableAt ℝ
      (fun y => energyDensity (fun z => v z t) y + p y t) x :=
    (differentiable_energy hu).add hp
  rw [energy_time_derivative h x ht,
    divergence_smul_fun hu hf,
    fderiv_fun_add (differentiable_energy hu) hp,
    ContinuousLinearMap.add_apply, fderiv_energy hu, h.div_free x t ht]
  have hg : fderiv ℝ (fun y => p y t) x (v x t) =
      inner ℝ (v x t) (gradient (fun y => p y t) x) := by
    rw [inner_gradient_right]
    rfl
  rw [hg]
  linarith

end Benchmarks.NSNonlinear

#print axioms Benchmarks.NSNonlinear.divergence_smul_fun
#print axioms Benchmarks.NSNonlinear.fderiv_energy
#print axioms Benchmarks.NSNonlinear.kinetic_flux_divergence
#print axioms Benchmarks.NSNonlinear.pressure_flux_divergence
#print axioms Benchmarks.NSNonlinear.velocity_space_smooth
#print axioms Benchmarks.NSNonlinear.pressure_space_smooth
#print axioms Benchmarks.NSNonlinear.velocity_time_smooth
#print axioms Benchmarks.NSNonlinear.energy_time_derivative
#print axioms Benchmarks.NSNonlinear.local_energy_balance
