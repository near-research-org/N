import NavierStokesDefinitions

/-!
Exact solution families for the existing full-system Navier–Stokes targets.
These are mathematical consequences of the PDE definitions, not physical
predictions obtained merely by importing FTN. The universal targets stay open.
-/

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry
open scoped Laplacian

namespace Benchmarks.NSProgress

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem constant_initial_periodic (c : Space) :
    NavierStokes.InitialVelocityConditionPeriodic (fun _ : Space => c) where
  div_free := fun x => NavierStokes.divergence_const c x
  smooth := contDiff_const
  isOnePeriodic := fun _ _ => rfl

/-- Every constant spatial velocity, including nonzero velocities, gives an
unforced global solution on the torus for every positive viscosity. -/
theorem constant_periodic_solution (ν : ℝ) (c : Space) :
    NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν
      (fun _ : Space => c) 0 (fun _ _ => c) (fun _ _ => 0) where
  navier_stokes := by intro x t ht; simp
  div_free := by intro x t ht; exact NavierStokes.divergence_const c x
  initial_condition := fun _ => rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity := fun _ _ _ _ => rfl
  isOnePeriodic_pressure := fun _ _ _ _ => rfl

theorem zero_initial_decay :
    NavierStokes.InitialVelocityConditionDecay (0 : Space → Space) where
  div_free := NavierStokes.divergence_zero
  smooth := contDiff_const
  decay := by intro m K; refine ⟨0, ?_⟩; intro x; simp

/-- The zero datum has a global finite-energy solution under the exact R3
benchmark definition, including all initial-time and integrability conditions. -/
theorem zero_R3_solution (ν : ℝ) :
    NavierStokes.NavierStokesExistenceAndSmoothnessRn ν (0 : Space → Space)
      0 0 0 where
  navier_stokes := by intro x t ht; simp
  div_free := by intro x t ht; exact NavierStokes.divergence_zero x
  initial_condition := fun _ => rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  integrable := by intro t ht; simpa using (memLp_zero : MemLp (0 : Space → ℝ) 2)
  globally_bounded_energy := by refine ⟨1, ?_⟩; intro t ht; simp

/-- Unlike the torus, the exact R3 admissibility condition excludes every
nonzero spatially uniform velocity. The zeroth derivative and decay rate one
already force this; no Navier–Stokes regularity assumption is used. -/
theorem constant_initial_decay_iff (c : Space) :
    NavierStokes.InitialVelocityConditionDecay (fun _ : Space => c) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨C, hC⟩ := h.decay 0 1
    let x : Space := EuclideanSpace.single 0 (|C| / ‖c‖)
    have hx : ‖x‖ = |C| / ‖c‖ := by
      simp only [x, EuclideanSpace.norm_single, Real.norm_eq_abs]
      exact abs_of_nonneg (div_nonneg (abs_nonneg C) hn.le)
    have hbound := hC x
    simp only [norm_iteratedFDeriv_zero, Real.rpow_one] at hbound
    rw [hx] at hbound
    have hden : 0 < 1 + |C| / ‖c‖ := by positivity
    have hmul := (le_div_iff₀ hden).mp hbound
    have heq : ‖c‖ * (1 + |C| / ‖c‖) = ‖c‖ + |C| := by
      field_simp
    rw [heq] at hmul
    linarith [le_abs_self C]
  · rintro rfl
    exact zero_initial_decay

/-- In the spatially uniform, zero-pressure ansatz, the entire nonlinear PDE
reduces to a vanishing time derivative. Smoothness is separately needed to
exclude the derivative's default value at nondifferentiable points. -/
theorem uniform_velocity_PDE_iff (ν : ℝ) (a : ℝ → Space) :
    (∀ x : Space, ∀ t ≥ 0,
      derivWithin a (Ici 0) t + fderiv ℝ (fun _ : Space => a t) x (a t) =
        ν • Δ (fun _ : Space => a t) x - gradient (fun _ : Space => (0 : ℝ)) x) ↔
    ∀ t ≥ 0, derivWithin a (Ici 0) t = 0 := by
  simp

/-- With the genuine regularity required by a solution, this ansatz cannot
evolve in time. A clock-only velocity that is the same everywhere therefore
cannot represent the nonuniform fluid evolution in the remaining target. -/
theorem uniform_velocity_constant (a : ℝ → Space)
    (ha : DifferentiableOn ℝ a (Ici 0))
    (hd : ∀ t ≥ 0, derivWithin a (Ici 0) t = 0) :
    ∀ t ≥ 0, a t = a 0 := by
  intro t ht
  apply (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero ha
  · intro x hx
    rw [← toSpanSingleton_derivWithin, hd x hx]
    simp
  · exact ht
  · simp

/-- Applying the preceding diagnostic to an actual solution uses its own
smoothness field. No extra regularity assumption or derivative default is
allowed to stand in for the Navier–Stokes solution requirement. -/
theorem uniform_solution_constant (ν : ℝ) (u₀ : Space → Space) (a : ℝ → Space)
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ 0
      (fun _ t => a t) (fun _ _ => 0)) :
    ∀ t ≥ 0, a t = a 0 := by
  have hs : ContDiffOn ℝ ∞ (fun t : ℝ => ((0 : Space), t)) (Ici 0) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have ha : ContDiffOn ℝ ∞ a (Ici 0) := h.velocity_smooth.comp hs (by
    intro t ht
    exact ⟨Set.mem_univ _, ht⟩)
  apply uniform_velocity_constant a (ha.differentiableOn (by simp))
  intro t ht
  simpa using h.navier_stokes 0 t ht

/-- Solving every nonconstant periodic datum is sufficient for the full torus
target: the complementary entire constant family is already constructed. -/
theorem periodic_of_nonconstant
    (h : ∀ (ν : ℝ), 0 < ν → ∀ u₀ : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u₀ →
      (∃ x y, u₀ x ≠ u₀ y) →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p) :
    ∀ (ν : ℝ), 0 < ν → ∀ u₀ : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u₀ →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p := by
  intro ν hν u₀ hu₀
  by_cases hn : ∃ x y, u₀ x ≠ u₀ y
  · exact h ν hν u₀ hu₀ hn
  · have hc : u₀ = fun _ => u₀ 0 := by
      funext x
      by_contra hx
      exact hn ⟨x, 0, hx⟩
    rw [hc]
    exact ⟨_, _, constant_periodic_solution ν (u₀ 0)⟩

/-- The zero R3 case is solved. The unresolved full target is exactly its
nonzero admissible-data case, without assuming an open regularity statement. -/
theorem R3_of_nonzero
    (h : ∀ (ν : ℝ), 0 < ν → ∀ u₀ : Space → Space,
      NavierStokes.InitialVelocityConditionDecay u₀ → u₀ ≠ 0 →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p) :
    ∀ (ν : ℝ), 0 < ν → ∀ u₀ : Space → Space,
      NavierStokes.InitialVelocityConditionDecay u₀ →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p := by
  intro ν hν u₀ hu₀
  by_cases hz : u₀ = 0
  · subst u₀
    exact ⟨0, 0, zero_R3_solution ν⟩
  · exact h ν hν u₀ hu₀ hz

end Benchmarks.NSProgress

#print axioms Benchmarks.NSProgress.constant_periodic_solution
#print axioms Benchmarks.NSProgress.zero_R3_solution
#print axioms Benchmarks.NSProgress.constant_initial_decay_iff
#print axioms Benchmarks.NSProgress.uniform_velocity_PDE_iff
#print axioms Benchmarks.NSProgress.uniform_velocity_constant
#print axioms Benchmarks.NSProgress.uniform_solution_constant
#print axioms Benchmarks.NSProgress.periodic_of_nonconstant
#print axioms Benchmarks.NSProgress.R3_of_nonzero
