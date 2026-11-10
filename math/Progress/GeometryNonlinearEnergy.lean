import GeometryNonlinearPointwise
import GeometryNonlinearEnergyCube
import GeometryNonlinearEnergyViscous

/-! Integral cancellation for arbitrary incompressible periodic fields.
The convective term need not vanish pointwise: it cancels after integration
because the energy flux has equal values on opposite faces of the cube. -/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace Benchmarks.NSEnergy

open NSNonlinear
open NSEnergyCube (cube integral_divergence_cube continuous_integrableOn_cube continuous_divergence)

theorem smooth_energy {u : Space → Space} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (energyDensity u) :=
  contDiff_const.mul (hu.inner ℝ hu)

theorem periodic_energy {u : Space → Space} (hu : NavierStokes.IsOnePeriodic u) :
    NavierStokes.IsOnePeriodic (energyDensity u) := by
  intro x i
  simp only [energyDensity, hu x i]

/-- The nonlinear convective energy contribution cancels for every C1
incompressible periodic field, not just fields with zero convection. -/
theorem integral_convection_eq_zero {u : Space → Space}
    (hu : ContDiff ℝ 1 u) (hp : NavierStokes.IsOnePeriodic u)
    (hd : ∀ x, NavierStokes.divergence u x = 0) :
    (∫ x in cube, inner ℝ (u x) ((fderiv ℝ u x) (u x))) = 0 := by
  have hflux : NavierStokes.IsOnePeriodic (fun x => energyDensity u x • u x) := by
    intro x i
    dsimp only
    rw [periodic_energy hp x i, hp x i]
  have heq : (fun x => inner ℝ (u x) ((fderiv ℝ u x) (u x))) =
      fun x => NavierStokes.divergence (fun y => energyDensity u y • u y) x := by
    funext x
    exact (kinetic_flux_divergence (hu.differentiable (by norm_num) x) (hd x)).symm
  rw [heq]
  exact integral_divergence_cube _ ((smooth_energy hu).smul hu) hflux

/-- Periodic pressure does no net work on an incompressible periodic field. -/
theorem integral_pressure_eq_zero {u : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p)
    (hup : NavierStokes.IsOnePeriodic u) (hpp : NavierStokes.IsOnePeriodic p)
    (hd : ∀ x, NavierStokes.divergence u x = 0) :
    (∫ x in cube, inner ℝ (u x) (gradient p x)) = 0 := by
  have hflux : NavierStokes.IsOnePeriodic (fun x => p x • u x) := by
    intro x i
    dsimp only
    rw [hpp x i, hup x i]
  have heq : (fun x => inner ℝ (u x) (gradient p x)) =
      fun x => NavierStokes.divergence (fun y => p y • u y) x := by
    funext x
    exact (pressure_flux_divergence (hu.differentiable (by norm_num) x)
      (hp.differentiable (by norm_num) x) (hd x)).symm
  rw [heq]
  exact integral_divergence_cube _ (hp.smul hu) hflux

/-- Periodic integration by parts for the actual vector Laplacian. -/
theorem integral_viscous_eq_neg_dissipation {u : Space → Space}
    (hu : ContDiff ℝ 2 u) (hp : NavierStokes.IsOnePeriodic u) :
    (∫ x in cube, inner ℝ (u x) (Δ u x)) =
      -(∫ x in cube, NSViscous.dissipation u x) := by
  have hiw := continuous_integrableOn_cube (NSViscous.laplacian_work_continuous hu)
  have hid := continuous_integrableOn_cube
    (NSViscous.dissipation_continuous (hu.of_le (by norm_num)))
  have hz := integral_divergence_cube _ (NSViscous.viscousFlux_contDiff_one hu)
    (NSViscous.viscousFlux_periodic hp)
  have he : NavierStokes.divergence (NSViscous.viscousFlux u) =
      fun x => inner ℝ (u x) (Δ u x) + NSViscous.dissipation u x :=
    funext (NSViscous.viscous_flux_divergence hu)
  rw [he, integral_add hiw hid] at hz
  linarith

/-- Instantaneous balance with no global-existence premise. The acceleration
`a` need only satisfy the actual unforced PDE at this time; periodic boundary
identities provide the estimate independently of a continuation construction. -/
theorem instantaneous_energy_balance (ν : ℝ) (u a : Space → Space) (p : Space → ℝ)
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hup : NavierStokes.IsOnePeriodic u) (hpp : NavierStokes.IsOnePeriodic p)
    (hd : ∀ x, NavierStokes.divergence u x = 0)
    (hPDE : ∀ x, a x + fderiv ℝ u x (u x) = ν • Δ u x - gradient p x) :
    (∫ x in cube, inner ℝ (u x) (a x)) =
      -ν * (∫ x in cube, NSViscous.dissipation u x) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  let flux : Space → Space := fun x => energyDensity u x • u x + p x • u x
  have hf : ContDiff ℝ 1 flux := ((smooth_energy hu1).smul hu1).add (hp.smul hu1)
  have hperiodic : NavierStokes.IsOnePeriodic flux := by
    intro x i
    dsimp only [flux]
    rw [periodic_energy hup x i, hup x i, hpp x i]
  have hzero := integral_divergence_cube flux hf hperiodic
  have hwork := continuous_integrableOn_cube (NSViscous.laplacian_work_continuous hu)
  have hflux := continuous_integrableOn_cube (continuous_divergence flux hf)
  have he : (fun x => inner ℝ (u x) (a x)) =
      fun x => ν * inner ℝ (u x) (Δ u x) - NavierStokes.divergence flux x := by
    funext x
    have hud := hu1.differentiable (by norm_num) x
    have hpd := hp.differentiable (by norm_num) x
    have hfd : NavierStokes.divergence flux x =
        inner ℝ (u x) (fderiv ℝ u x (u x)) + inner ℝ (u x) (gradient p x) := by
      change NavierStokes.divergence
        (fun y => energyDensity u y • u y + p y • u y) x = _
      have hs : NavierStokes.divergence
          (fun y => energyDensity u y • u y + p y • u y) x =
          NavierStokes.divergence (fun y => energyDensity u y • u y) x +
          NavierStokes.divergence (fun y => p y • u y) x :=
        NavierStokes.divergence_add ((differentiable_energy hud).smul hud) (hpd.smul hud)
      rw [hs, kinetic_flux_divergence hud (hd x), pressure_flux_divergence hud hpd (hd x)]
    have heq := congrArg (fun z => inner ℝ (u x) z) (hPDE x)
    simp only [inner_add_right, inner_sub_right, inner_smul_right] at heq
    rw [hfd]
    linarith
  rw [he, integral_sub (hwork.const_mul ν) hflux, integral_const_mul,
    integral_viscous_eq_neg_dissipation hu hup, hzero]
  ring

/-- The nonlinear and pressure terms are retained in the PDE and eliminated
only by the proved periodic boundary identities. This is the integrated
energy balance for every smooth periodic solution, including interacting flows. -/
theorem integrated_energy_balance {ν : ℝ} {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in cube, inner ℝ (v x t) (derivWithin (v x) (Ici 0) t)) =
      -ν * (∫ x in cube, NSViscous.dissipation (fun y => v y t) x) := by
  have hb := h.toNavierStokesExistenceAndSmoothness
  have hu : ContDiff ℝ 1 (fun x => v x t) :=
    (velocity_space_smooth hb ht).of_le (by simp)
  have hu2 : ContDiff ℝ 2 (fun x => v x t) :=
    (velocity_space_smooth hb ht).of_le (by simp)
  have hp : ContDiff ℝ 1 (fun x => p x t) :=
    (pressure_space_smooth hb ht).of_le (by simp)
  let flux : Space → Space := fun x =>
    (energyDensity (fun y => v y t) x + p x t) • v x t
  have hf : ContDiff ℝ 1 flux := ((smooth_energy hu).add hp).smul hu
  have hperiodic : NavierStokes.IsOnePeriodic flux := by
    intro x i
    dsimp only [flux]
    have hpp := h.isOnePeriodic_pressure t ht x i
    have hup := h.isOnePeriodic_velocity t ht x i
    dsimp only at hpp hup
    rw [periodic_energy (h.isOnePeriodic_velocity t ht) x i, hpp, hup]
  have hzero := integral_divergence_cube flux hf hperiodic
  have hwork := continuous_integrableOn_cube (NSViscous.laplacian_work_continuous hu2)
  have hflux := continuous_integrableOn_cube (continuous_divergence flux hf)
  have he : (fun x => inner ℝ (v x t) (derivWithin (v x) (Ici 0) t)) =
      fun x => ν * inner ℝ (v x t) (Δ (fun y => v y t) x) -
        NavierStokes.divergence flux x := by
    funext x
    have hh := local_energy_balance hb x ht
    rw [energy_time_derivative hb x ht] at hh
    change inner ℝ (v x t) (derivWithin (v x) (Ici 0) t) +
      NavierStokes.divergence flux x = _ at hh
    linarith
  rw [he, integral_sub (hwork.const_mul ν) hflux, integral_const_mul,
    integral_viscous_eq_neg_dissipation hu2 (h.isOnePeriodic_velocity t ht), hzero]
  ring

theorem integrated_energy_rate_nonpos {ν : ℝ} (hν : 0 ≤ ν) {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in cube, inner ℝ (v x t) (derivWithin (v x) (Ici 0) t)) ≤ 0 := by
  rw [integrated_energy_balance h ht]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν)
    (integral_nonneg (fun x => NSViscous.dissipation_nonneg _ x))

end Benchmarks.NSEnergy

#print axioms Benchmarks.NSEnergy.integral_convection_eq_zero
#print axioms Benchmarks.NSEnergy.integral_pressure_eq_zero
#print axioms Benchmarks.NSEnergy.integral_viscous_eq_neg_dissipation
#print axioms Benchmarks.NSEnergy.instantaneous_energy_balance
#print axioms Benchmarks.NSEnergy.integrated_energy_balance
#print axioms Benchmarks.NSEnergy.integrated_energy_rate_nonpos
