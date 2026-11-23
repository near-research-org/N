import GeometryNonlinearEnergy
import GeometryNonlinearEnergyTime

/-! Kinetic energy decay for general smooth periodic solutions of the original
unforced Navier–Stokes benchmark. Nonlinear transport is handled by the proved
periodic integration argument, not removed from the equation. -/
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace Benchmarks.NSEnergy
open NSNonlinear
open NSEnergyCube (cube isCompact_cube)

noncomputable def totalEnergy (v : Space → ℝ → Space) (t : ℝ) : ℝ :=
  ∫ x in cube, energyDensity (fun y => v y t) x

theorem totalEnergy_hasDerivAt {ν : ℝ} {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalEnergy v)
      (-ν * ∫ x in cube, NSViscous.dissipation (fun y => v y t) x) t := by
  have hd := NSEnergyTime.ns_energy_hasDerivAt
    h.toNavierStokesExistenceAndSmoothness isCompact_cube ht
  rw [integrated_energy_balance h ht.le] at hd
  exact hd

theorem totalEnergy_deriv_nonpos {ν : ℝ} (hν : 0 ≤ ν) {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p)
    {t : ℝ} (ht : 0 < t) : deriv (totalEnergy v) t ≤ 0 := by
  rw [(totalEnergy_hasDerivAt h ht).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν)
    (integral_nonneg (fun x => NSViscous.dissipation_nonneg _ x))

theorem totalEnergy_antitone_positive {ν : ℝ} (hν : 0 ≤ ν) {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p) :
    AntitoneOn (totalEnergy v) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro t ht
    exact (totalEnergy_hasDerivAt h ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : 0 < t := by simpa using ht
    exact (totalEnergy_hasDerivAt h ht').differentiableAt.differentiableWithinAt
  · intro t ht
    exact totalEnergy_deriv_nonpos hν h (by simpa using ht)

/-- Continuity at the initial time closes the endpoint; the decay statement
does not assume differentiability on both sides of zero. -/
theorem totalEnergy_antitone {ν : ℝ} (hν : 0 ≤ ν) {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p) :
    AntitoneOn (totalEnergy v) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact NSEnergyTime.ns_energy_continuousOn
      h.toNavierStokesExistenceAndSmoothness isCompact_cube
  · intro t ht
    have ht' : 0 < t := by simpa using ht
    exact (totalEnergy_hasDerivAt h ht').differentiableAt.differentiableWithinAt
  · intro t ht
    exact totalEnergy_deriv_nonpos hν h (by simpa using ht)

/-- Every already smooth periodic solution satisfies the actual initial
kinetic-energy bound. This theorem does not construct a global solution. -/
theorem totalEnergy_le_initial {ν : ℝ} (hν : 0 ≤ ν) {u₀ : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p)
    {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy v t ≤ ∫ x in cube, energyDensity u₀ x := by
  have he := totalEnergy_antitone hν h (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hz : totalEnergy v 0 = ∫ x in cube, energyDensity u₀ x := by
    unfold totalEnergy
    have hfun : (fun y => v y 0) = u₀ := funext h.initial_condition
    rw [hfun]
  rwa [hz] at he

end Benchmarks.NSEnergy

#print axioms Benchmarks.NSEnergy.totalEnergy_hasDerivAt
#print axioms Benchmarks.NSEnergy.totalEnergy_deriv_nonpos
#print axioms Benchmarks.NSEnergy.totalEnergy_antitone_positive
#print axioms Benchmarks.NSEnergy.totalEnergy_antitone
#print axioms Benchmarks.NSEnergy.totalEnergy_le_initial
