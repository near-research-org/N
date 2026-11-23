import GeometryHigherBalanceDerivatives
import GeometryHigherBalanceLaplacian

/-! Smoothness, periodicity and incompressibility of the actual Laplacian.
These establish the hypotheses needed to use periodic pressure cancellation
when testing the Navier–Stokes equation against minus the Laplacian. -/
open ContDiff
open scoped Laplacian

namespace Benchmarks.NSHigherLaplacian

theorem laplacian_smooth {u : Space → Space} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (Δ u) := by
  rw [laplacian_eq_sum_directional hu]
  exact ContDiff.sum (fun i _ => directional_smooth
    (directional_smooth hu (NSViscous.basis i)) (NSViscous.basis i))

theorem laplacian_periodic {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hp : NavierStokes.IsOnePeriodic u) : NavierStokes.IsOnePeriodic (Δ u) := by
  rw [laplacian_eq_sum_directional hu]
  intro x j
  apply Finset.sum_congr rfl
  intro i hi
  exact NSHigherDerivatives.directional_periodic
    (NSHigherDerivatives.directional_periodic hp (NSViscous.basis i))
    (NSViscous.basis i) x j

theorem laplacian_divergence_free {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hd : ∀ x, NavierStokes.divergence u x = 0) (x : Space) :
    NavierStokes.divergence (Δ u) x = 0 := by
  rw [laplacian_eq_sum_directional hu, NavierStokes.divergence]
  rw [fderiv_fun_sum (fun i _ =>
    (directional_smooth (directional_smooth hu (NSViscous.basis i))
      (NSViscous.basis i)).differentiable (by simp) x)]
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  change NavierStokes.divergence
    (NSHigherDerivatives.directional
      (NSHigherDerivatives.directional u (NSViscous.basis i)) (NSViscous.basis i)) x = 0
  exact NSHigherDerivatives.directional_divergence_free
    (NSHigherDerivatives.directional_smooth hu (NSViscous.basis i))
    (fun y => NSHigherDerivatives.directional_divergence_free hu hd (NSViscous.basis i) y)
    (NSViscous.basis i) x

end Benchmarks.NSHigherLaplacian

#print axioms Benchmarks.NSHigherLaplacian.laplacian_smooth
#print axioms Benchmarks.NSHigherLaplacian.laplacian_periodic
#print axioms Benchmarks.NSHigherLaplacian.laplacian_divergence_free
