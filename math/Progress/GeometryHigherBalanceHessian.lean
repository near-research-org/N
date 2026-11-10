import GeometryHigherBalanceIBP
import GeometryHigherBalanceLaplacianProperties
import GeometryHigherBalanceDerivatives
import GeometryNonlinearEnergy

/-! The Laplacian-square dissipation in the gradient-energy balance equals
the integrated full squared Hessian. This uses periodic integration by parts
and proved derivative commutation, with no estimate or incompressibility
assumption. -/
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace Benchmarks.NSHigherHessian
open NSViscous (Space basis)
open NSEnergyCube (cube continuous_integrableOn_cube)
open NSHigherDerivatives (directional directional_smooth directional_periodic)

noncomputable def hessianDissipation (u : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, NSViscous.dissipation (directional u (basis i)) x

theorem hessianDissipation_nonneg (u : Space → Space) (x : Space) :
    0 ≤ hessianDissipation u x :=
  Finset.sum_nonneg (fun i _ => NSViscous.dissipation_nonneg _ _)

/-- Every smooth periodic field has equal integrated Laplacian-square and
full Hessian-square norms, independently of whether it solves Navier–Stokes. -/
theorem integral_laplacian_sq_eq_hessian {u : Space → Space}
    (hu : ContDiff ℝ ∞ u) (hp : NavierStokes.IsOnePeriodic u) :
    (∫ x in cube, ‖Δ u x‖ ^ 2) = ∫ x in cube, hessianDissipation u x := by
  have hLs := NSHigherLaplacian.laplacian_smooth hu
  have hLp := NSHigherLaplacian.laplacian_periodic hu hp
  have hwork : ∀ i : Fin 3, IntegrableOn
      (fun x => inner ℝ (directional u (basis i) x) (Δ (directional u (basis i)) x)) cube := by
    intro i
    exact continuous_integrableOn_cube
      (NSViscous.laplacian_work_continuous ((directional_smooth hu _).of_le (by simp)))
  have hdiss : ∀ i : Fin 3, IntegrableOn
      (fun x => NSViscous.dissipation (directional u (basis i)) x) cube := by
    intro i
    exact continuous_integrableOn_cube
      (NSViscous.dissipation_continuous ((directional_smooth hu _).of_le (by simp)))
  have he : NSHigherIBP.gradientPair u (Δ u) = fun x =>
      ∑ i : Fin 3, inner ℝ (directional u (basis i) x) (Δ (directional u (basis i)) x) := by
    funext x
    unfold NSHigherIBP.gradientPair
    apply Finset.sum_congr rfl
    intro i hi
    rw [NSHigherLaplacian.fderiv_laplacian hu]
    rfl
  have hb := NSHigherIBP.integral_cross_laplacian
    (hu.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
    (hLs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) hp hLp
  simp only [real_inner_self_eq_norm_sq] at hb
  rw [he, integral_finsetSum _ (fun i _ => hwork i)] at hb
  calc
    (∫ x in cube, ‖Δ u x‖ ^ 2) =
        -(∑ i : Fin 3, ∫ x in cube,
          inner ℝ (directional u (basis i) x) (Δ (directional u (basis i)) x)) := hb
    _ = -(∑ i : Fin 3, -(∫ x in cube,
        NSViscous.dissipation (directional u (basis i)) x)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact NSEnergy.integral_viscous_eq_neg_dissipation
        ((directional_smooth hu _).of_le (by simp)) (directional_periodic hp _)
    _ = ∑ i : Fin 3, ∫ x in cube,
        NSViscous.dissipation (directional u (basis i)) x := by
      rw [Finset.sum_neg_distrib, neg_neg]
    _ = ∫ x in cube, hessianDissipation u x := by
      unfold hessianDissipation
      exact (integral_finsetSum _ (fun i _ => hdiss i)).symm

end Benchmarks.NSHigherHessian

#print axioms Benchmarks.NSHigherHessian.hessianDissipation_nonneg
#print axioms Benchmarks.NSHigherHessian.integral_laplacian_sq_eq_hessian
