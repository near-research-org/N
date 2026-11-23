import GeometryNonlinearEnergyCube
import GeometryNonlinearEnergyViscous

/-! Actual directional derivative identities for smooth periodic velocity
fields. Derivative commutation and incompressibility are proved, not supplied
as hypotheses for the gradient-energy calculation. -/
open ContDiff InnerProductSpace

namespace Benchmarks.NSHigherDerivatives

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def directional (u : Space → Space) (a : Space) (x : Space) : Space :=
  fderiv ℝ u x a

theorem directional_smooth {u : Space → Space} (hu : ContDiff ℝ ∞ u) (a : Space) :
    ContDiff ℝ ∞ (directional u a) := by
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem directional_periodic {u : Space → Space} (hu : NavierStokes.IsOnePeriodic u)
    (a : Space) : NavierStokes.IsOnePeriodic (directional u a) := by
  intro x i
  exact congrArg (fun A : Space →L[ℝ] Space => A a) (NSViscous.fderiv_one_periodic hu x i)

theorem fderiv_directional {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a x b : Space) :
    fderiv ℝ (directional u a) x b = fderiv ℝ (fderiv ℝ u) x b a := by
  have hd := (hu.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ u))
  unfold directional
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const a)]
  simp

theorem directional_mixed_commute {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a b x : Space) :
    fderiv ℝ (directional u a) x b = fderiv ℝ (directional u b) x a := by
  rw [fderiv_directional hu, fderiv_directional hu]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) b a

theorem fderiv_component {u : Space → Space} (hu : DifferentiableAt ℝ u x)
    (i : Fin 3) (a : Space) :
    fderiv ℝ (fun y => u y i) x a = (fderiv ℝ u x a) i := by
  exact congrArg (fun A : Space →L[ℝ] ℝ => A a)
    (((EuclideanSpace.proj i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv)

theorem divergence_directional {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a x : Space) :
    NavierStokes.divergence (directional u a) x =
      fderiv ℝ (NavierStokes.divergence u) x a := by
  have he : NavierStokes.divergence u = fun y =>
      ∑ i : Fin 3, directional u (NSViscous.basis i) y i := by
    funext y
    exact NSEnergyCube.divergence_coordinates u y
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y => directional u (NSViscous.basis i) y i) x := by
    intro i
    exact (EuclideanSpace.proj i).differentiableAt.comp x
      ((directional_smooth hu _).differentiable (by simp) x)
  rw [he, fderiv_fun_sum (fun i _ => hd i), ContinuousLinearMap.sum_apply,
    NSEnergyCube.divergence_coordinates]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_component ((directional_smooth hu _).differentiable (by simp) x)]
  exact congrArg (fun w : Space => w i) (directional_mixed_commute hu a (NSViscous.basis i) x)

theorem directional_divergence_free {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hd : ∀ x, NavierStokes.divergence u x = 0) (a x : Space) :
    NavierStokes.divergence (directional u a) x = 0 := by
  rw [divergence_directional hu]
  have he : NavierStokes.divergence u = 0 := funext hd
  rw [he]
  simp

end Benchmarks.NSHigherDerivatives

#print axioms Benchmarks.NSHigherDerivatives.directional_smooth
#print axioms Benchmarks.NSHigherDerivatives.directional_periodic
#print axioms Benchmarks.NSHigherDerivatives.directional_mixed_commute
#print axioms Benchmarks.NSHigherDerivatives.divergence_directional
#print axioms Benchmarks.NSHigherDerivatives.directional_divergence_free
