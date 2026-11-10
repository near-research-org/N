import GeometryNonlinearEnergyViscous

/-! Commutation of constant-direction derivatives with the actual Euclidean
vector Laplacian. All derivative exchanges follow from smoothness; none is
assumed as part of a model or as a Navier–Stokes regularity conclusion. -/
open ContDiff InnerProductSpace
open scoped Laplacian

namespace Benchmarks.NSHigherLaplacian

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def directional (a : Space) (u : Space → Space) (x : Space) : Space :=
  fderiv ℝ u x a

theorem directional_smooth {u : Space → Space} (hu : ContDiff ℝ ∞ u) (a : Space) :
    ContDiff ℝ ∞ (directional a u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem directional_twice {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a b x : Space) :
    directional a (directional b u) x =
      fderiv ℝ (fderiv ℝ u) x a b := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  unfold directional
  rw [fderiv_clm_apply (hd.differentiable (by simp) x)
    (differentiableAt_const _)]
  simp

theorem directional_commute {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a b : Space) : directional a (directional b u) = directional b (directional a u) := by
  funext x
  rw [directional_twice hu, directional_twice hu]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) a b

theorem laplacian_eq_sum_directional {u : Space → Space} (hu : ContDiff ℝ ∞ u) :
    Δ u = fun x => ∑ i : Fin 3,
      directional (NSViscous.basis i) (directional (NSViscous.basis i) u) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)]
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  rw [directional_twice hu, iteratedFDeriv_two_apply]
  simp [NSViscous.basis, EuclideanSpace.basisFun_apply]

theorem directional_sum {v : Fin 3 → Space → Space}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (a : Space) :
    directional a (fun x => ∑ i : Fin 3, v i x) =
      fun x => ∑ i : Fin 3, directional a (v i) x := by
  funext x
  unfold directional
  rw [fderiv_fun_sum (fun i _ => (hv i).differentiable (by simp) x)]
  simp

/-- Constant-direction differentiation commutes with the genuine Laplacian
on all smooth vector fields, including fields with nonlinear convection. -/
theorem directional_laplacian {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a : Space) : directional a (Δ u) = Δ (directional a u) := by
  rw [laplacian_eq_sum_directional hu,
    directional_sum (fun i => directional_smooth
      (directional_smooth hu (NSViscous.basis i)) (NSViscous.basis i)) a,
    laplacian_eq_sum_directional (directional_smooth hu a)]
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  rw [directional_commute (directional_smooth hu (NSViscous.basis i)) a
    (NSViscous.basis i), directional_commute hu a (NSViscous.basis i)]

theorem fderiv_laplacian {u : Space → Space} (hu : ContDiff ℝ ∞ u)
    (a x : Space) :
    fderiv ℝ (Δ u) x a = Δ (fun y => fderiv ℝ u y a) x :=
  congrFun (directional_laplacian hu a) x

end Benchmarks.NSHigherLaplacian

#print axioms Benchmarks.NSHigherLaplacian.directional_commute
#print axioms Benchmarks.NSHigherLaplacian.laplacian_eq_sum_directional
#print axioms Benchmarks.NSHigherLaplacian.directional_laplacian
#print axioms Benchmarks.NSHigherLaplacian.fderiv_laplacian
