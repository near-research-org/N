import GeometryNonlinearEnergyViscous
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The exact cubic term in gradient-energy transport. Only symmetric strain
contributes to its quadratic factors. Its bound is conditional on a strain
bound; no such bound is assumed to follow from kinetic energy or FTN. -/
open InnerProductSpace ContDiff

namespace Benchmarks.NSHigher
open NSViscous (Space basis dissipation)

noncomputable def strain (A : Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  (1 / 2 : ℝ) • (A + A.adjoint)

noncomputable def cubicStretch (u : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, inner ℝ (fderiv ℝ u x (basis i))
    (fderiv ℝ u x (fderiv ℝ u x (basis i)))

theorem quadratic_form_strain (A : Space →L[ℝ] Space) (w : Space) :
    inner ℝ w (strain A w) = inner ℝ w (A w) := by
  simp only [strain, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (A w) w]
  ring

theorem quadratic_form_bound (A : Space →L[ℝ] Space) (w : Space) :
    |inner ℝ w (A w)| ≤ ‖strain A‖ * ‖w‖ ^ 2 := by
  rw [← quadratic_form_strain A w]
  calc
    |inner ℝ w (strain A w)| ≤ ‖w‖ * ‖strain A w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖strain A‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((strain A).le_opNorm w) (norm_nonneg _)
    _ = _ := by ring

/-- A one-sided quadratic-form bound is enough for the energy growth rate.
This can be sharper than an absolute operator-norm bound. -/
def CompressionBound (A : Space →L[ℝ] Space) (K : ℝ) : Prop :=
  ∀ w : Space, -inner ℝ w (A w) ≤ K * ‖w‖ ^ 2

theorem compressionBound_of_strain_norm {A : Space →L[ℝ] Space} {K : ℝ}
    (hK : ‖strain A‖ ≤ K) : CompressionBound A K := by
  intro w
  calc
    -inner ℝ w (A w) ≤ |inner ℝ w (A w)| := neg_le_abs _
    _ ≤ ‖strain A‖ * ‖w‖ ^ 2 := quadratic_form_bound A w
    _ ≤ K * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

theorem cubicStretch_abs_le (u : Space → Space) (x : Space) :
    |cubicStretch u x| ≤ ‖strain (fderiv ℝ u x)‖ * dissipation u x := by
  unfold cubicStretch dissipation
  calc
    |∑ i : Fin 3, inner ℝ (fderiv ℝ u x (basis i))
        (fderiv ℝ u x (fderiv ℝ u x (basis i)))|
      ≤ ∑ i : Fin 3, |inner ℝ (fderiv ℝ u x (basis i))
        (fderiv ℝ u x (fderiv ℝ u x (basis i)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ‖strain (fderiv ℝ u x)‖ * ‖fderiv ℝ u x (basis i)‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => quadratic_form_bound _ _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem neg_cubicStretch_le {u : Space → Space} {x : Space} {K : ℝ}
    (hK : CompressionBound (fderiv ℝ u x) K) :
    -cubicStretch u x ≤ K * dissipation u x := by
  unfold cubicStretch dissipation
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hK _)

theorem cubicStretch_continuous {u : Space → Space} (hu : ContDiff ℝ 1 u) :
    Continuous (cubicStretch u) := by
  have hd := hu.continuous_fderiv one_ne_zero
  unfold cubicStretch
  exact continuous_finset_sum _ (fun i _ =>
    (hd.clm_apply continuous_const).inner
      (hd.clm_apply (hd.clm_apply continuous_const)))

end Benchmarks.NSHigher

#print axioms Benchmarks.NSHigher.quadratic_form_strain
#print axioms Benchmarks.NSHigher.quadratic_form_bound
#print axioms Benchmarks.NSHigher.compressionBound_of_strain_norm
#print axioms Benchmarks.NSHigher.cubicStretch_abs_le
#print axioms Benchmarks.NSHigher.neg_cubicStretch_le
#print axioms Benchmarks.NSHigher.cubicStretch_continuous
