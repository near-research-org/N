import NavierStokesDefinitions
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
The exact three-dimensional periodic integration domain and divergence
cancellation for arbitrary continuously differentiable periodic vector fields.
The proof transports Euclidean volume to product coordinates, applies the
divergence theorem, and cancels opposite faces using the actual periodicity
predicate. No vanishing of the vector field or its derivatives is assumed.
-/

open MeasureTheory Set Finset
open scoped ContDiff
namespace Benchmarks.NSEnergyCube
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Coord := Fin 3 → ℝ
noncomputable def coords : Space ≃L[ℝ] Coord := EuclideanSpace.equiv (Fin 3) ℝ
/-- The geometric unit cube, represented in orthonormal coordinates. -/
def cube : Set Space := coords ⁻¹' Icc (0 : Coord) 1


theorem isCompact_cube : IsCompact cube :=
  coords.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc

theorem measurableSet_cube : MeasurableSet cube :=
  isCompact_cube.measurableSet

theorem volume_cube : volume cube = 1 := by
  change volume (WithLp.ofLp ⁻¹' Icc (0 : Coord) 1) = 1
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi]

 instance cube_probability : IsProbabilityMeasure (volume.restrict cube) where
  measure_univ := by simp [volume_cube]

theorem continuous_integrableOn_cube {f : Space → ℝ} (hf : Continuous f) :
    IntegrableOn f cube :=
  hf.continuousOn.integrableOn_compact isCompact_cube

theorem divergence_coordinates (v : Space → Space) (x : Space) :
    NavierStokes.divergence v x = ∑ i, (fderiv ℝ v x (EuclideanSpace.single i 1)) i := by
  rw [NavierStokes.divergence, LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

theorem continuous_divergence (v : Space → Space) (hv : ContDiff ℝ 1 v) :
    Continuous (NavierStokes.divergence v) := by
  change Continuous (fun x => NavierStokes.divergence v x)
  simp_rw [divergence_coordinates]
  apply continuous_finset_sum
  intro i hi
  exact (EuclideanSpace.proj i).continuous.comp
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem insert_front_back (i : Fin 3) (x : Fin 2 → ℝ) :
    coords.symm (i.insertNth 1 x) =
      coords.symm (i.insertNth 0 x) + EuclideanSpace.single i 1 := by
  apply coords.injective
  ext j
  by_cases hj : j = i
  · subst j
    simp [coords]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [coords]

theorem integral_divergence_cube (v : Space → Space) (hv : ContDiff ℝ 1 v)
    (hp : NavierStokes.IsOnePeriodic v) :
    (∫ x in cube, NavierStokes.divergence v x) = 0 := by
  let f : Fin 3 → Coord → ℝ := fun i y => v (coords.symm y) i
  let f' : Fin 3 → Coord → Coord →L[ℝ] ℝ := fun i y =>
    (EuclideanSpace.proj i).comp ((fderiv ℝ v (coords.symm y)).comp coords.symm.toContinuousLinearMap)
  have hd : ∀ y, ∀ i, HasFDerivAt (f i) (f' i y) y := by
    intro y i
    exact (EuclideanSpace.proj i).hasFDerivAt.comp y
      (((hv.differentiable one_ne_zero (coords.symm y)).hasFDerivAt).comp y coords.symm.hasFDerivAt)
  have hsum : ∀ y, (∑ i, f' i y (Pi.single i 1)) =
      NavierStokes.divergence v (coords.symm y) := by
    intro y
    rw [divergence_coordinates]
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  have hi : IntegrableOn (fun y => ∑ i, f' i y (Pi.single i 1))
      (Icc (0 : Coord) 1) := by
    simp_rw [hsum]
    exact ((continuous_divergence v hv).comp coords.symm.continuous).integrableOn_Icc
  have h := integral_divergence_of_hasFDerivAt_off_countable'
    (0 : Coord) 1 (by intro i; norm_num) f f' ∅ Set.countable_empty
    (fun i => ((EuclideanSpace.proj i).continuous.comp
      (hv.continuous.comp coords.symm.continuous)).continuousOn)
    (fun y hy i => hd y i) hi
  have hz : (∫ y in Icc (0 : Coord) 1, NavierStokes.divergence v (coords.symm y)) = 0 := by
    rw [show (fun y => NavierStokes.divergence v (coords.symm y)) =
        (fun y => ∑ i, f' i y (Pi.single i 1)) from funext (fun y => (hsum y).symm), h]
    apply Finset.sum_eq_zero
    intro i hi
    have he : (fun x : Fin 2 → ℝ => f i (i.insertNth 1 x)) =
        (fun x => f i (i.insertNth 0 x)) := by
      funext x
      dsimp [f]
      rw [insert_front_back, hp]
    simp only [Pi.one_apply, Pi.zero_apply]
    rw [he, sub_self]
  calc
    (∫ x in cube, NavierStokes.divergence v x) =
        ∫ y in Icc (0 : Coord) 1, NavierStokes.divergence v (coords.symm y) := by
      rw [← (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
        coords.toHomeomorph.measurableEmbedding]
      simp only [cube, coords, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    _ = 0 := hz

end Benchmarks.NSEnergyCube
#print axioms Benchmarks.NSEnergyCube.volume_cube
#print axioms Benchmarks.NSEnergyCube.isCompact_cube
#print axioms Benchmarks.NSEnergyCube.continuous_integrableOn_cube
#print axioms Benchmarks.NSEnergyCube.integral_divergence_cube
