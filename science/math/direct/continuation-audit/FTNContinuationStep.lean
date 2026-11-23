import FTNTwoInputPreview

/-! Semantic check of the proposed overlapping-range continuation step.
The construction remains conditional on an actual compatible next patch.
It does not assert that all requested extensions exist. -/
namespace FTNContinuationStep
open FTNNative FTNTwoInputPreview FTNCRRateTable Set Filter Topology
open scoped FTNSurfaceSyntax
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def join (U : Set ℂ) (G H : Field) : Field := by
  classical
  exact fun x y => if argument x y ∈ U then G x y else H x y

@[simp] theorem read_join (U : Set ℂ) (G H : Field) (z : ℂ) :
    readField (join U G H) z = if z ∈ U then readField G z else readField H z := by
  classical
  simp only [readField, join, argument_powers]
  split_ifs <;> rfl

theorem join_respects (U : Set ℂ) (G H : Field)
    (hG : RespectsDistance G) (hH : RespectsDistance H) :
    RespectsDistance (join U G H) := by
  classical
  intro x y x' y' hx hy
  have ha : argument x y = argument x' y' := Complex.ext hx hy
  simp only [join, ha]
  split_ifs
  · exact hG x y x' y' hx hy
  · exact hH x y x' y' hx hy

theorem join_on_left (U : Set ℂ) (G H : Field) :
    EqOn (readField (join U G H)) (readField G) U := by
  intro z hz
  simp [hz]

theorem join_on_right (U V : Set ℂ) (G H : Field)
    (hag : EqOn (readField G) (readField H) (U ∩ V)) :
    EqOn (readField (join U G H)) (readField H) V := by
  intro z hz
  by_cases hu : z ∈ U
  · simpa [hu] using hag ⟨hu, hz⟩
  · simp [hu]

/-- The same accepted PDE rate relation survives a compatible continuation
step over the union. Openness ensures the full derivative, not only separate
partial derivatives, is preserved across the overlap. -/
theorem join_regular (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (G H : Field)
    (hG : ∀ z ∈ U, DifferentiableAt ℝ (readField G) z ∧
      RateTable (fderiv ℝ (readField G) z))
    (hH : ∀ z ∈ V, DifferentiableAt ℝ (readField H) z ∧
      RateTable (fderiv ℝ (readField H) z))
    (hag : EqOn (readField G) (readField H) (U ∩ V)) :
    ∀ z ∈ U ∪ V, DifferentiableAt ℝ (readField (join U G H)) z ∧
      RateTable (fderiv ℝ (readField (join U G H)) z) := by
  intro z hz
  rcases hz with hz | hz
  · have he : readField (join U G H) =ᶠ[𝓝 z] readField G := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact join_on_left U G H hw
    exact ⟨(hG z hz).1.congr_of_eventuallyEq he,
      he.fderiv_eq (𝕜 := ℝ) ▸ (hG z hz).2⟩
  · have he : readField (join U G H) =ᶠ[𝓝 z] readField H := by
      filter_upwards [hV.mem_nhds hz] with w hw
      exact join_on_right U V G H hag hw
    exact ⟨(hH z hz).1.congr_of_eventuallyEq he,
      he.fderiv_eq (𝕜 := ℝ) ▸ (hH z hz).2⟩

end FTNContinuationStep
#print axioms FTNContinuationStep.join_regular
#print axioms FTNContinuationStep.join_respects
