import GeometryHodgeCertificates
import HodgeConjecture.Statement
import Other.AlgebraicGeometry.Hodge.DimensionZero

/-!
Known cases of the actual Hodge target, using the pinned upstream proofs added
in inventions/checker/third_party/hodge/extra-source.json. These are mathematical consequences of
the standard geometric definitions, not a newly derived interpretation of FTN.
In particular, no arbitrary "cycle class" map is supplied as an assumption.
-/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace Benchmarks.HodgeCases

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom]

/-- Actual codimension-zero Hodge inclusion in every dimension. -/
theorem codimension_zero :
    Hdg^0(X; ℚ) ≤ algebraicCycleClassSpan X 0 :=
  (rationalHodgeClasses_zero_eq_algebraicCycleClassSpan X).le

/-- All codimensions of the actual conjecture for a zero-dimensional variety. -/
theorem dimension_zero (hd : dim X.left = 0) (p : ℕ) :
    Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  rationalHodgeClasses_le_algebraicCycleClassSpan_of_dimension_zero X hd p

/-- Above the dimension, both sides vanish in the actual cohomology/cycle model. -/
theorem above_dimension (p : ℕ) (hd : dim X.left < p) :
    Hdg^p(X; ℚ) = algebraicCycleClassSpan X p := by
  rw [hodgeClasses_eq_bot_of_lt ℚ X hd,
    algebraicCycleClassSpan_eq_bot_of_lt X (dim X.left) p hd]

/-- Degree-zero classes have actual finite rational cycle certificates. -/
theorem degree_zero_certificate (a : H^(2 * 0)(X; ℚ)) :
    ∃ c : HodgeCertificates.Certificate X 0,
      HodgeCertificates.evaluate X 0 c = a := by
  apply (HodgeCertificates.mem_span_iff_finite_certificate X 0 a).mp
  rw [algebraicCycleClassSpan_zero_eq_top]
  exact Submodule.mem_top

/-- A nonvacuity check: the real constructed certificate map has a nonzero
value, detected by the class of the whole variety. -/
theorem certificate_has_nonzero_value :
    ∃ c : HodgeCertificates.Certificate X 0,
      HodgeCertificates.evaluate X 0 c ≠ 0 := by
  classical
  let x : HodgeCertificates.Component X 0 :=
    ⟨genericPoint X.left, coheight_genericPoint_eq_zero X⟩
  refine ⟨Finsupp.single x 1, ?_⟩
  rw [HodgeCertificates.evaluate_single, one_smul]
  exact cycleComponentSheafClass_genericPoint_ne_zero X

end Benchmarks.HodgeCases

#print axioms Benchmarks.HodgeCases.codimension_zero
#print axioms Benchmarks.HodgeCases.dimension_zero
#print axioms Benchmarks.HodgeCases.above_dimension
#print axioms Benchmarks.HodgeCases.degree_zero_certificate
#print axioms Benchmarks.HodgeCases.certificate_has_nonzero_value
