import GeometryHodgeCases
import HodgeConjecture.Statement

/-! The actual Hodge conjecture after closing its known codimension-zero and
dimension-zero cases. The remaining witness is a finite rational cycle of
actual components, not a freely chosen interpretation of a scalar history. -/
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint

theorem Benchmarks.hodge_progress : HodgeConjecture := by
  intro X _ _ _ p a ha
  by_cases hp : p = 0
  · subst p
    exact Benchmarks.HodgeCases.codimension_zero X ha
  by_cases hd : dim X.left = 0
  · exact Benchmarks.HodgeCases.dimension_zero X hd p ha
  by_cases hpd : dim X.left < p
  · exact (Benchmarks.HodgeCases.above_dimension X p hpd).le ha
  apply (Benchmarks.HodgeCertificates.mem_span_iff_finite_certificate X p a).mpr
  done

#print axioms Benchmarks.hodge_progress
