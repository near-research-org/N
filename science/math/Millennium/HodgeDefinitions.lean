import FTN
import HodgeConjecture.Statement

/- The dedicated HodgeConjecture library constructs the actual analytic space,
Hodge classes and cycle classes. Source and integration revisions are recorded
in inventions/checker/third_party/hodge/source.json. No unproved conjecture is imported. -/

#print axioms HodgeConjecture

open CategoryTheory AlgebraicGeometry

/-- A small point-definition control: Spec C has its identity C-point. This
checks the use of morphisms over C, not the fidelity of the whole formalization. -/
theorem Benchmarks.complex_point_nonempty :
    Nonempty (ComplexPoint (Over.mk (𝟙 (Spec ↧ℂ)))) :=
  ⟨𝟙 _⟩

#print axioms Benchmarks.complex_point_nonempty
