import FTN
import HodgeDefinitions
import HodgeConjecture.Statement
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Finite certificates for the actual cycle-class target. The upstream statement
uses a supremum of one-dimensional spans. These lemmas replace that presentation
by a checked finite rational combination of actual codimension-p components.
This is witness infrastructure, not a proof that every Hodge class has a witness.
No new geometry is assumed to follow from FTN merely because FTN is imported.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace Benchmarks.HodgeCertificates

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom] (p : ℕ)

/-- The actual integral closed subvarieties, identified by their generic points. -/
abbrev Component := {x : X.left // Order.coheight x = p}

def componentClass (x : Component X p) : H^(2 * p)(X; ℚ) :=
  cycleComponentSheafClass X x.val x.property

/-- A certificate has finitely many rational coefficients, indexed by actual components. -/
abbrev Certificate := Component X p →₀ ℚ

def evaluate : Certificate X p →ₗ[ℚ] H^(2 * p)(X; ℚ) :=
  Finsupp.linearCombination ℚ (componentClass X p)

theorem span_eq_component_span :
    algebraicCycleClassSpan X p = Submodule.span ℚ (Set.range (componentClass X p)) := by
  apply le_antisymm
  · apply sSup_le
    rintro S ⟨x, hx, rfl⟩
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨x, rfl⟩
    apply (le_sSup (s := {Submodule.span ℚ {cycleComponentSheafClass X x hx} |
      (x : X.left) (hx : Order.coheight x = p)}) ⟨x.val, x.property, rfl⟩)
    exact Submodule.subset_span (Set.mem_singleton _)

theorem span_eq_certificate_range :
    algebraicCycleClassSpan X p = LinearMap.range (evaluate X p) := by
  rw [span_eq_component_span, evaluate, Finsupp.range_linearCombination]

/-- Exact certificate checking suffices for the algebraicity half of the target. -/
theorem evaluate_mem_span (c : Certificate X p) :
    evaluate X p c ∈ algebraicCycleClassSpan X p := by
  rw [span_eq_certificate_range]
  exact ⟨c, rfl⟩

/-- Every membership proof entails a finite certificate, not just a limiting
sequence or a numeric approximation to an algebraic class. -/
theorem mem_span_iff_finite_certificate (a : H^(2 * p)(X; ℚ)) :
    a ∈ algebraicCycleClassSpan X p ↔ ∃ c : Certificate X p, evaluate X p c = a := by
  rw [span_eq_certificate_range, LinearMap.mem_range]

theorem evaluate_single (x : Component X p) (q : ℚ) :
    evaluate X p (Finsupp.single x q) = q • componentClass X p x := by
  classical
  simp [evaluate]

end Benchmarks.HodgeCertificates

#print axioms Benchmarks.HodgeCertificates.mem_span_iff_finite_certificate
#print axioms Benchmarks.HodgeCertificates.evaluate_single
