import ProofConstruction.PrimeArithmetic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!+Faithfulness of fixed, independent prime labels.

For an injective assignment of genuine primes, a numerical equality reflects
back to the original constructive prime isomorphism. The intermediate theorem
identifies every abstract axis multiplicity with the corresponding numerical
prime valuation. No ordering or surjectivity of the assignment is required.
This concerns bare finite prime compositions, not arbitrary arithmetic trees.
-/
namespace PrimeFoundation.Spin
open RHSerialization.Native ProofConstruction.Arithmetic
noncomputable section

private theorem prime_labels_infinite : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime

/-- An actual faithful assignment, enumerating every prime starting at two. -/
def canonicalPrimeAssignment : PrimeAssignment where
  labels k := ⟨Nat.nth Nat.Prime k,
    Or.inr (Nat.nth_mem_of_infinite prime_labels_infinite k)⟩
  prime_labels := Nat.nth_mem_of_infinite prime_labels_infinite
  injective_labels := Nat.nth_injective prime_labels_infinite

theorem canonicalPrimeAssignment_covers {p : ℕ} (hp : p.Prime) :
    ∃ k, (canonicalPrimeAssignment.labels k).val = p :=
  ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩

def naturalValue (assignment : PrimeAssignment) : Spin → ℕ
  | .unit => 1
  | .axis k => (assignment.labels k).val
  | .compose a b => naturalValue assignment a * naturalValue assignment b

theorem naturalValue_pos (assignment : PrimeAssignment) :
    ∀ a : Spin, 0 < naturalValue assignment a
  | .unit => Nat.zero_lt_one
  | .axis k => (assignment.prime_labels k).pos
  | .compose a b => Nat.mul_pos (naturalValue_pos assignment a)
      (naturalValue_pos assignment b)

theorem toExpr_eval_naturalValue (assignment : PrimeAssignment) (z : ℂ) :
    ∀ a : Spin, (toExpr assignment.labels a).eval z = naturalValue assignment a
  | .unit => by simp [toExpr, naturalValue]
  | .axis _ => rfl
  | .compose a b => by
      simp only [toExpr, Expr.eval, naturalValue, Nat.cast_mul,
        toExpr_eval_naturalValue assignment z a,
        toExpr_eval_naturalValue assignment z b]

/-- Each prime label counts precisely its own independent axis occurrences. -/
theorem factorization_naturalValue (assignment : PrimeAssignment) (k : ℕ) :
    ∀ a : Spin,
      (naturalValue assignment a).factorization (assignment.labels k).val =
        along k (normal a).steps
  | .unit => by simp [naturalValue, normal, Point.origin, along]
  | .axis j => by
      by_cases hjk : j = k
      · subst j
        simp [naturalValue, assignment.prime_labels k, normal, Point.axis, along]
      · have hlabel : (assignment.labels j).val ≠ (assignment.labels k).val :=
          fun h => hjk (assignment.injective_labels h)
        simp [naturalValue, assignment.prime_labels j, hlabel, normal,
          Point.axis, along, hjk]
  | .compose a b => by
      rw [naturalValue, Nat.factorization_mul
        (Nat.ne_of_gt (naturalValue_pos assignment a))
        (Nat.ne_of_gt (naturalValue_pos assignment b)), Finsupp.add_apply,
        factorization_naturalValue assignment k a,
        factorization_naturalValue assignment k b]
      exact (Point.along_compose k (normal a) (normal b)).symm

theorem PrimeAssignment.iso_of_naturalValue_eq (assignment : PrimeAssignment)
    {a b : Spin} (h : naturalValue assignment a = naturalValue assignment b) :
    Iso a b := by
  apply Iso.complete
  apply Point.ext
  apply Rises.eq_of_along (normal a).rises (normal b).rises
  intro k
  rw [← factorization_naturalValue assignment k a,
    ← factorization_naturalValue assignment k b, h]

/-- Fixed independent prime labels reflect semantic equality into derivations. -/
theorem PrimeAssignment.iso_iff_eval_eq (assignment : PrimeAssignment)
    (a b : Spin) (z : ℂ) :
    Iso a b ↔ (toExpr assignment.labels a).eval z = (toExpr assignment.labels b).eval z := by
  constructor
  · intro h
    exact ((h.toArithmetic assignment.labels (fun _ => True)).sound z trivial).2.2
  · intro h
    rw [toExpr_eval_naturalValue, toExpr_eval_naturalValue] at h
    exact assignment.iso_of_naturalValue_eq (Nat.cast_injective h)

/-- The domain must contain an input for conditional equality to reflect back. -/
theorem PrimeAssignment.iso_iff_equivalentOn (assignment : PrimeAssignment)
    (a b : Spin) (D : ℂ → Prop) (inhabited : ∃ z, D z) :
    Iso a b ↔ EquivalentOn D (toExpr assignment.labels a) (toExpr assignment.labels b) := by
  constructor
  · intro h
    exact (h.toArithmetic assignment.labels D).sound
  · intro h
    obtain ⟨z, hz⟩ := inhabited
    exact (assignment.iso_iff_eval_eq a b z).2 (h z hz).2.2

/-- Native arithmetic certificates neither lose nor invent identities of bare
prime compositions under a fixed independent assignment and inhabited domain. -/
theorem PrimeAssignment.iso_iff_certificate (assignment : PrimeAssignment)
    (a b : Spin) (D : ℂ → Prop) (inhabited : ∃ z, D z) :
    Iso a b ↔ Certificate D (toExpr assignment.labels a) (toExpr assignment.labels b) := by
  constructor
  · exact fun h => h.toArithmetic assignment.labels D
  · intro h
    exact (assignment.iso_iff_equivalentOn a b D inhabited).2 h.sound

#print axioms factorization_naturalValue
#print axioms canonicalPrimeAssignment_covers
#print axioms PrimeAssignment.iso_iff_eval_eq
#print axioms PrimeAssignment.iso_iff_equivalentOn
#print axioms PrimeAssignment.iso_iff_certificate

end
end PrimeFoundation.Spin
