import ProofConstruction.PrimeIso
import ProofConstruction.Arithmetic

/-!
Bridge from the original prime-axis foundation to native arithmetic certificates.

A fixed assignment supplies a native unit-or-prime ring label for each abstract
axis. Every generated prime-composition isomorphism is translated, constructor
by constructor, to an arithmetic certificate. This is preservation under the
fixed assignment, not reflection for arbitrary assignments: duplicate labels
can identify different abstract axes. No new printed glyphs are introduced.
-/
namespace PrimeFoundation.Spin

open RHSerialization.Native
open ProofConstruction.Arithmetic

noncomputable section

/-- Interpret abstract prime-composition syntax under one fixed label assignment. -/
def toExpr (labels : Nat → RingLabel) : Spin → Expr
  | .unit => RHSerialization.Native.unit
  | .axis k => .ring (labels k)
  | .compose a b => .spin (toExpr labels a) (toExpr labels b)

/-- Bare compositions have no division, root, or power domain obligations. -/
theorem toExpr_defined (labels : Nat → RingLabel) (z : ℂ) :
    ∀ a : Spin, (toExpr labels a).Defined z
  | .unit => trivial
  | .axis _ => trivial
  | .compose a b => ⟨toExpr_defined labels z a, toExpr_defined labels z b⟩

theorem toExpr_definedOn (labels : Nat → RingLabel) (D : ℂ → Prop) (a : Spin) :
    DefinedOn D (toExpr labels a) := fun z _ => toExpr_defined labels z a

/-- Translate each prime-isomorphism derivation into the corresponding native
arithmetic derivation, retaining the same labels and domain throughout. -/
theorem Iso.toArithmetic {a b : Spin} (h : Iso a b)
    (labels : Nat → RingLabel) (D : ℂ → Prop) :
    Certificate D (toExpr labels a) (toExpr labels b) := by
  induction h with
  | refl a => exact .refl (toExpr_definedOn labels D a)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | unit_left a =>
    exact .trans
      (.spinComm RHSerialization.Native.unit (toExpr labels a)
        (unit_defined D) (toExpr_definedOn labels D a))
      (.spinUnit (toExpr labels a) (toExpr_definedOn labels D a))
  | unit_right a => exact .spinUnit _ (toExpr_definedOn labels D a)
  | assoc a b c =>
    exact .spinAssoc _ _ _ (toExpr_definedOn labels D a)
      (toExpr_definedOn labels D b) (toExpr_definedOn labels D c)
  | comm a b =>
    exact .spinComm _ _ (toExpr_definedOn labels D a) (toExpr_definedOn labels D b)
  | congr _ _ ih₁ ih₂ => exact .spinCongr ih₁ ih₂

/-- Normalization supplies a native certificate, not merely a value equality. -/
theorem normalization_arithmetic (labels : Nat → RingLabel) (D : ℂ → Prop) (a : Spin) :
    Certificate D (toExpr labels a) (toExpr labels (quote (normal a))) :=
  (normalization_iso a).toArithmetic labels D

/-- Equal original prime-exponent normal forms construct an actual arithmetic
certificate through the complete prime-isomorphism proof system. -/
theorem normal_eq_arithmetic {a b : Spin} (h : normal a = normal b)
    (labels : Nat → RingLabel) (D : ℂ → Prop) :
    Certificate D (toExpr labels a) (toExpr labels b) :=
  (Iso.complete h).toArithmetic labels D

theorem normal_eq_equivalentOn {a b : Spin} (h : normal a = normal b)
    (labels : Nat → RingLabel) (D : ℂ → Prop) :
    EquivalentOn D (toExpr labels a) (toExpr labels b) :=
  (normal_eq_arithmetic h labels D).sound

/-- Optional data for assignments that preserve distinct prime identities.
The general preservation theorem above does not need these stronger premises. -/
structure PrimeAssignment where
  labels : Nat → RingLabel
  prime_labels : ∀ k, (labels k).val.Prime
  injective_labels : Function.Injective (fun k => (labels k).val)

theorem PrimeAssignment.translate (assignment : PrimeAssignment)
    {a b : Spin} (h : Iso a b) (D : ℂ → Prop) :
    Certificate D (toExpr assignment.labels a) (toExpr assignment.labels b) :=
  h.toArithmetic assignment.labels D

/-- Duplicate labels explain why no converse is claimed for arbitrary
assignments, even though every forward translation remains valid. -/
theorem duplicate_labels_do_not_reflect (labels : Nat → RingLabel) (D : ℂ → Prop)
    {i j : Nat} (hij : i ≠ j) (hlabels : labels i = labels j) :
    Certificate D (toExpr labels (.axis i)) (toExpr labels (.axis j)) ∧
      ¬ Iso (.axis i) (.axis j) := by
  constructor
  · change Certificate D (.ring (labels i)) (.ring (labels j))
    rw [hlabels]
    exact .refl (fun _ _ => trivial)
  · exact fun h => hij ((axis_iso_iff i j).1 h)

#print axioms toExpr_definedOn
#print axioms Iso.toArithmetic
#print axioms normalization_arithmetic
#print axioms normal_eq_arithmetic
#print axioms normal_eq_equivalentOn
#print axioms duplicate_labels_do_not_reflect

end
end PrimeFoundation.Spin
