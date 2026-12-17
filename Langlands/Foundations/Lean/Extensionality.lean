import Foundations.Lean.PropositionalExtensionality

/-!
# Extensionality for sets in ordinary Lean

Represent a set by its membership predicate. Propositional extensionality
turns each equivalence into equality. Function extensionality then gives
equality of the predicates. Lean derives `funext` using `Quot.sound`.

| Result | Lean axioms used |
| --- | --- |
| `sameMembership` | None |
| `samePropositions` | `propext` |
| `setExtensionality` | `propext`, `Quot.sound` |

This comparison compiles separately from the axiom-free N correspondence.
-/
namespace Ordinary

theorem setExtensionality {α : Type u} {A B : α → Prop}
    (same : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (same x)

theorem direction : members [1, 2, 3] = members [1, 3, 2] ∧ [1, 2, 3] ≠ [1, 3, 2] :=
  ⟨funext (samePropositions 1 2 3), by decide⟩

theorem phase : members [1, 1, 2] = members [1, 2, 1] ∧ [1, 1, 2] ≠ [1, 2, 1] :=
  ⟨funext phaseLoss.left, by decide⟩

theorem noPredictor (next : (Nat → Prop) → Nat → Nat → Nat) :
    ¬ ∀ a b tail, next (members (a :: b :: tail)) (a :: b :: tail).length a = b := by
  intro correct
  have first : next (members [1, 1, 2]) 3 1 = 1 := correct 1 1 [2]
  rw [phase.left] at first
  exact (by decide : (1 : Nat) ≠ 2) (first.symm.trans (correct 1 2 [1]))

end Ordinary
