import Init

/-!
# Empty set by Separation

Take any set A. The instance of Separation with condition x ∉ B gives
the difference A ∖ B. Choosing B = A gives a set with no members.
The set and the difference rule are explicit premises. This gives an
alternative to the derivation from Infinity in `../Dependencies.lean`.
-/
namespace Ordinary

theorem emptyFromSeparation {U : Type u} (mem : U → U → Prop) (a : U)
    (difference : ∀ s t, ∃ d, ∀ x, mem x d ↔ mem x s ∧ ¬ mem x t) :
    ∃ e, ∀ x, ¬ mem x e :=
  let ⟨e, spec⟩ := difference a a
  ⟨e, fun x h =>
    let both := (spec x).mp h
    both.2 both.1⟩

end Ordinary
