import Init

namespace Ordinary

universe a

theorem emptyFromSeparation {U : Type a} (mem : U → U → Prop) (a : U)
    (difference : ∀ s t, ∃ d, ∀ x, mem x d ↔ mem x s ∧ ¬ mem x t) :
    ∃ e, ∀ x, ¬ mem x e :=
  let ⟨e, spec⟩ := difference a a
  ⟨e, fun x h =>
    let both := (spec x).mp h
    both.2 both.1⟩

end Ordinary
