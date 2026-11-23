import Mathlib

namespace NCanonical

/-- Keep the witness of the first scope and its proved facts while choosing
the next witness. The type and facts of the next scope may depend on the
first witness. -/
theorem compose_scopes {α : Type*} {β : α → Type*}
    {first : α → Prop} {second : (a : α) → β a → Prop}
    (given : ∃ a, first a)
    (next : ∀ a, first a → ∃ b, second a b) :
    ∃ a, ∃ b, first a ∧ second a b := by
  obtain ⟨a, ha⟩ := given
  obtain ⟨b, hb⟩ := next a ha
  exact ⟨a, b, ha, hb⟩

end NCanonical
