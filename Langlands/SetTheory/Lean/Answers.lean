import Init

/-!
# Decidable observations

For decidable propositions, logical equivalence is exactly equality of
their Boolean answers.
-/
namespace Ordinary

-- Equivalent decidable propositions give literally equal observations.
theorem sameAnswer {p q : Prop} [Decidable p] [Decidable q] :
    decide p = decide q ↔ (p ↔ q) := by
  constructor
  · intro e
    exact ⟨fun hp => of_decide_eq_true (e ▸ decide_eq_true hp),
      fun hq => of_decide_eq_true (e.symm ▸ decide_eq_true hq)⟩
  · intro h
    if hp : p then
      exact (decide_eq_true hp).trans (decide_eq_true (h.mp hp)).symm
    else
      exact (decide_eq_false hp).trans (decide_eq_false (fun hq => hp (h.mpr hq))).symm

-- The three-tick observation is evaluated directly from equality of labels.
theorem phaseAnswers {α : Type u} [DecidableEq α] (a b c x : α) :
    decide (x = a ∨ x = b ∨ x = c) = decide (x = a ∨ x = c ∨ x = b) :=
  sameAnswer.mpr ⟨Or.imp_right Or.symm, Or.imp_right Or.symm⟩

end Ordinary
