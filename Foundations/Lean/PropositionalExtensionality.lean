import Init

namespace Ordinary

universe a

theorem sameAnswerAt {α : Type a} (x : α) (p q : α → Prop)
    [Decidable (p x)] [Decidable (q x)] :
    decide (p x) = decide (q x) ↔ (p x ↔ q x) := by
  constructor
  · intro e
    exact ⟨fun hp => of_decide_eq_true (e ▸ decide_eq_true hp),
      fun hq => of_decide_eq_true (e.symm ▸ decide_eq_true hq)⟩
  · intro h
    if hp : p x then
      exact (decide_eq_true hp).trans (decide_eq_true (h.mp hp)).symm
    else
      exact (decide_eq_false hp).trans (decide_eq_false (fun hq => hp (h.mpr hq))).symm

theorem sameAnswer {p q : Prop} [Decidable p] [Decidable q] :
    decide p = decide q ↔ (p ↔ q) :=
  sameAnswerAt () (fun _ => p) (fun _ => q)

end Ordinary
