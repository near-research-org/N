import Init

/-!
# Membership and traversal

Swapping two ticks preserves all membership answers. It can change the
next tick even when the period and the current tick stay fixed. A predictor
using only membership must give the same answer on equivalent predicates.
Recording the phase of each occurrence recovers the whole list.
-/
namespace Ordinary

def members {α : Type u} (ticks : List α) : α → Prop := fun x => x ∈ ticks

-- Read one traversal from phase zero. No phase beyond its period is occupied.
def occurs {α : Type u} : List α → Nat → α → Prop
  | [], _, _ => False
  | y :: _, 0, x => y = x
  | _ :: ys, i + 1, x => occurs ys i x

private theorem swap {α : Type u} {a b c x : α} :
    x ∈ [a, b, c] → x ∈ [a, c, b]
  | .head _ => .head _
  | .tail _ (.head _) => .tail _ (.tail _ (.head _))
  | .tail _ (.tail _ (.head _)) => .tail _ (.head _)
  | .tail _ (.tail _ (.tail _ h)) => nomatch h

theorem sameMembership {α : Type u} (a b c x : α) :
    members [a, b, c] x ↔ members [a, c, b] x :=
  ⟨swap, swap⟩

theorem phaseLoss :
    (∀ x, members [1, 1, 2] x ↔ members [1, 2, 1] x) ∧
    occurs [1, 1, 2] 1 1 ∧ ¬ occurs [1, 2, 1] 1 1 :=
  ⟨sameMembership 1 1 2, rfl, (by decide : (2 : Nat) ≠ 1)⟩

theorem direction : (∀ x, members [1, 2, 3] x ↔ members [1, 3, 2] x) ∧
    [1, 2, 3] ≠ [1, 3, 2] :=
  ⟨sameMembership 1 2 3, by decide⟩

theorem phase : (∀ x, members [1, 1, 2] x ↔ members [1, 2, 1] x) ∧
    [1, 1, 2] ≠ [1, 2, 1] :=
  ⟨phaseLoss.left, by decide⟩

theorem noPredictor (next : (Nat → Prop) → Nat → Nat → Nat)
    (respects : ∀ A B, (∀ x, A x ↔ B x) → ∀ n x, next A n x = next B n x) :
    ¬ ∀ a b tail, next (members (a :: b :: tail)) (a :: b :: tail).length a = b := by
  intro correct
  have first : next (members [1, 1, 2]) 3 1 = 1 := correct 1 1 [2]
  have second : next (members [1, 2, 1]) 3 1 = 2 := correct 1 2 [1]
  exact (by decide : (1 : Nat) ≠ 2)
    (first.symm.trans ((respects _ _ phase.left 3 1).trans second))

-- With phase included, logical equivalence alone recovers the whole list.
theorem indexed {α : Type u} {xs ys : List α}
    (same : ∀ i x, occurs xs i x ↔ occurs ys i x) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim ((same 0 y).mpr rfl)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim ((same 0 x).mp rfl)
    | cons y ys =>
      have head : x = y := (same 0 y).mpr rfl
      have tail : xs = ys := ih (fun i => same (i + 1))
      exact congr (congrArg List.cons head) tail

end Ordinary
