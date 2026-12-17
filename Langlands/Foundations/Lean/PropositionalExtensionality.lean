import Init

/-!
# Propositional extensionality

For each tick x, ask “Does x occur?” Swapping the last two ticks preserves
both directions of the answer. `sameMembership` proves this without axioms.
Lean's `propext` turns each equivalence into equality of propositions.

The question already omitted phase. At phase 1, the two traversals
1 → 1 → 2 and 1 → 2 → 1 give opposite answers to “Is this tick 1?”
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

theorem samePropositions {α : Type u} (a b c x : α) :
    members [a, b, c] x = members [a, c, b] x :=
  propext (sameMembership a b c x)

-- Even equality of every membership proposition leaves the next tick open.
theorem phaseLoss :
    (∀ x, members [1, 1, 2] x = members [1, 2, 1] x) ∧
    occurs [1, 1, 2] 1 1 ∧ ¬ occurs [1, 2, 1] 1 1 :=
  ⟨samePropositions 1 1 2, rfl, (by decide : (2 : Nat) ≠ 1)⟩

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
