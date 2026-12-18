prelude
import Langlands.SetTheory.Hierarchy
import Langlands.SetTheory.Traversals

/-!
# Extensionality

Sets are compared by matching their branches in both directions.
This agrees with having the same members. Replacing a member by an
equivalent presentation also preserves membership. See `SetTheory/Traversals.lean`
for the separate question of equality of the original trajectories.
-/
proof extensionality :=
  let same (a b : Tree) := (extension a).1 b
  let mem (x a : Tree) := (extension a).2 x
  let sym := hierarchy.left.right.left
  let move := hierarchy.right.left.left
  let agree (a b : Tree) := ∀ x, And (mem x a → mem x b) (mem x b → mem x a)
  have law (a b : Tree) : And (agree a b → same a b) (same a b → agree a b) :=
    ⟨hierarchy.right.left.right a b, fun e x => ⟨move x a b e, move x b a (sym a b e)⟩⟩
  have replace (x y a : Tree) (e : same x y) (h : mem x a) : mem y a :=
    h _ fun i u _ give => give i (hierarchy.left.right.right y x _ (sym x y e) u)
  And.intro law replace
