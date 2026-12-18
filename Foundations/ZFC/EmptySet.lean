prelude
import Foundations.ZFC.Extensionality
import Langlands.SetTheory.EmptyTick

/-!
# Empty Set

The empty tick has no points to index a child. Its set has no members.
Extensionality gives uniqueness, including for other presentations.
-/
value emptyTree : Tree :=
  let absent := emptyTick.left.right.right.right.right.right
  let member (x : Char) := (symbols «∅»).recOn (motive := fun _ => Prop)
    False (fun y _ rest => Or (Eq y x) rest)
  collect (fun p : Sigma Char member => False.elim (absent p.1 p.2))

proof emptySet :=
  let mem (x a : Tree) := (extension a).2 x
  let empty (a : Tree) := ∀ x, Not (mem x a)
  have noneInside : empty emptyTree :=
    fun _ h => h False fun i _ => emptyTick.left.right.right.right.right.right i.1 i.2
  have unique (a : Tree) (h : empty a) : (extension a).1 emptyTree :=
    (extensionality.left a emptyTree).left fun x =>
      ⟨fun e => False.elim (h x e), fun e => False.elim (noneInside x e)⟩
  And.intro noneInside unique
