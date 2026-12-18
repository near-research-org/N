prelude
import Foundations.ZFC.Extensionality
import Langlands.SetTheory.Support

/-!
# Union

Follow two membership steps. A branch picks a set and a second branch
picks one of its members. These pairs of indices give the branches of
the union. No bounding set has to be supplied.

`SetTheory/Support.lean` gives the corresponding union of a trajectory.
-/
type Grandchild (a : Tree) := Sigma (Branch a) (fun i => Branch (child a i))
value descend (a : Tree) (p : Grandchild a) : Tree := child (child a p.1) p.2
value unionTree (a : Tree) : Tree := collect (descend a)

proof union :=
  let mem (x a : Tree) := (extension a).2 x
  let occurs (x a : Tree) := ∀ Q : Prop, (∀ y, mem y a → mem x y → Q) → Q
  let iff (p q : Prop) := And (p → q) (q → p)
  have law (a x : Tree) : iff (mem x (unionTree a)) (occurs x a) :=
    let image := hierarchy.right.right.left (descend a) x
    ⟨fun h Q give => image.left h Q fun p e =>
       give (child a p.1) (fun _ g => g p.1 (hierarchy.left.left _)) (fun _ g => g p.2 e),
     fun h => image.right fun Q give => h Q fun y hy hx =>
       hy Q fun i e => hierarchy.right.left.left x y _ e hx Q fun j => give ⟨i,j⟩⟩
  And.intro law supportUnion
