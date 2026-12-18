prelude
import Foundations.ZFC.Extensionality
import Foundations.ZFC.Separation
import Langlands.SetTheory.Trajectories

/-!
# Power Set

A trajectory visits subsets of its support. The finite
and infinite trajectory correspondences are in `SetTheory/Trajectories.lean`.

For a nested set a, take every selection of its branches as an index.
Each selection gives a subset. Conversely, a subset b is recovered by
keeping precisely the branches whose members belong to b. This works
even when several branches represent the same member.
-/
value powerTree (a : Tree) : Tree := collect (selectBranches a)

proof powerSet :=
  let mem (x a : Tree) := (extension a).2 x
  let subset (b a : Tree) := ∀ x, mem x b → mem x a
  let iff (p q : Prop) := And (p → q) (q → p)
  have law (a b : Tree) : iff (mem b (powerTree a)) (subset b a) :=
    let image := hierarchy.right.right.left (selectBranches a) b
    have inside (h : mem b (powerTree a)) : subset b a :=
      image.left h _ fun keep eq x u =>
        let v := hierarchy.right.left.left x b _ eq u
        (separation.right a keep x).left v _ fun i _ e _ give => give i e
    have included (h : subset b a) : mem b (powerTree a) :=
      let belongs (x : Tree) := mem x b
      let cut := separation.left a belongs (fun x y => extensionality.right x y b)
      let keep (i : Branch a) := belongs (child a i)
      image.right fun _ give => give keep ((extensionality.left b (separate a belongs)).left
        fun x => ⟨fun u => (cut x).right ⟨h x u,u⟩, fun u => ((cut x).left u).right⟩)
    ⟨inside,included⟩
  And.intro law trajectories
