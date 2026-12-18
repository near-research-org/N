prelude
import Langlands.SetTheory.Hierarchy

/-!
# Separation

Retain the branches carrying evidence of the condition. No decision
procedure is needed. A property of sets must respect set equality.
-/
value selectBranches (a : Tree) (keep : Branch a → Prop) : Tree :=
  collect (fun i : Sigma (Branch a) keep => child a i.1)

value separate (a : Tree) (p : Tree → Prop) : Tree :=
  selectBranches a (fun i => p (child a i))

proof separation :=
  let same (a b : Tree) := (extension a).1 b
  let mem (x a : Tree) := (extension a).2 x
  let iff (p q : Prop) := And (p → q) (q → p)
  have selected (a : Tree) (keep : Branch a → Prop) (x : Tree) :
      iff (mem x (selectBranches a keep))
        (∀ Q : Prop, (∀ i, keep i → same x (child a i) → Q) → Q) :=
    let rule := hierarchy.right.right.left (fun i : Sigma (Branch a) keep => child a i.1) x
    ⟨fun h Q give => rule.left h Q fun i => give i.1 i.2,
     fun h => rule.right fun Q give => h Q fun i u => give ⟨i,u⟩⟩
  have law (a : Tree) (p : Tree → Prop) (respect : ∀ x y, same x y → p x → p y) (x : Tree) :
      iff (mem x (separate a p)) (And (mem x a) (p x)) :=
    let rule := selected a (fun i => p (child a i)) x
    ⟨fun h => rule.left h _ fun i u e =>
       ⟨fun _ give => give i e, respect _ x (hierarchy.left.right.left _ _ e) u⟩,
     fun h => rule.right fun Q give => h.left Q fun i e => give i (respect x _ e h.right) e⟩
  And.intro law selected
