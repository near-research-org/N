prelude
import Langlands.SetTheory.Hierarchy
import Langlands.Primes.Time.«2»

/-!
# Pairing

The two phases index two sets, which may themselves have members.
When both phases carry the same set, the pair is a singleton.
-/
value pairAt (a b : Tree) (i : Fin (Category.period Primes.Time.«2»)) : Tree :=
  i.val.casesOn (motive := fun _ => Tree) a (fun _ => b)

value pairTree (a b : Tree) : Tree := collect (pairAt a b)

proof pairing :=
  let same (a b : Tree) := (extension a).1 b
  let mem (x a : Tree) := (extension a).2 x
  let iff (p q : Prop) := And (p → q) (q → p)
  have pair (a b x : Tree) : iff (mem x (pairTree a b)) (Or (same x a) (same x b)) :=
    let rule := hierarchy.right.right.left (pairAt a b) x
    ⟨fun h => rule.left h _ fun i => match i with
       | ⟨.zero,_⟩ => Or.inl
       | ⟨.succ _,_⟩ => Or.inr,
     fun h => rule.right fun _ give => Or.rec (give ⟨0,rfl⟩) (give ⟨1,rfl⟩) h⟩
  have singleton (a x : Tree) : iff (mem x (pairTree a a)) (same x a) :=
    ⟨fun h => Or.rec id id ((pair a a x).left h), fun h => (pair a a x).right (Or.inl h)⟩
  And.intro pair singleton
