prelude
import Foundations.ZFC.EmptySet
import Langlands.SetTheory.Ordinal

/-!
# Infinity

Collect one set for each order on the time axis. The first is empty.
At each advance, retain every previous member and add the previous
set itself. This gives the von Neumann successor x ∪ {x}.

The resulting tree contains the empty set and is closed under successor,
including for different presentations of the same member.
-/
proof infinity :=
  let same (a b : Tree) := (extension a).1 b
  let mem (x a : Tree) := (extension a).2 x
  let iff (P Q : Prop) := And (P → Q) (Q → P)
  let refl := hierarchy.left.left
  let sym := hierarchy.left.right.left
  let trans := hierarchy.left.right.right
  let subst := hierarchy.right.left.left
  let ext := hierarchy.right.left.right

  -- No branches at zero. At a successor, none indexes the new member.
  let zero := emptyTree
  let branches (x : Tree) (i : Option (Branch x)) : Tree :=
    match i with | none => x | some j => child x j
  let successor (x : Tree) := collect (branches x)
  let empty := emptySet.left
  have step (x z : Tree) : iff (mem z (successor x)) (Or (mem z x) (same z x)) :=
    let rule := hierarchy.right.right.left (branches x) z
    ⟨fun h => rule.left h _ fun i => match i with
       | none => Or.inr
       | some j => fun e => Or.inl (fun _ give => give j e),
     fun h => rule.right fun Q give =>
       Or.rec (fun u => u Q fun j => give (some j)) (give none) h⟩
  have respects (x y : Tree) (e : same x y) : same (successor x) (successor y) :=
    let move (a b z : Tree) (ab : same a b) (h : mem z (successor a)) :=
      (step b z).right (Or.rec (fun u => Or.inl (subst z a b ab u))
        (fun u => Or.inr (trans z a b u ab)) ((step a z).left h))
    ext _ _ fun z => ⟨move x y z e, move y x z (sym x y e)⟩

  -- Ordinal.lean puts position n at order n+1. Every position occurs.
  let time (t : Nat) :=
    ∀ Q : Prop, (∀ n : Nat, (∀ R : Prop, (∀ i : Fin n, Eq i.val.succ t → R) → R) → Q) → Q
  let position (t : Nat) := t.casesOn (motive := fun _ => Nat) 0 id
  let numeral (n : Nat) := n.recOn (motive := fun _ => Tree) zero (fun _ => successor)
  let stage (t : Sigma Nat time) := numeral (position t.1)
  let omega := collect stage
  have included (x : Tree) (n : Nat) (e : same x (numeral n)) : mem x omega :=
    (hierarchy.right.right.left stage x).right fun _ give =>
      give ⟨n.succ,(ordinals.right.right.left.left n).left⟩ e
  have closed (x : Tree) (h : mem x omega) : mem (successor x) omega :=
    (hierarchy.right.right.left stage x).left h _ fun t e =>
      included (successor x) (position t.1).succ (respects x (stage t) e)
  show And (And (mem zero omega) (∀ z, Not (mem z zero)))
      (And (∀ x, mem x omega → mem (successor x) omega)
           (∀ x z, iff (mem z (successor x)) (Or (mem z x) (same z x)))) from
    ⟨⟨included zero 0 (refl zero),empty⟩,closed,step⟩
