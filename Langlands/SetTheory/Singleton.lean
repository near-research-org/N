import Langlands.SetTheory.Hierarchy

-- The ZFC constructions for EmptySet, Pairing and Separation are still missing.

/-!
# Propositions as subsets of one point

Use Separation on {∅}. Membership of ∅ recovers the proposition.
Extensionality then identifies the two subsets exactly when the
propositions imply each other. Recovering Lean equality of the original
propositions requires the encoding to reflect that equality. The last
equivalence isolates this requirement in both directions.
-/
value truthSet (p : Prop) : Tree :=
  separate (pairTree emptyTree emptyTree) (fun _ => p)

proof singleton :=
  let same (a b : Tree) := (extension a).1 b
  let mem (x a : Tree) := (extension a).2 x
  let iff (p q : Prop) := And (p → q) (q → p)
  let e := emptyTree
  let one := pairTree e e
  let cut (p : Prop) := separation.left one (fun _ => p) (fun _ _ _ h => h)
  have read (p : Prop) : iff (mem e (truthSet p)) p :=
    ⟨fun h => ((cut p e).left h).right,
     fun h => (cut p e).right ⟨(pairing.right e e).right (hierarchy.left.left e),h⟩⟩
  have transfer (p q : Prop) (f : p → q) (x : Tree) (h : mem x (truthSet p)) :
      mem x (truthSet q) :=
    let u := (cut p x).left h
    (cut q x).right ⟨u.left,f u.right⟩
  have law (p q : Prop) : iff (same (truthSet p) (truthSet q)) (iff p q) :=
    let ext := extensionality.left (truthSet p) (truthSet q)
    ⟨fun h =>
       let atPoint := ext.right h e
       ⟨fun hp => (read q).left (atPoint.left ((read p).right hp)),
        fun hq => (read p).left (atPoint.right ((read q).right hq))⟩,
     fun h => ext.left fun x => ⟨transfer p q h.left x,transfer q p h.right x⟩⟩
  let reflects := ∀ p q, same (truthSet p) (truthSet q) → Eq p q
  let propExt := ∀ p q, iff p q → Eq p q
  have criterion : iff reflects propExt :=
    ⟨fun inj p q h => inj p q ((law p q).right h),
     fun ext p q h => ext p q ((law p q).left h)⟩
  And.intro read (And.intro law criterion)
