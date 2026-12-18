prelude
import Foundations.ToN.Kernel

/-!
# Nested sets

A tree gives a root and a family of children at each node. Each node
has a small index type, so its children may be indexed by the ticks of
a category, by all of time, or by subsets of another index type.
Induction down the branches rules out circular membership.

Two roots represent the same set when each child on either side has a
matching child on the other side, recursively. This is bisimilarity.
It ignores the names, order and multiplicity of the indices. Lean equality
of the underlying trees continues to distinguish their presentations.
-/

type Branches (A : Type) := Sigma Type (fun I => I → A)
type Tree := Sigma Type fun A => Sigma (A → Branches A) fun next =>
  Sigma A fun _ => ∀ P : A → Prop, (∀ x, (∀ i, P ((next x).2 i)) → P x) → ∀ x, P x

type Branch (s : Tree) := (s.2.1 s.2.2.1).1
value rooted (s : Tree) (x : s.1) : Tree := ⟨s.1,s.2.1,x,s.2.2.2⟩
value child (s : Tree) (i : Branch s) : Tree := rooted s ((s.2.1 s.2.2.1).2 i)

-- Attach a new root to a family of trees. Keep each old branch intact.
value collect {I : Type} (f : I → Tree) : Tree :=
  let A := Option (Sigma I fun i => (f i).1)
  let put (i : I) (x : (f i).1) : A := some ⟨i,x⟩
  let next : A → Branches A := fun a => match a with
    | .none => ⟨I, fun i => put i (f i).2.2.1⟩
    | .some ⟨i,x⟩ => ⟨((f i).2.1 x).1, fun j => put i (((f i).2.1 x).2 j)⟩
  ⟨A,next,none,fun P step =>
    have below (i : I) := (f i).2.2.2 (fun x => P (put i x)) (fun x => step (put i x))
    fun a => match a with
      | .none => step none fun i => below i (f i).2.2.1
      | .some ⟨i,x⟩ => below i x⟩

-- The two predicates of a set are equality with it and membership in it.
value extension (s : Tree) : Prod (Tree → Prop) (Tree → Prop) :=
  let matches (R : Tree → Tree → Prop) (a b : Tree) :=
    ∀ i, ∀ Q : Prop, (∀ j, R (child a i) (child b j) → Q) → Q
  let bisim (R : Tree → Tree → Prop) := ∀ a b, R a b →
    And (matches R a b) (matches (fun y x => R x y) b a)
  let same (a b : Tree) := ∀ Q : Prop, (∀ R, bisim R → R a b → Q) → Q
  (same s, fun x => ∀ Q : Prop, (∀ i, same x (child s i) → Q) → Q)

proof hierarchy :=
  let same (a b : Tree) := (extension a).1 b
  let mem (x a : Tree) := (extension a).2 x
  let iff (p q : Prop) := And (p → q) (q → p)
  let matches (R : Tree → Tree → Prop) (a b : Tree) :=
    ∀ i, ∀ Q : Prop, (∀ j, R (child a i) (child b j) → Q) → Q
  let bisim (R : Tree → Tree → Prop) := ∀ a b, R a b →
    And (matches R a b) (matches (fun y x => R x y) b a)
  have related (R : Tree → Tree → Prop) (closed : bisim R) (a b : Tree)
      (h : R a b) : same a b := fun _ give => give R closed h
  have unfold : bisim same :=
    fun a b h => h _ fun R closed ab =>
      let pair := closed a b ab
      ⟨fun i Q give => pair.left i Q fun j u => give j (related R closed _ _ u),
       fun j Q give => pair.right j Q fun i u => give i (related R closed _ _ u)⟩
  have refl (a : Tree) : same a a :=
    have identity : bisim Eq :=
      fun s t h => match t, h with
        | _, .refl _ => ⟨fun i _ give => give i rfl, fun i _ give => give i rfl⟩
    related Eq identity a a rfl
  have symm (a b : Tree) (ab : same a b) : same b a :=
    related (fun s t => same t s)
      (fun s t h => ⟨(unfold t s h).right,(unfold t s h).left⟩) b a ab
  have trans (a b c : Tree) (ab : same a b) (bc : same b c) : same a c :=
    let via (s t : Tree) := ∀ Q : Prop, (∀ v, same s v → same v t → Q) → Q
    have compose : bisim via :=
      fun s t h => h _ fun v sv vt =>
        let l := unfold s v sv
        let r := unfold v t vt
        ⟨fun i Q give => l.left i Q fun j p => r.left j Q fun k q =>
          give k fun _ use => use (child v j) p q,
         fun k Q give => r.right k Q fun j q => l.right j Q fun i p =>
          give i fun _ use => use (child v j) p q⟩
    related via compose a c fun _ give => give b ab bc

  have member (x a b : Tree) (ab : same a b) (h : mem x a) : mem x b :=
    h _ fun i xi => (unfold a b ab).left i _ fun j ij =>
      fun _ give => give j (trans _ _ _ xi ij)
  have ext (a b : Tree) (h : ∀ x, iff (mem x a) (mem x b)) : same a b :=
    let agree (s t : Tree) := ∀ x, iff (mem x s) (mem x t)
    have respect (s t : Tree) (st : same s t) : agree s t :=
      fun x => ⟨member x s t st,member x t s (symm _ _ st)⟩
    have closed : bisim agree :=
      fun s t u =>
        ⟨fun i Q give => (u (child s i)).left (fun _ g => g i (refl _)) Q fun j e =>
           give j (respect _ _ e),
         fun j Q give => (u (child t j)).right (fun _ g => g j (refl _)) Q fun i e =>
           give i (respect _ _ (symm _ _ e))⟩
    related agree closed a b h

  -- Embedding a branch under a new root preserves all its descendants.
  have copy {I : Type} (f : I → Tree) (i : I) : same (child (collect f) i) (f i) :=
    let inside (x : (f i).1) := rooted (collect f) (some ⟨i,x⟩)
    let copies (a b : Tree) := ∀ Q : Prop,
      (∀ x, Eq a (inside x) → Eq b (rooted (f i) x) → Q) → Q
    have closed : bisim copies :=
      fun _ b h => h _ fun x p q =>
        have both : And (matches copies (inside x) (rooted (f i) x))
            (matches (fun v u => copies u v) (rooted (f i) x) (inside x)) :=
          let link (j : ((f i).2.1 x).1) : copies (child (inside x) j) (child (rooted (f i) x) j) :=
            fun _ give => give (((f i).2.1 x).2 j) rfl rfl
          ⟨fun j _ give => give j (link j),fun j _ give => give j (link j)⟩
        let pair (u v : Tree) := And (matches copies u v) (matches (fun y z => copies z y) v u)
        Eq.subst (motive := fun u => pair u b) p.symm
          (Eq.subst (motive := pair (inside x)) q.symm both)
    related copies closed _ _ fun _ give => give (f i).2.2.1 rfl rfl
  have image {I : Type} (f : I → Tree) (x : Tree) :
      iff (mem x (collect f)) (∀ Q : Prop, (∀ i, same x (f i) → Q) → Q) :=
    ⟨fun h Q give => h Q fun i e => give i (trans _ _ _ e (copy f i)),
     fun h Q give => h Q fun i e => give i (trans _ _ _ e (symm _ _ (copy f i)))⟩
  have induction (P : Tree → Prop) (respect : ∀ a b, same a b → P a → P b)
      (step : ∀ a, (∀ x, mem x a → P x) → P a) (s : Tree) : P s :=
    s.2.2.2 (fun v => P (rooted s v))
      (fun v ih => step (rooted s v) fun x h => h _ fun i e =>
        respect _ x (symm _ _ e) (ih i)) s.2.2.1
  And.intro (And.intro refl (And.intro symm trans))
    (And.intro (And.intro member ext) (And.intro (@image) induction))
