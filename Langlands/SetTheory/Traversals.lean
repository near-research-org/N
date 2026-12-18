prelude
import Langlands.Primes.Time.«1»
import Langlands.Primes.Time.«2»
import Langlands.Primes.Time.«3»

namespace N

proof traversalExtensionality :=
  let tick (c : Category) (i : Nat) := (c.phase i).headD []
  let member (c : Category) (f : Frame) :=
    c.recOn (motive := fun _ => Prop) False (fun g _ rest => Or (Eq g f) rest)
  let sameMembers (a b : Category) :=
    ∀ f, And (member a f → member b f) (member b f → member a f)
  let observed (a b : Category) :=
    And (sameMembers a b) (And (Eq a.period b.period) (Eq (tick a 0) (tick b 0)))
  let diverge (a b : Category) :=
    And (Eq a.valid true) (And (Eq b.valid true) (And (observed a b) (Ne (tick a 1) (tick b 1))))
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h

  have swap (a b c : Frame) :
      sameMembers (.cons a (.cons b (.cons c []))) (.cons a (.cons c (.cons b []))) :=
    let exchange {P Q R : Prop} : Or P (Or Q (Or R False)) → Or P (Or R (Or Q False)) :=
      Or.rec Or.inl (Or.rec (fun h => Or.inr (Or.inr (Or.inl h)))
        (Or.rec (fun h => Or.inr (Or.inl h)) False.elim))
    fun _ => ⟨exchange,exchange⟩

  let forward := Primes.Time.«3»
  have direction : diverge forward forward.backward :=
    ⟨rfl,rfl,⟨swap _ _ _,rfl,rfl⟩,
      fun e => impossible (congrArg (fun f => ((Category.row f).headD 0).beq 3) e)⟩

  let cycle : Category := Primes.Time.«1».append Primes.Time.«2»
  have phase : diverge cycle (cycle.phase 1) :=
    ⟨rfl,rfl,⟨swap _ _ _,rfl,rfl⟩,
      fun e => impossible (congrArg (fun f => ((Category.row f).headD 0).beq 2) e)⟩
  have loss : Not (∀ a b : Category, Eq a.valid true → Eq b.valid true →
      observed a b → Eq (tick a 1) (tick b 1)) :=
    fun h => phase.right.right.right (h _ _ phase.left phase.right.left phase.right.right.left)
  have fails : Not (∀ a b : Category, Eq a.valid true → Eq b.valid true →
      sameMembers a b → Eq a b) :=
    fun ext => loss fun a b va vb obs => congrArg (fun c => tick c 1) (ext a b va vb obs.left)

  let forces (same : Category → Category → Prop) (a : Category) (fact : Category → Prop) :=
    ∀ b : Category, Eq b.valid true → same a b → fact b
  let repeats (c : Category) := Eq (tick c 1) (tick c 0)
  have incomplete : And (Not (forces observed cycle repeats))
      (Not (forces observed cycle (fun c => Not (repeats c)))) :=
    ⟨fun yes => phase.right.right.right (yes _ phase.right.left phase.right.right.left).symm,
     fun no => no cycle phase.left ⟨fun _ => ⟨id,id⟩,rfl,rfl⟩ rfl⟩

  have shift (c : Category) (i : Nat) : Eq (Category.phase c.rotate i) (c.phase i.succ) :=
    i.recOn (motive := fun k => Eq (Category.phase c.rotate k) (c.phase k.succ))
      rfl (fun _ ih => congrArg List.rotate ih)
  have rotate (f : Frame) (xs tail : Category) :
      Eq ((List.cons f (xs.append tail)).rotate) (xs.append (tail.append (.cons f []))) :=
    xs.recOn (motive := fun ys =>
      Eq ((ys.append tail).append (.cons f [])) (ys.append (tail.append (.cons f []))))
      rfl (fun g _ ih => congrArg (List.cons g) ih)
  let agree (a b : Category) (n : Nat) :=
    ∀ i : Nat, Eq (i.blt n) true → Eq (tick a i) (tick b i)
  have advance (a b : Category) (n : Nat) (h : agree a b n.succ) : agree a.rotate b.rotate n :=
    fun i hi => (congrArg (fun xs : Category => xs.headD []) (shift a i)).trans
      ((h i.succ hi).trans (congrArg (fun xs : Category => xs.headD []) (shift b i)).symm)

  have recover (xs : Category) : ∀ ys left right : Category, Eq xs.period ys.period →
      agree (xs.append left) (ys.append right) xs.period → Eq xs ys :=
    xs.recOn (motive := fun us => ∀ vs l r : Category, Eq us.length vs.period →
        agree (us.append l) (vs.append r) us.length → Eq us vs)
      (fun vs _ _ len _ => match vs with
        | .nil => rfl
        | .cons _ _ => False.elim (impossible (congrArg (Nat.blt 0) len)))
      (fun f us ih vs l r len h => match vs with
        | .nil => False.elim (impossible (congrArg (Nat.blt 0) len.symm))
        | .cons g rest =>
          let pred (n : Nat) := n.casesOn (motive := fun _ => Nat) 0 id
          have head : Eq f g := h 0 rfl
          have tail := advance _ _ us.length h
          have moved := Eq.subst (motive := fun a => agree a _ us.length) (rotate f us l) tail
          have both := Eq.subst (motive := fun b => agree _ b us.length) (rotate g rest r) moved
          congr (congrArg List.cons head) (ih rest _ _ (congrArg pred len) both))
  have emptyTail (xs : Category) : Eq (xs.append []) xs :=
    xs.recOn (motive := fun ys => Eq (ys.append []) ys)
      rfl (fun f _ ih => congrArg (List.cons f) ih)
  have indexed (a b : Category) : Eq a.period b.period → agree a b a.period → Eq a b :=
    fun len h => recover a b [] [] len fun i hi =>
      (congrArg (fun c => tick c i) (emptyTail a)).trans
        ((h i hi).trans (congrArg (fun c => tick c i) (emptyTail b)).symm)

  let occurs (c : Category) (i : Nat) (f : Frame) :=
    And (Eq (i.blt c.period) true) (Eq (tick c i) f)
  let sameGraph (a b : Category) :=
    ∀ i f, And (occurs a i f → occurs b i f) (occurs b i f → occurs a i f)
  let sameDomain (n m : Nat) := ∀ i : Nat,
    And (Eq (i.blt n) true → Eq (i.blt m) true) (Eq (i.blt m) true → Eq (i.blt n) true)
  have extent (n m : Nat) : sameDomain n m → Eq n m :=
    n.recOn (motive := fun k => ∀ j, sameDomain k j → Eq k j)
      (fun j h => match j with
        | .zero => rfl
        | .succ _ => False.elim (impossible ((h 0).right rfl)))
      (fun _ ih j h => match j with
        | .zero => False.elim (impossible ((h 0).left rfl))
        | .succ k => congrArg Nat.succ (ih k (fun i => h i.succ))) m
  have restore (a b : Category) (h : sameGraph a b) : Eq a b :=
    have len : Eq a.period b.period := extent _ _ fun i =>
      ⟨fun hi => ((h i (tick a i)).left ⟨hi,rfl⟩).left,
       fun hi => ((h i (tick b i)).right ⟨hi,rfl⟩).left⟩
    indexed a b len fun i hi => ((h i (tick a i)).left ⟨hi,rfl⟩).right.symm
  have complete (a : Category) (fact : Category → Prop) (h : fact a) : forces sameGraph a fact :=
    fun b _ same => Eq.subst (motive := fact) (restore a b same) h
  And.intro fails (And.intro direction (And.intro phase (And.intro loss
    (And.intro indexed (And.intro incomplete (And.intro restore complete))))))

end N
