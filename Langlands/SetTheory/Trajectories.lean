prelude
import Langlands.Information
import Langlands.SetTheory.Cardinality
import Langlands.SetTheory.EmptyTick
import Langlands.Primes.Time.«1»
import Langlands.Primes.Time.«2»
import Langlands.Primes.Memory.«2»

/-!
# Power sets

## Finite memory

Let S be the set of symbols that occur anywhere in one cycle. The finite
list `symbols c` supplies its members. Equal symbols count as one member.
At phase t the row gives a subset of S, so the trajectory maps phases
to 𝒫(S). Time retains the order and repetitions of the visits.

S is the smallest possible base. A trajectory lies in 𝒫(A) exactly when
S ⊆ A. For example, the time prime 2 visits {1} and {2}. Its base is the
set represented by memory prime 2, even though it never visits ∅ or {1, 2}.

## Infinite time

Fix a symbol instead of a phase. The ticks at which it appears form a
subset of time. In the time prime 2, symbol 1 occurs at positions 0, 2,
4, … . Each fixed cycle repeats its selections. Skipping only position
zero gives an infinite subset that no such cycle selects.

`Ordinal.lean` identifies the whole time axis with ω. Position i has
order i+1. Restrict any subset of time to the first n ticks for each n.
The restrictions agree wherever they overlap. Conversely, any such
family determines a unique subset by membership.

The bijections in `Cardinality.lean` transport subsets in both directions.
The power sets of time, memory and the time–memory square each correspond
to 𝒫(ℕ). All subsets here are membership predicates. We compare them
pointwise, without assuming a decision procedure for membership.
-/
proof trajectories :=
  let member (xs : List Char) (x : Char) :=
    xs.recOn (motive := fun _ => Prop) False (fun y _ rest => Or (Eq y x) rest)
  let support (c : Category) := member (symbols c)
  let observe (c : Category) (i : Nat) := member (Category.row ((c.phase i).headD []))
  let tick (c : Category) (t : Fin c.period) := observe c t.val
  let inPowerSet {A : Type} (a s : A → Prop) := ∀ x, s x → a x
  let through (c : Category) (a : Char → Prop) := ∀ t, inPowerSet a (tick c t)
  let visited (c : Category) (x : Char) :=
    ∀ Q : Prop, (∀ t, tick c t x → Q) → Q
  let iff (p q : Prop) := And (p → q) (q → p)
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
  let noTick (t : Fin 0) : False :=
    match t with | ⟨.zero,h⟩ | ⟨.succ _,h⟩ => impossible h

  -- Reading a phase within the first cycle agrees with indexing its rows.
  have shift (c : Category) (k : Nat) : Eq (Category.phase c.rotate k) (c.phase k.succ) :=
    k.recOn (motive := fun n => Eq (Category.phase c.rotate n) (c.phase n.succ))
      rfl (fun _ ih => congrArg List.rotate ih)
  have move (f : Frame) (fs back : Category) :
      Eq (List.cons f (fs.append back)).rotate (fs.append (back.append (.cons f []))) :=
    fs.recOn (motive := fun xs =>
      Eq ((xs.append back).append (.cons f [])) (xs.append (back.append (.cons f []))))
      rfl (fun g _ ih => congrArg (List.cons g) ih)
  have read (c : Category) : ∀ (back : Category) (t : Fin c.period),
      Eq ((Category.phase (c.append back) t.val).headD []) (c.get t) :=
    c.recOn (motive := fun xs => ∀ (back : Category) (t : Fin xs.length),
        Eq ((Category.phase (xs.append back) t.val).headD []) (xs.get t))
      (fun _ t => False.elim (noTick t))
      (fun f fs ih back t => match t with
        | ⟨.zero,_⟩ => rfl
        | ⟨.succ k,h⟩ =>
          let now (xs : Category) := (xs.phase k).headD []
          (congrArg (fun xs : Category => xs.headD [])
            (shift (.cons f (fs.append back)) k).symm).trans
              ((congrArg now (move f fs back)).trans (ih _ ⟨k,h⟩)))
  have endCycle (c : Category) : Eq (c.append []) c :=
    c.recOn (motive := fun xs => Eq (xs.append []) xs)
      rfl (fun f _ ih => congrArg (List.cons f) ih)
  have atPhase (c : Category) (t : Fin c.period) :
      Eq ((c.phase t.val).headD []) (c.get t) :=
    (congrArg (fun xs : Category => (xs.phase t.val).headD []) (endCycle c).symm).trans (read c [] t)

  -- A point occurs in the current row or in the rest of the traversal.
  have split (xs ys : List Char) (x : Char) :
      iff (member (xs.append ys) x) (Or (member xs x) (member ys x)) :=
    xs.recOn (motive := fun zs =>
      iff (member (zs.append ys) x) (Or (member zs x) (member ys x)))
      ⟨Or.inr, Or.rec False.elim id⟩
      (fun _ _ ih =>
        ⟨Or.rec (fun e => Or.inl (Or.inl e))
          (fun h => Or.rec (fun u => Or.inl (Or.inr u)) Or.inr (ih.left h)),
         Or.rec (Or.rec Or.inl (fun h => Or.inr (ih.right (Or.inl h))))
          (fun h => Or.inr (ih.right (Or.inr h)))⟩)
  let rows (c : Category) (x : Char) :=
    ∀ Q : Prop, (∀ t : Fin c.period, member (Category.row (c.get t)) x → Q) → Q
  have locate (c : Category) (x : Char) : iff (support c x) (rows c x) :=
    c.recOn (motive := fun xs => iff (support xs x) (rows xs x))
      ⟨False.elim, fun h => h _ fun t => False.elim (noTick t)⟩
      (fun f fs ih =>
        let parts := split (Category.row f) (symbols fs) x
        ⟨fun h Q give => Or.rec (give ⟨0,rfl⟩)
          (fun later => ih.left later Q fun t => give ⟨t.val.succ,t.isLt⟩) (parts.left h),
         fun h => h _ fun t => match t with
          | ⟨.zero,_⟩ => fun here => parts.right (Or.inl here)
          | ⟨.succ k,hk⟩ => fun later => parts.right (Or.inr
            (ih.right fun _ give => give ⟨k,hk⟩ later))⟩)
  -- The union of the visited subsets recovers S.
  have union (c : Category) (x : Char) : iff (support c x) (visited c x) :=
    let has (f : Frame) := member (Category.row f) x
    ⟨fun h Q give => (locate c x).left h Q fun t u =>
       give t (Eq.subst (motive := has) (atPhase c t).symm u),
     fun h => (locate c x).right fun Q give => h Q fun t u =>
       give t (Eq.subst (motive := has) (atPhase c t) u)⟩
  have least (c : Category) (a : Char → Prop) : iff (through c a) (inPowerSet a (support c)) :=
    ⟨fun h x u => (union c x).left u _ fun t => h t x,
     fun h t x u => h x ((union c x).right fun _ give => give t u)⟩
  have trajectory (c : Category) : through c (support c) :=
    (least c (support c)).right (fun _ => id)

  -- A valid trajectory can omit subsets and can revisit a subset.
  let pair := Primes.Time.«2»
  let again := Primes.Time.«1».append pair
  have distinct : Ne (1 : Char) 2 :=
    fun h => impossible (congrArg (fun x : Char => x.beq 2) h)
  have skips : And (Eq (Category.valid pair) true)
      (And (Eq (symbols pair) (symbols Primes.Memory.«2»))
        (∀ t, And (Not (∀ x, Not (tick pair t x)))
                  (Not (And (tick pair t 1) (tick pair t 2))))) :=
    ⟨rfl,rfl,fun t => match t with
      | ⟨.zero,_⟩ => ⟨fun h => h 1 (Or.inl rfl), fun h => Or.rec distinct id h.right⟩
      | ⟨.succ .zero,_⟩ =>
        ⟨fun h => h 2 (Or.inl rfl), fun h => Or.rec (fun e => distinct e.symm) id h.left⟩
      | ⟨.succ (.succ i),h⟩ => False.elim (noTick ⟨i,h⟩)⟩
  have repeats : And (Eq (Category.valid again) true)
      (Eq (tick again ⟨0,rfl⟩) (tick again ⟨1,rfl⟩)) := ⟨rfl,rfl⟩
  have finite := And.intro trajectory (And.intro union (And.intro least (And.intro skips repeats)))

  -- Move a whole prefix to the back. One complete turn restores the cycle.
  have join (a b d : Category) : Eq ((a.append b).append d) (a.append (b.append d)) :=
    a.recOn (motive := fun xs => Eq ((xs.append b).append d) (xs.append (b.append d)))
      rfl (fun f _ ih => congrArg (List.cons f) ih)
  have turn (c : Category) : ∀ back : Category,
      Eq (Category.phase (c.append back) c.period) (back.append c) :=
    c.recOn (motive := fun xs => ∀ back : Category,
        Eq (Category.phase (xs.append back) xs.length) (back.append xs))
      (fun back => (endCycle back).symm)
      (fun f fs ih back =>
        (shift (.cons f (fs.append back)) fs.length).symm.trans
          ((congrArg (fun ys : Category => ys.phase fs.length) (move f fs back)).trans
            ((ih (back.append (.cons f []))).trans (join back (.cons f []) fs))))
  have periodic (c : Category) (i : Nat) : Eq (c.phase (c.period.add i)) (c.phase i) :=
    i.recOn (motive := fun k => Eq (c.phase (c.period.add k)) (c.phase k))
      ((congrArg (fun xs : Category => xs.phase c.period) (endCycle c).symm).trans (turn c []))
      (fun _ ih => congrArg List.rotate ih)
  let history (c : Category) (x : Char) (i : Nat) := observe c i x
  have returns (c : Category) (x : Char) (i : Nat) :
      Eq (history c x (c.period.add i)) (history c x i) :=
    congrArg (fun xs : Category => member (Category.row (xs.headD [])) x) (periodic c i)
  let twice (n : Nat) := n.recOn (motive := fun _ => Nat) 0 (fun _ i => i.succ.succ)
  have evens (n : Nat) : And (history pair 1 (twice n)) (Not (history pair 1 (twice n).succ)) :=
    have back : Eq (pair.phase (twice n)) pair :=
      n.recOn (motive := fun k => Eq (pair.phase (twice k)) pair) rfl
        (fun _ ih => congrArg (fun xs : Category => xs.rotate.rotate) ih)
    Eq.subst (motive := fun xs : Category => And (history xs 1 0) (Not (history xs 1 1)))
      back.symm ⟨Or.inl rfl, Or.rec (fun e => distinct e.symm) id⟩
  let afterFirst (i : Nat) := Eq (Nat.blt 0 i) true
  have misses (c : Category) (valid : Eq c.valid true) (x : Char) :
      Not (∀ i, iff (history c x i) (afterFirst i)) :=
    fun h =>
      let later := (h c.period).right (emptyTick.right.left c valid)
      impossible ((h 0).left (Eq.subst (motive := id) (returns c x 0) later))
  have cycles := And.intro returns (And.intro evens misses)

  -- The time axis of Ordinal.lean is the union of its finite prefixes.
  let time (t : Nat) :=
    ∀ Q : Prop, (∀ n : Nat, (∀ R : Prop, (∀ i : Fin n, Eq i.val.succ t → R) → R) → Q) → Q
  let omega := ordinals.right.right.left
  let position (t : Nat) := t.casesOn (motive := fun _ => Nat) 0 id
  let last (i : Nat) : Fin i.succ :=
    ⟨i, i.recOn (motive := fun k => Eq (k.blt k.succ) true) rfl (fun _ ih => ih)⟩
  let cut (s : Nat → Prop) (n : Nat) (i : Fin n) := s i.val.succ
  let compatible (w : (n : Nat) → Fin n → Prop) :=
    ∀ n m (i : Fin n) (j : Fin m), Eq i.val j.val → iff (w n i) (w m j)
  -- Position i first appears at the end of the prefix of length i+1.
  let assemble (w : (n : Nat) → Fin n → Prop) (t : Nat) :=
    And (time t) (w (position t).succ (last (position t)))
  have restrict (s : Nat → Prop) (hs : inPowerSet time s) :
      And (compatible (cut s)) (∀ t, iff (assemble (cut s) t) (s t)) :=
    ⟨fun _ _ _ _ h =>
       ⟨Eq.subst (motive := fun k : Nat => s k.succ) h,
        Eq.subst (motive := fun k : Nat => s k.succ) h.symm⟩,
     fun t =>
       ⟨fun h => Eq.subst (motive := s) (omega.right.left t h.left) h.right,
        fun u => ⟨hs t u, Eq.subst (motive := s) (omega.right.left t (hs t u)).symm u⟩⟩⟩
  have extend (w : (n : Nat) → Fin n → Prop) (agree : compatible w) :
      And (inPowerSet time (assemble w)) (∀ n i, iff (cut (assemble w) n i) (w n i)) :=
    ⟨fun _ h => h.left, fun n i =>
      let same := agree i.val.succ n (last i.val) i rfl
      ⟨fun h => same.left h.right, fun u => ⟨(omega.left i.val).left, same.right u⟩⟩⟩
  -- Every cycle gives one such family, with its actual visits at every length.
  let visits (c : Category) (x : Char) (n : Nat) (i : Fin n) := history c x i.val
  have trace (c : Category) (x : Char) :
      And (compatible (visits c x))
        (And (inPowerSet time (assemble (visits c x)))
             (∀ i, iff (assemble (visits c x) i.succ) (history c x i))) :=
    have agree : compatible (visits c x) :=
      fun _ _ _ _ e => ⟨Eq.subst (motive := history c x) e, Eq.subst (motive := history c x) e.symm⟩
    let h := extend _ agree
    ⟨agree, h.left, fun i => h.right i.succ (last i)⟩
  have infinite := And.intro restrict (And.intro extend trace)

  -- Transport membership along a bijection. Both round trips preserve
  -- every membership answer, without selecting an inverse function.
  let transport {A B : Type} {a : A → Prop} {b : B → Prop} {f : A → B}
      (onto : ∀ y, b y → ∀ Q : Prop, (∀ x, a x → Eq (f x) y → Q) → Q)
      (into : ∀ x, a x → b (f x))
      (unique : ∀ x y, a x → a y → Eq (f x) (f y) → Eq x y) :=
    let image (s : A → Prop) (y : B) :=
      ∀ Q : Prop, (∀ x, s x → Eq (f x) y → Q) → Q
    let preimage (t : B → Prop) (x : A) := And (a x) (t (f x))
    have forward (s : A → Prop) (hs : inPowerSet a s) :
        And (inPowerSet b (image s)) (∀ x, iff (preimage (image s) x) (s x)) :=
      ⟨fun _ v => v _ fun x u e => Eq.subst (motive := b) e (into x (hs x u)),
       fun x =>
        ⟨fun v => v.right _ fun z u e =>
            Eq.subst (motive := s) (unique z x (hs z u) v.left e) u,
         fun u => ⟨hs x u, fun _ give => give x u rfl⟩⟩⟩
    have backward (t : B → Prop) (ht : inPowerSet b t) :
        And (inPowerSet a (preimage t)) (∀ y, iff (image (preimage t) y) (t y)) :=
      ⟨fun _ v => v.left, fun y =>
        ⟨fun v => v _ fun _ u e => Eq.subst (motive := t) e u.right,
         fun u Q give => onto y (ht y u) Q fun x hx e =>
           give x ⟨hx, Eq.subst (motive := t) e.symm u⟩ e⟩⟩
    And.intro forward backward
  let ticks := cardinality.right.left.left
  let points := cardinality.right.left.right
  let square := cardinality.right.right.right
  have powers := And.intro (transport ticks.right.right ticks.left ticks.right.left)
    (And.intro (transport points.right.right points.left points.right.left)
               (transport square.right.right square.left square.right.left))
  And.intro finite (And.intro cycles (And.intro infinite powers))
