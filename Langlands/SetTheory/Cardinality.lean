prelude
import Langlands.SetTheory.Set
import Langlands.SetTheory.Ordinal

-- A square has two counts. The diagonal pairs one tick with one point.
-- The whole square contains every possible pair of a tick and a point.
proof cardinality :=
  let lt (i n : Nat) := Eq (i.blt n) true
  let below (n i : Nat) := lt i n
  let pred (i : Nat) := i.casesOn (motive := fun _ => Nat) 0 id
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
  have zero (i : Nat) : Not (lt i 0) :=
    match i with | .zero => impossible | .succ _ => impossible
  let bijection {A B : Type} (s : A → Prop) (t : B → Prop) (f : A → B) :=
    And (∀ x, s x → t (f x))
      (And (∀ x y, s x → s y → Eq (f x) (f y) → Eq x y)
           (∀ y, t y → ∀ Q : Prop, (∀ x, s x → Eq (f x) y → Q) → Q))
  let square (s t : Nat → Prop) (p : Prod Nat Nat) := And (s p.1) (t p.2)

  -- The successive orders in a memory row are exactly those visited by
  -- the traversal of the same length. Reuse the two correspondences.
  let member (row : List Nat) (x : Nat) :=
    row.recOn (motive := fun _ => Prop) False (fun y _ rest => Or (Eq y x) rest)
  let memory (n : Nat) := member (memoryOrders n)
  let ticks (n t : Nat) := ∀ Q : Prop, (∀ k : Fin n, Eq k.val.succ t → Q) → Q
  let space (x : Nat) := ∀ Q : Prop, (∀ n : Nat, memory n.succ x → Q) → Q
  let time (t : Nat) := ∀ Q : Prop, (∀ n, ticks n t → Q) → Q
  have next (i : Nat) : lt i i.succ :=
    i.recOn (motive := fun k => lt k k.succ) rfl (fun _ ih => ih)
  have raise (i n : Nat) : lt i n → lt i n.succ :=
    i.recOn (motive := fun k => ∀ m, lt k m → lt k m.succ)
      (fun _ _ => rfl) (fun _ ih m h => match m with
        | .zero => False.elim (impossible h)
        | .succ j => ih j h) n
  have split (i n : Nat) : lt i n.succ → Or (lt i n) (Eq i n) :=
    i.recOn (motive := fun k => ∀ m, lt k m.succ → Or (lt k m) (Eq k m))
      (fun m _ => match m with
        | .zero => Or.inr rfl
        | .succ _ => Or.inl rfl)
      (fun k ih m h => match m with
        | .zero => False.elim (zero k h)
        | .succ j => Or.rec Or.inl (fun e => Or.inr (congrArg Nat.succ e)) (ih j h)) n
  have append (row : List Nat) (y x : Nat) :
      let extended := member (row.append (.cons y .nil)) x
      let cases := Or (member row x) (Eq y x)
      And (extended → cases) (cases → extended) :=
    row.recOn (motive := fun xs =>
      let extended := member (xs.append (.cons y .nil)) x
      let cases := Or (member xs x) (Eq y x)
      And (extended → cases) (cases → extended))
      ⟨Or.rec Or.inr Or.inl, Or.rec Or.inr Or.inl⟩
      (fun _ _ ih =>
        ⟨Or.rec (fun h => Or.inl (Or.inl h))
          (fun h => Or.rec (fun u => Or.inl (Or.inr u)) Or.inr (ih.left h)),
         Or.rec (Or.rec Or.inl (fun u => Or.inr (ih.right (Or.inl u))))
           (fun e => Or.inr (ih.right (Or.inr e)))⟩)
  have point (n i : Nat) : And (memory n i.succ → lt i n) (lt i n → memory n i.succ) :=
    n.recOn (motive := fun m => And (memory m i.succ → lt i m) (lt i m → memory m i.succ))
      ⟨fun h => False.elim h, fun h => False.elim (zero i h)⟩
      (fun m ih =>
        let a := append (memoryOrders m) m.succ i.succ
        ⟨fun h => Or.rec (fun u => raise i m (ih.left u))
           (fun e => Eq.subst (motive := fun j => lt j m.succ) (congrArg pred e) (next m)) (a.left h),
         fun h => a.right (Or.rec (fun u => Or.inl (ih.right u))
           (fun e => Or.inr (congrArg Nat.succ e.symm)) (split i m h))⟩)

  -- Both axes use the same enumeration, so equal orders give a bijection.
  let diagonal (indices t s : Nat → Prop) :=
    And (bijection indices t Nat.succ) (bijection indices s Nat.succ)
  have axis (indices s : Nat → Prop) (positive : ∀ x, s x → Eq (pred x).succ x)
      (atIndex : ∀ i : Nat, And (s i.succ → indices i) (indices i → s i.succ)) :
      bijection indices s Nat.succ :=
    ⟨fun i => (atIndex i).right, fun _ _ _ _ e => congrArg pred e,
     fun x h _ give =>
       let e := positive x h
       give (pred x) ((atIndex _).left (Eq.subst (motive := s) e.symm h)) e⟩
  have positive (x : Nat) : space x → Eq (pred x).succ x :=
    match x with
    | .zero => fun h => False.elim (impossible ((memorySets.right.left 0).left h))
    | .succ _ => fun _ => rfl
  have belongs (n x : Nat) : memory n x → space x :=
    match n with
    | .zero => fun h => False.elim h
    | .succ m => fun h _ give => give m h
  have finite (n : Nat) : diagonal (below n) (ticks n) (memory n) :=
    ⟨axis (below n) (ticks n) (fun _ h => h _ fun _ e =>
       Eq.subst (motive := fun y => Eq (pred y).succ y) e rfl) (ordinals.right.left n),
     axis (below n) (memory n) (fun x h => positive x (belongs n x h)) (point n)⟩
  let all (_ : Nat) := True
  have countable : diagonal all time space :=
    let omega := ordinals.right.right.left
    ⟨axis all time omega.right.left (fun i => ⟨fun _ => True.intro, fun _ => (omega.left i).left⟩),
     axis all space positive
       (fun i => ⟨fun _ => True.intro, fun _ => (memorySets.right.left i.succ).right rfl⟩)⟩

  -- Row-major numbering. Each row contributes n cells, so row r starts
  -- at r times n. Splitting at n separates the first row from the rest.
  have zeroAdd (k : Nat) : Eq (Nat.add 0 k) k :=
    k.recOn (motive := fun j => Eq (Nat.add 0 j) j) rfl (fun _ ih => congrArg Nat.succ ih)
  have succAdd (n k : Nat) : Eq (n.succ.add k) (n.add k).succ :=
    k.recOn (motive := fun j => Eq (n.succ.add j) (n.add j).succ)
      rfl (fun _ ih => congrArg Nat.succ ih)
  have cancel (n a b : Nat) : Eq (n.add a) (n.add b) → Eq a b :=
    n.recOn (motive := fun m => Eq (m.add a) (m.add b) → Eq a b)
      (fun e => (zeroAdd a).symm.trans (e.trans (zeroAdd b)))
      (fun m ih e => ih (congrArg pred ((succAdd m a).symm.trans (e.trans (succAdd m b)))))
  have shift (n a b : Nat) : Eq ((n.add a).blt (n.add b)) (a.blt b) :=
    n.recOn (motive := fun m => Eq ((m.add a).blt (m.add b)) (a.blt b))
      (congr (congrArg Nat.blt (zeroAdd a)) (zeroAdd b))
      (fun m ih =>
        have eq : Eq ((m.succ.add a).blt (m.succ.add b)) ((m.add a).succ.blt (m.add b).succ) :=
          congr (congrArg Nat.blt (succAdd m a)) (succAdd m b)
        eq.trans ih)
  have low (n a b : Nat) (h : lt a n) : lt a (n.add b) :=
    b.recOn (motive := fun j => lt a (n.add j)) h (fun _ ih => raise _ _ ih)
  have separate (n a b : Nat) (h : lt a n) (e : Eq a (n.add b)) : False :=
    zero b ((shift n b 0).symm.trans (Eq.subst (motive := fun j => lt j n) e h))
  have cut (n b k : Nat) (Q : Prop) (first : lt k n → Q) :
      lt k (n.add b) → (∀ j, lt j b → Eq (n.add j) k → Q) → Q :=
    b.recOn (motive := fun m => lt k (n.add m) → (∀ j, lt j m → Eq (n.add j) k → Q) → Q)
      (fun h _ => first h)
      (fun m ih h rest => Or.rec
        (fun u => ih u (fun j hj => rest j (raise j m hj)))
        (fun e => rest m (next m) e.symm) (split k (n.add m) h))
  let number (n : Nat) (p : Prod Nat Nat) : Nat :=
    p.1.recOn (motive := fun _ => Nat) p.2 (fun _ k => n.add k)
  let area (n rows : Nat) := number n (rows,0)
  have within (n m : Nat) : ∀ p, square (below m) (below n) p → lt (number n p) (area n m) :=
    m.recOn (motive := fun r => ∀ p, square (below r) (below n) p → lt (number n p) (area n r))
      (fun p h => False.elim (zero p.1 h.left))
      (fun r ih p h => match p with
        | ⟨.zero,j⟩ => low n j (area n r) h.right
        | ⟨.succ i,j⟩ => (shift n (number n (i,j)) (area n r)).trans (ih (i,j) ⟨h.left,h.right⟩))
  have unique (n i : Nat) : ∀ j k l, lt j n → lt l n →
      Eq (number n (i,j)) (number n (k,l)) → Eq (i,j) (k,l) :=
    i.recOn (motive := fun r => ∀ j k l, lt j n → lt l n →
      Eq (number n (r,j)) (number n (k,l)) → Eq (r,j) (k,l))
      (fun j k l hj _ e => match k with
        | .zero => congrArg (fun u => (0,u)) e
        | .succ k => False.elim (separate n j (number n (k,l)) hj e))
      (fun r ih j k l hj hl e => match k with
        | .zero => False.elim (separate n l (number n (r,j)) hl e.symm)
        | .succ k => congrArg (fun p : Prod Nat Nat => (p.1.succ,p.2))
            (ih j k l hj hl (cancel n _ _ e)))
  have rectangle (n m : Nat) :
      bijection (square (below m) (below n)) (below (area n m)) (number n) :=
    have cover (r k : Nat) : lt k (area n r) → ∀ Q : Prop,
        (∀ p, square (below r) (below n) p → Eq (number n p) k → Q) → Q :=
      r.recOn (motive := fun a => ∀ b, lt b (area n a) → ∀ Q : Prop,
        (∀ p, square (below a) (below n) p → Eq (number n p) b → Q) → Q)
        (fun b h => False.elim (zero b h))
        (fun a ih b h Q give =>
          cut n (area n a) b Q (fun hb => give (0,b) ⟨rfl,hb⟩ rfl) h
            (fun j hj e => ih j hj Q (fun p u v =>
              give (p.1.succ,p.2) ⟨u.left,u.right⟩ ((congrArg (Nat.add n) v).trans e)))) k
    ⟨within n m, fun p q hp hq => unique n p.1 p.2 q.1 q.2 hp.right hq.right, cover m⟩

  -- For unbounded axes, a whole row would never end. Visit the finite
  -- diagonals in order: (0,0), (1,0), (0,1), (2,0), (1,1), (0,2), …
  let advance (p : Prod Nat Nat) : Prod Nat Nat :=
    match p with
    | ⟨.zero,y⟩ => (y.succ,0)
    | ⟨.succ x,y⟩ => (x,y.succ)
  let visit (k : Nat) : Prod Nat Nat :=
    k.recOn (motive := fun _ => Prod Nat Nat) (0,0) (fun _ => advance)
  let start (d : Nat) : Nat := d.recOn (motive := fun _ => Nat) 0 (fun j k => (k.add j).succ)
  let rank (p : Prod Nat Nat) := (start (p.1.add p.2)).add p.2
  have advanceRank (p : Prod Nat Nat) : Eq (rank (advance p)) (rank p).succ :=
    match p with
    | ⟨.zero,y⟩ => congrArg (fun j => ((start j).add y).succ) (zeroAdd y).symm
    | ⟨.succ x,y⟩ => congrArg (fun j => ((start j).add y).succ) (succAdd x y).symm
  have numbered (k : Nat) : Eq (rank (visit k)) k :=
    k.recOn (motive := fun j => Eq (rank (visit j)) j) rfl
      (fun j ih => (advanceRank (visit j)).trans (congrArg Nat.succ ih))
  have along (y x k : Nat) : Eq (visit k) (x.add y,0) → Eq (visit (k.add y)) (x,y) :=
    y.recOn (motive := fun j => ∀ i : Nat, Eq (visit k) (i.add j,0) → Eq (visit (k.add j)) (i,j))
      (fun _ h => h) (fun j ih i h =>
        congrArg advance (ih i.succ (h.trans (congrArg (fun d => (d,0)) (succAdd i j).symm)))) x
  have corner (d : Nat) : Eq (visit (start d)) (d,0) :=
    d.recOn (motive := fun j => Eq (visit (start j)) (j,0)) rfl
      (fun j ih => congrArg advance
        (along j 0 (start j) (ih.trans (congrArg (fun a => (a,0)) (zeroAdd j).symm))))
  have visited (p : Prod Nat Nat) : Eq (visit (rank p)) p :=
    along p.2 p.1 (start (p.1.add p.2)) (corner (p.1.add p.2))
  have plane : bijection (square all all) all rank :=
    ⟨fun _ _ => True.intro,
     fun p q _ _ e => (visited p).symm.trans ((congrArg visit e).trans (visited q)),
     fun k _ _ give => give (visit k) ⟨True.intro, True.intro⟩ (numbered k)⟩

  -- Translate the two counts from zero-based indices to the actual orders.
  let indicesOf (p : Prod Nat Nat) := (pred p.1,pred p.2)
  let ordersOf (p : Prod Nat Nat) := (p.1.succ,p.2.succ)
  have indexOf {indices s : Nat → Prop} (b : bijection indices s Nat.succ) (x : Nat) (hx : s x) :
      And (indices (pred x)) (Eq (pred x).succ x) :=
    b.right.right x hx _ (fun _ h e =>
      Eq.subst (motive := fun y => And (indices (pred y)) (Eq (pred y).succ y)) e ⟨h,rfl⟩)
  let counts (indices t s total : Nat → Prop) (f : Prod Nat Nat → Nat) :=
    And (diagonal indices t s)
      (And (bijection t s id) (bijection (square t s) total (fun p => f (indicesOf p))))
  have transfer {indices t s total : Nat → Prop} {f : Prod Nat Nat → Nat}
      (d : diagonal indices t s) (b : bijection (square indices indices) total f) :
      counts indices t s total f :=
    have pair : bijection t s id :=
      ⟨fun x hx => d.left.right.right x hx _ (fun i hi e => Eq.subst (motive := s) e (d.right.left i hi)),
       fun _ _ _ _ e => e,
       fun y hy Q give => d.right.right.right y hy Q (fun i hi e => give i.succ (d.left.left i hi) e)⟩
    have coords (p : Prod Nat Nat) (h : square t s p) :
        And (square indices indices (indicesOf p)) (Eq (ordersOf (indicesOf p)) p) :=
      let a := indexOf d.left p.1 h.left
      let b := indexOf d.right p.2 h.right
      ⟨⟨a.left,b.left⟩, congr (congrArg (fun i j : Nat => (i,j)) a.right) b.right⟩
    ⟨d, pair, fun p h => b.left _ (coords p h).left,
     fun p q hp hq e =>
       let a := coords p hp
       let c := coords q hq
       a.right.symm.trans ((congrArg ordersOf (b.right.left _ _ a.left c.left e)).trans c.right),
     fun k h Q give => b.right.right k h Q (fun p u e =>
       give (ordersOf p) ⟨d.left.left _ u.left,d.right.left _ u.right⟩ e)⟩
  show And (∀ n, counts (below n) (ticks n) (memory n) (below (area n n)) (number n))
           (counts all time space all rank) from
    ⟨fun n => transfer (finite n) (rectangle n n), transfer countable plane⟩
