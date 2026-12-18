prelude
import Langlands.Information
import Langlands.SetTheory.Cardinality
import Langlands.SetTheory.«∅»
import Langlands.Primes.Memory.«2»

-- The first three square layers. Read the right column before the bottom
-- row. The corner is 1 and every other occupied position is 2.
proof naturals :=
  let row (s : String) (rest : Category) : Category := .cons (.cons s.toList []) rest
  let zero  := «∅»
  let one   := Primes.Time.«1»
  let two   := Primes.Memory.«2»
  let three := row "12"  (row "2" [])
  let four  := row "12"  (row "22" [])
  let five  := row "122" (row "22" [])
  let six   := row "122" (row "222" [])
  let seven := row "122" (row "222" (row "2" []))
  let eight := row "122" (row "222" (row "22" []))
  let nine  := row "122" (row "222" (row "222" []))

  -- Witness the new cell either in a new final tick or at the end of one
  -- existing row. The prefix and suffix of unchanged ticks agree exactly.
  let oneCell (a b : Category) :=
    ∀ P : Category → Category → Prop,
      (∀ (p : Category) (x : Char), P p (p.append (.cons (.cons (.cons x []) []) []))) →
      (∀ (p : Category) (r : List Char) (q : Category) (x : Char),
        P (p.append (.cons (.cons r []) q))
          (p.append (.cons (.cons (r.append (.cons x [])) []) q))) →
      P a b
  let count (p : Category) := (symbols p).length
  let step (a b : Category) (n : Nat) :=
    And (Eq b.valid true) (And (oneCell a b)
      (And (Eq (count b) (count a).succ) (Eq (count b) n)))
  let square (p : Category) (side : Nat) :=
    And (Eq p.period side) (Eq (p.map fun f => (Category.row f).length) (p.map fun _ => side))
  let layer (a b : Category) (side size : Nat) :=
    And (square a side) (And (square b side.succ)
      (And (Eq size (side.add side).succ) (Eq (count b) ((count a).add size))))

  have first : And (Eq zero.valid true) (And (Eq (count zero) 0) (step zero one 1)) :=
    ⟨«∅».valid, rfl, rfl, (fun _ _ cell => cell [] [] [] 1), rfl, rfl⟩
  have second : And (step one two 2) (And (step two three 3) (step three four 4)) :=
    ⟨⟨rfl, (fun _ _ cell => cell [] "1".toList [] 2), rfl, rfl⟩,
     ⟨rfl, (fun _ tick _ => tick two 2), rfl, rfl⟩,
     ⟨rfl, (fun _ _ cell => cell two "2".toList [] 2), rfl, rfl⟩⟩
  have third : And (step four five 5) (And (step five six 6)
      (And (step six seven 7) (And (step seven eight 8) (step eight nine 9)))) :=
    ⟨⟨rfl, (fun _ _ cell => cell [] "12".toList (row "22" []) 2), rfl, rfl⟩,
     ⟨rfl, (fun _ _ cell => cell (row "122" []) "22".toList [] 2), rfl, rfl⟩,
     ⟨rfl, (fun _ tick _ => tick six 2), rfl, rfl⟩,
     ⟨rfl, (fun _ _ cell => cell six "2".toList [] 2), rfl, rfl⟩,
     ⟨rfl, (fun _ _ cell => cell six "22".toList [] 2), rfl, rfl⟩⟩
  -- The 0 × 0 square is an empty prefix. The valid zero stage has one tick.
  have layers : And (layer [] one 0 1) (And (layer one four 1 3) (layer four nine 2 5)) :=
    ⟨⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, rfl,rfl⟩,
     ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, rfl,rfl⟩,
     ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, rfl,rfl⟩⟩
  have finite := And.intro first (And.intro second (And.intro third layers))

  -- Use the time × memory square counted in Cardinality. Each row has
  -- side cells. The layer after side k adds k on the right and k+1 below.
  let number (width : Nat) (p : Prod Nat Nat) : Nat :=
    p.1.recOn (motive := fun _ => Nat) p.2 (fun _ total => width.add total)
  let area (width rows : Nat) := number width (rows,0)
  let sq (k : Nat) := area k k
  let odd (k : Nat) := (k.add k).succ
  have zeroAdd (n : Nat) : Eq (Nat.add 0 n) n :=
    n.recOn (motive := fun k => Eq (Nat.add 0 k) k) rfl (fun _ h => congrArg Nat.succ h)
  have succAdd (a b : Nat) : Eq (a.succ.add b) (a.add b).succ :=
    b.recOn (motive := fun k => Eq (a.succ.add k) (a.add k).succ)
      rfl (fun _ h => congrArg Nat.succ h)
  have comm (a b : Nat) : Eq (a.add b) (b.add a) :=
    b.recOn (motive := fun k => Eq (a.add k) (k.add a)) (zeroAdd a).symm
      (fun k h => (congrArg Nat.succ h).trans (succAdd k a).symm)
  have assoc (a b c : Nat) : Eq ((a.add b).add c) (a.add (b.add c)) :=
    c.recOn (motive := fun k => Eq ((a.add b).add k) (a.add (b.add k)))
      rfl (fun _ h => congrArg Nat.succ h)
  have wider (w r : Nat) : Eq (area w.succ r) ((area w r).add r) :=
    r.recOn (motive := fun n => Eq (area w.succ n) ((area w n).add n)) rfl
      (fun n h => (congrArg (Nat.add w.succ) h).trans
        ((succAdd w _).trans (congrArg Nat.succ (assoc w (area w n) n).symm)))
  have growth (k : Nat) : Eq (sq k.succ) ((sq k).add (odd k)) :=
    (congrArg (Nat.add k.succ) (wider k k)).trans
      ((comm k.succ ((sq k).add k)).trans (assoc (sq k) k k.succ))

  -- A completed square in N has this same count, independently of its labels.
  have joined (xs ys : List Char) : Eq (xs.append ys).length (xs.length.add ys.length) :=
    xs.recOn (motive := fun zs => Eq (zs.append ys).length (zs.length.add ys.length))
      (zeroAdd ys.length).symm
      (fun _ zs h => (congrArg Nat.succ h).trans (succAdd zs.length ys.length).symm)
  have rectangle (k : Nat) (p : Category) :
      Eq (p.map fun f => (Category.row f).length) (p.map fun _ => k) → Eq (count p) (area k p.period) :=
    p.recOn (motive := fun q => Eq (q.map fun f => (Category.row f).length) (q.map fun _ => k) →
        Eq (count q) (area k (Category.period q)))
      (fun _ => rfl) (fun f fs ih widths =>
        let tail (xs : List Nat) := xs.casesOn (motive := fun _ => List Nat) [] (fun _ rest => rest)
        have head : Eq (Category.row f).length k := congrArg (fun xs : List Nat => xs.headD 0) widths
        (joined (Category.row f) (symbols fs)).trans
          (show Eq ((Category.row f).length.add (count fs)) (k.add (area k (Category.period fs))) from
            congr (congrArg Nat.add head) (ih (congrArg tail widths))))
  have squareCount (p : Category) (k : Nat) (h : square p k) : Eq (count p) (sq k) :=
    (rectangle k p h.right).trans (congrArg (area k) h.left)
  have border (a b : Category) (k : Nat) (ha : square a k) (hb : square b k.succ) :
      layer a b k (odd k) :=
    ⟨ha, hb, rfl, (squareCount b _ hb).trans ((growth k).trans
      (congrArg (fun n : Nat => n.add (odd k)) (squareCount a _ ha).symm))⟩

  -- The square exists at every side length on the two extended axes.
  -- Cardinality gives the bijection from its cells to the first k² indices.
  let lt (a b : Nat) := Eq (a.blt b) true
  let grid (k : Nat) (p : Prod Nat Nat) :=
    let tick := ∀ Q : Prop, (∀ i : Fin k, Eq i.val.succ p.1 → Q) → Q
    let point := (memoryOrders k).recOn (motive := fun _ => Prop)
      False (fun x _ rest => Or (Eq x p.2) rest)
    And tick point
  let pred (i : Nat) := i.casesOn (motive := fun _ => Nat) 0 id
  let index (k : Nat) (p : Prod Nat Nat) := number k (pred p.1, pred p.2)
  have gridCount (k : Nat) :
      And (∀ p, grid k p → lt (index k p) (sq k))
      (And (∀ p q, grid k p → grid k q → Eq (index k p) (index k q) → Eq p q)
           (∀ i, lt i (sq k) → ∀ Q : Prop, (∀ p, grid k p → Eq (index k p) i → Q) → Q)) :=
    (cardinality.left k).right.right

  -- The intervals [k², (k+1)²) share no endpoints. A completed square
  -- belongs to the next interval at offset zero.
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
  have emptyBound (i : Nat) : Not (lt i 0) :=
    match i with | .zero => impossible | .succ _ => impossible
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
        | .zero => False.elim (emptyBound k h)
        | .succ j => Or.rec Or.inl (fun e => Or.inr (congrArg Nat.succ e)) (ih j h)) n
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
    emptyBound b ((shift n b 0).symm.trans (Eq.subst (motive := fun j => lt j n) e h))
  have compare (a k : Nat) : Or (lt k a) (lt a k.succ) :=
    a.recOn (motive := fun i => ∀ m : Nat, Or (lt m i) (lt i m.succ))
      (fun _ => Or.inr rfl)
      (fun _ ih m => match m with | .zero => Or.inl rfl | .succ t => ih t) k
  have before (k j : Nat) (h : lt j (odd k)) (a : Nat) :
      lt k a → lt ((sq k).add j) (sq a) :=
    let x := (sq k).add j
    a.recOn (motive := fun i => lt k i → lt x (sq i))
      (fun u => False.elim (emptyBound _ u))
      (fun i ih u => Eq.subst (motive := lt x) (growth i).symm
        (Or.rec (fun t => low _ _ _ (ih t))
          (fun e => Eq.subst (motive := fun m => lt x ((sq m).add (odd m)))
            e ((shift (sq k) j (odd k)).trans h)) (split k i u)))
  have unique (k j a b : Nat) (h : lt j (odd k)) (u : lt b (odd a))
      (e : Eq ((sq a).add b) ((sq k).add j)) : Eq (a,b) (k,j) :=
    have same : Eq a k := Or.rec
      (fun t => False.elim (separate _ _ _ (before k j h a t) e.symm))
      (fun t => Or.rec (fun s => False.elim (separate _ _ _ (before a b u k s) e)) id
        (split a k t)) (compare a k)
    congr (congrArg (fun i l : Nat => (i,l)) same)
      (cancel (sq k) b j ((congrArg (fun i => (sq i).add b) same.symm).trans e))

  -- Every natural has one and only one completed side k and offset j.
  -- At the boundary the two descriptions agree by the odd layer identity.
  let covers (n : Nat) :=
    ∀ Q : Prop, (∀ k j : Nat, lt j (odd k) → Eq ((sq k).add j) n → Q) → Q
  have cover (n : Nat) : covers n :=
    n.recOn (motive := covers) (fun _ give => give 0 0 rfl rfl)
      (fun _ ih Q give => ih Q fun k j h e =>
        Or.rec (fun u => give k j.succ u (congrArg Nat.succ e))
          (fun u => give k.succ 0 rfl ((growth k).trans
            ((congrArg (Nat.add (sq k)) (Eq.symm u)).trans (congrArg Nat.succ e))))
          (split j.succ (odd k) h))
  have correspondence (n : Nat) : ∀ Q : Prop,
      (∀ k j : Nat, lt j (odd k) → Eq ((sq k).add j) n →
        (∀ a b : Nat, lt b (odd a) → Eq ((sq a).add b) n → Eq (a,b) (k,j)) → Q) → Q :=
    fun Q give => cover n Q fun k j h e =>
      give k j h e (fun a b u v => unique k j a b h u (v.trans e.symm))
  have noLast (n : Nat) : ∀ Q : Prop, (∀ side, lt n (sq side) → Q) → Q :=
    fun Q give => cover n Q fun k j h e =>
      give k.succ (Eq.subst (motive := fun x => lt x (sq k.succ)) e
        (Eq.subst (motive := lt ((sq k).add j)) (growth k).symm
          ((shift (sq k) j (odd k)).trans h)))
  And.intro finite (And.intro border (And.intro gridCount
    (And.intro growth (And.intro correspondence noLast))))
