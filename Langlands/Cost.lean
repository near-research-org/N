prelude
import Langlands.Information

-- In one traversal, t ticks with room for m points each can hold t × m points.
value capacity (t m : Nat) : Nat :=
  t.recOn (motive := fun _ => Nat) 0 (fun _ total => total.add m)

proof cost :=
  let count (c : Category) := (symbols c).length
  let le (a b : Nat) := Eq (a.blt b.succ) true
  let fits (c : Category) (t m : Nat) := And (le c.period t) (le c.width m)
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h

  -- The same four symbols can meet different budgets.
  let line := Primes.Time.i
  let row := Primes.Memory.i
  let square : Category := .cons (.cons "12".toList []) (.cons (.cons "3i".toList []) [])
  have lost (decide : Nat → Prop) : Not (∀ c : Category, Eq c.valid true →
      And (decide (count c) → fits c 2 2) (fits c 2 2 → decide (count c))) :=
    fun h => impossible ((h line rfl).left ((h square rfl).right ⟨rfl,rfl⟩)).left

  -- Any total order must compare the two primes. Neither fits the other's budget.
  have incomparable {A : Type} (order : A → A → Prop) (total : ∀ a b, Or (order a b) (order b a))
      (score : Category → A) : Not (∀ a b : Category, Eq a.valid true → Eq b.valid true →
        order (score a) (score b) → fits a b.period b.width) :=
    fun h => Or.rec (fun u => impossible (h line row rfl rfl u).left)
      (fun u => impossible (h row line rfl rfl u).right) (total (score line) (score row))

  have refl (a : Nat) : le a a :=
    a.recOn (motive := fun n => le n n) rfl (fun _ ih => ih)
  have empty (a : Nat) : Not (le a.succ 0) :=
    match a with | .zero => impossible | .succ _ => impossible
  have raise (a b : Nat) : le a b → le a b.succ :=
    a.recOn (motive := fun k => ∀ n, le k n → le k n.succ)
      (fun _ _ => rfl) (fun k ih n h => match n with
        | .zero => False.elim (empty k h)
        | .succ j => ih j h) b
  have trans (a b c : Nat) : le a b → le b c → le a c :=
    a.recOn (motive := fun i => ∀ j k, le i j → le j k → le i k)
      (fun _ _ _ _ => rfl) (fun i ih j k h g => match j, k with
        | .zero, _ => False.elim (empty i h)
        | .succ x, .zero => False.elim (empty x g)
        | .succ x, .succ y => ih x y h g) b c
  have antisym (a b : Nat) : le a b → le b a → Eq a b :=
    a.recOn (motive := fun i => ∀ j, le i j → le j i → Eq i j)
      (fun j _ g => match j with
        | .zero => rfl
        | .succ k => False.elim (empty k g))
      (fun i ih j h g => match j with
        | .zero => False.elim (empty i h)
        | .succ k => congrArg Nat.succ (ih k h g)) b
  have strict (a : Nat) : Not (le a.succ a) :=
    a.recOn (motive := fun k => Not (le k.succ k)) impossible (fun _ ih => ih)
  have compare (a b : Nat) : And (Eq (a.blt b) true → le a b) (Eq (a.blt b) false → le b a) :=
    a.recOn (motive := fun i => ∀ j, And (Eq (i.blt j) true → le i j) (Eq (i.blt j) false → le j i))
      (fun j => match j with
        | .zero => ⟨fun _ => rfl,fun _ => rfl⟩
        | .succ _ => ⟨fun _ => rfl,fun e => False.elim (impossible e.symm)⟩)
      (fun _ ih j => match j with
        | .zero => ⟨fun e => False.elim (impossible e),fun _ => rfl⟩
        | .succ k => ih k) b

  -- Unpack the kernel's peak width into bounds on the first tick and the rest.
  have peak (xs ys : List Char) :
      let w := (cond (xs.length.blt ys.length) ys xs).length
      And (le xs.length w) (le ys.length w) :=
    let b := xs.length.blt ys.length
    let cmp := compare xs.length ys.length
    b.recOn (motive := fun d => Eq b d →
      let w := (cond d ys xs).length
      And (le xs.length w) (le ys.length w))
      (fun e => ⟨refl _,cmp.right e⟩) (fun e => ⟨cmp.left e,refl _⟩) rfl
  have widths (f : Frame) (fs : Category) :
      And (le (Category.row f).length (Category.width (.cons f fs))) (le fs.width (Category.width (.cons f fs))) :=
    peak (Category.row f) _

  -- A row and a suffix fit together. Equality forces both to fill their parts.
  have join (xs ys : List Char) (m k : Nat) (h : le xs.length m) (g : le ys.length k) :
      And (le (xs.append ys).length (k.add m))
        (Eq (xs.append ys).length (k.add m) → And (Eq xs.length m) (Eq ys.length k)) :=
    xs.recOn (motive := fun zs => ∀ n, le zs.length n →
      And (le (zs.append ys).length (k.add n))
        (Eq (zs.append ys).length (k.add n) → And (Eq zs.length n) (Eq ys.length k)))
      (fun n _ => n.recOn (motive := fun j =>
        And (le ys.length (k.add j)) (Eq ys.length (k.add j) → And (Eq 0 j) (Eq ys.length k)))
        ⟨g,fun e => ⟨rfl,e⟩⟩
        (fun j ih => ⟨raise _ _ ih.left,fun e => False.elim (strict (k.add j)
          (Eq.subst (motive := fun n => le n (k.add j)) e ih.left))⟩))
      (fun _ zs ih n u => match n with
        | .zero => False.elim (empty zs.length u)
        | .succ j =>
          let prev := ih j u
          ⟨prev.left,fun e =>
            let eq := prev.right (congrArg (fun z : Nat => z.casesOn (motive := fun _ => Nat) 0 id) e)
            ⟨congrArg Nat.succ eq.left,eq.right⟩⟩) m h

  -- A positive memory budget can only be saturated by using all the ticks
  -- and filling each row. The empty traversal still has width zero.
  let full (c : Category) (t m : Nat) := And (Eq c.period t)
    (And (Ne t 0 → Eq c.width m) (Eq (c.map fun f => (Category.row f).length) (c.map fun _ => m)))
  let bound (c : Category) (t m : Nat) := And (le (count c) (capacity t m))
    (Eq (count c) (capacity t m) → Ne m 0 → full c t m)
  have limit (c : Category) (t m : Nat) : fits c t m → bound c t m :=
    c.recOn (motive := fun q => ∀ n, fits q n m → bound q n m)
      (fun n _ => match n with
        | .zero => ⟨rfl,fun _ _ => ⟨rfl,fun h => False.elim (h rfl),rfl⟩⟩
        | .succ j =>
          let pad := join [] [] m (capacity j m) rfl rfl
          ⟨pad.left,fun e pos => False.elim (pos (pad.right e).left.symm)⟩)
      (fun f fs ih n h => match n with
        | .zero => False.elim (empty fs.length h.left)
        | .succ j =>
          let w := widths f fs
          let tail := ih j ⟨h.left,trans _ _ _ w.right h.right⟩
          let add := join (Category.row f) (symbols fs) m (capacity j m)
            (trans _ _ _ w.left h.right) tail.left
          ⟨add.left,fun e pos =>
            let widthsEq := add.right e
            let rest := tail.right widthsEq.right pos
            ⟨congrArg Nat.succ rest.left,
             fun _ => antisym _ _ h.right (Eq.subst (motive := fun i => le i (Category.width (.cons f fs)))
               widthsEq.left w.left),
             show Eq (List.cons (Category.row f).length (fs.map fun a => (Category.row a).length))
                 (List.cons m (fs.map fun _ => m)) from
               congr (congrArg List.cons widthsEq.left) rest.right.right⟩⟩) t

  -- At full capacity, saving either resource forces a strict increase in the other.
  let lt (a b : Nat) := Eq (a.blt b) true
  have more (a b : Nat) (h : Not (le b a)) : lt a b :=
    (a.blt b).recOn (motive := fun d => Eq (a.blt b) d → lt a b)
      (fun e => False.elim (h ((compare a b).right e))) id rfl
  have tradeoff (c : Category) (t m : Nat) (time : Ne t 0) (memory : Ne m 0)
      (packed : Eq (count c) (capacity t m)) :
      And (lt c.period t → lt m c.width) (lt c.width m → lt t c.period) :=
    let tight (h : fits c t m) := (limit c t m h).right packed memory
    ⟨fun faster => more m c.width fun narrow =>
       let e := (tight ⟨(compare _ _).left faster,narrow⟩).left
       strict t (Eq.subst (motive := fun n => lt n t) e faster),
     fun narrower => more t c.period fun fast =>
       let e := (tight ⟨fast,(compare _ _).left narrower⟩).right.left time
       strict m (Eq.subst (motive := fun n => lt n m) e narrower)⟩

  -- With slack, 12 | 3 | i can become 12 | 3i at the same peak width.
  let ragged : Category :=
    .cons (.cons "12".toList []) (.cons (.cons "3".toList []) (.cons (.cons "i".toList []) []))
  have slack : And (Eq ragged.valid true) (And (Eq square.valid true)
      (And (Eq (symbols ragged) (symbols square))
        (And (lt square.period ragged.period) (Eq square.width ragged.width)))) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  And.intro lost (And.intro (@incomparable) (And.intro limit (And.intro tradeoff slack)))
