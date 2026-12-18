prelude
import Langlands.SetTheory.«∅»
import Langlands.SetTheory.Set
import Langlands.Information

/-!
# Empty set

In ZFC, Infinity already supplies an empty member (see `Dependencies.lean`).
The construction below uses only N's rules for ticks and memory.

Counting whole ticks as members, as in `Traversals.lean`, gives
one member in `∅.lean` — the empty tick. Taking the points in memory
as members gives none. This second reading witnesses the empty-set axiom.
Every valid traversal takes time. If it contains no points, shifting
by one tick leaves it unchanged. Anti-periodicity then forces one tick.

Forgetting time loses information in general. The traversals `1` and
`"" → 1` have the same symbols and different periods. At the empty set,
however, the rules determine the period uniquely.
-/
proof emptyTick :=
  let blank : Frame := .cons [] []
  let member {A : Type} (xs : List A) (x : A) :=
    xs.recOn (motive := fun _ => Prop) False (fun y _ rest => Or (Eq y x) rest)
  let empty (c : Category) := ∀ x, Not (member (symbols c) x)
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
  have time (c : Category) : Eq c.valid true → Eq (Nat.blt 0 c.period) true :=
    match c with
    | .nil => fun h => False.elim (impossible h)
    | .cons _ _ => fun _ => rfl
  have witness : And (Eq (Category.valid «∅») true) (And (Eq «∅».period 1)
      (And (Eq «∅».width 0) (And (Eq (memoryOrders «∅».width) [])
        (And (member «∅» blank) (empty «∅»))))) :=
    ⟨SetTheory.«∅».valid, SetTheory.«∅».time,
      SetTheory.«∅».memory, rfl, Or.inl rfl, fun _ h => h⟩

  -- If the widest row has length zero, each row contributes no symbols.
  have positive (xs : List Char) : Not (Eq xs.length.succ 0) :=
    fun h => impossible (congrArg (Nat.blt 0) h.symm)
  have peak (xs ys : List Char) :
      Eq (cond (xs.length.blt ys.length) ys xs).length 0 → And (Eq xs []) (Eq ys.length 0) :=
    match xs, ys with
    | .nil, .nil => fun _ => ⟨rfl,rfl⟩
    | .nil, .cons _ tail | .cons _ tail, .nil => fun h => False.elim (positive tail h)
    | .cons x a, .cons y b =>
      let full (d : Bool) : Not (Eq (cond d (List.cons y b) (List.cons x a)).length 0) :=
        match d with | false => positive a | true => positive b
      fun h => False.elim (full (a.length.blt b.length) h)
  have vacant (c : Category) : Eq c.width 0 → empty c :=
    c.recOn (motive := fun t => Eq (Category.width t) 0 → empty t)
      (fun _ _ h => h)
      (fun f fs ih h =>
        have rows : And (Eq (Category.row f) []) (Eq (Category.width fs) 0) := peak (Category.row f) _ h
        Eq.subst (motive := fun xs : List Char => ∀ x, Not (member (xs.append (symbols fs)) x))
          rows.left.symm (ih rows.right))

  -- A blank can pass every tick of an empty traversal without changing it.
  let same := List.equalBy (List.equalBy (List.equalBy Char.beq))
  let shift (fs : Category) := Eq (same (.cons blank fs) (fs.append «∅»)) true
  have rotate (fs : Category) : Eq fs.monotone true → empty fs → shift fs :=
    fs.recOn (motive := fun t => Eq (Category.monotone t) true → empty t → shift t)
      (fun _ _ => rfl)
      (fun f _ ih => match f with
        | .nil | .cons _ (.cons _ _) => fun h _ => False.elim (impossible h)
        | .cons .nil .nil => fun h z => ih h z
        | .cons (.cons x _) .nil => fun _ z => False.elim (z x (Or.inl rfl)))
  have both (a b : Bool) : Eq (a.and b) true → And (Eq a true) (Eq b true) :=
    match a with
    | false => fun h => False.elim (impossible h)
    | true => fun h => ⟨rfl,h⟩
  have repeated (b rest : Bool) : Eq b true →
      Eq (match b with | true => false | false => rest) true → False :=
    match b with | true => fun _ => impossible | false => fun h _ => impossible h
  have unique (c : Category) : Eq c.valid true → empty c → Eq c «∅» :=
    match c with
    | .nil | .cons .nil _ | .cons (.cons _ (.cons _ _)) _ =>
      fun h _ => False.elim (impossible h)
    | .cons (.cons (.cons x _) .nil) _ => fun _ z => False.elim (z x (Or.inl rfl))
    | .cons (.cons .nil .nil) .nil => fun _ _ => rfl
    | .cons (.cons .nil .nil) (.cons f fs) => fun h z =>
      let tail : Category := .cons f fs
      let ok := both tail.monotone (Category.antiperiodic (.cons blank tail)) h
      False.elim (repeated _ _ (rotate tail ok.left z) ok.right)

  have widthZero (c : Category) (valid : Eq c.valid true) (h : Eq c.width 0) : Eq c «∅» :=
    unique c valid (vacant c h)

  -- Inserting an empty tick changes the period but leaves every symbol intact.
  let one := Primes.Time.«1»
  let delayed := «∅».append one
  have loss (decode : List Char → Nat) :
      Not (∀ c : Category, Eq c.valid true → Eq (decode (symbols c)) c.period) :=
    fun h => impossible (congrArg (fun n : Nat => n.blt 2)
      ((h delayed rfl).symm.trans (h one rfl)))
  And.intro witness (And.intro time (And.intro unique (And.intro widthZero loss)))
