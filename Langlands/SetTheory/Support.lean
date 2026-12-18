prelude
import Langlands.SetTheory.Trajectories

/-!
# Union of visited rows

For a family of subsets of a common domain, take the points that every
upper bound must contain. These are exactly the points in at least one
member of the family. This constructs the union without a union axiom.
The argument works for empty, finite and infinite families.

In N the family consists of the rows of a trajectory. The set of symbols
in one cycle realizes the union. Keeping only the union loses which
points appeared together. Even the ordered symbols, period and peak
width agree for `12 → 3` and `1 → 23`. Only the first puts 1 and 2 together.
-/
proof supportUnion :=
  let iff (p q : Prop) := And (p → q) (q → p)
  let subset {A : Type} (s u : A → Prop) := ∀ x, s x → u x
  let bound {A I : Type} (rows : I → A → Prop) (u : A → Prop) :=
    ∀ i, subset (rows i) u
  let forced {A I : Type} (rows : I → A → Prop) (x : A) :=
    ∀ u, bound rows u → u x
  let occurs {A I : Type} (rows : I → A → Prop) (x : A) :=
    ∀ Q : Prop, (∀ i, rows i x → Q) → Q

  -- The points forced by all upper bounds form the least upper bound.
  have least {A I : Type} (rows : I → A → Prop) :
      And (bound rows (forced rows)) (∀ u, bound rows u → subset (forced rows) u) :=
    ⟨fun i x h _ upper => upper i x h, fun u upper _ h => h u upper⟩
  have membership {A I : Type} (rows : I → A → Prop) (x : A) :
      iff (forced rows x) (occurs rows x) :=
    ⟨fun h => h (occurs rows) (fun i _ u _ give => give i u),
     fun h => h _ fun i => (least rows).left i x⟩

  -- The finite power-set correspondence supplies a concrete list of members.
  let member (xs : List Char) (x : Char) :=
    xs.recOn (motive := fun _ => Prop) False (fun y _ rest => Or (Eq y x) rest)
  let tick (c : Category) (t : Fin c.period) :=
    member (Category.row ((c.phase t.val).headD []))
  let support (c : Category) := member (symbols c)
  have realizes (c : Category) (x : Char) : iff (support c x) (forced (tick c) x) :=
    let seen := trajectories.left.right.left c x
    let rule := membership (tick c) x
    ⟨fun h => rule.right (seen.left h), fun h => seen.right (rule.left h)⟩

  -- Can the union tell whether 1 and 2 ever shared a tick?
  let together (c : Category) :=
    ∀ Q : Prop, (∀ t, tick c t 1 → tick c t 2 → Q) → Q
  let a : Category := Primes.Memory.«2».append (.cons (.cons "3".toList []) [])
  let b : Category := Primes.Time.«1».append (.cons (.cons "23".toList []) [])
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun d => match d with | false => True | true => False) True.intro true h
  have notOne (x : Char) (h : Eq (x.beq 1) false) : Ne x 1 :=
    fun e => impossible (h.symm.trans (congrArg (fun z : Char => z.beq 1) e))
  have yes : together a := fun _ give => give ⟨0,rfl⟩ (Or.inl rfl) (Or.inr (Or.inl rfl))
  have no : Not (together b) :=
    fun h => h False fun t => match t with
      | ⟨.zero,_⟩ => fun _ => Or.rec (fun e => notOne 2 rfl e.symm) id
      | ⟨.succ .zero,_⟩ => fun u _ => Or.rec (notOne 2 rfl) (Or.rec (notOne 3 rfl) id) u
      | ⟨.succ (.succ .zero),h⟩ | ⟨.succ (.succ (.succ _)),h⟩ => False.elim (impossible h)
  have collision : And (Eq (Category.valid a) true) (And (Eq (Category.valid b) true)
      (And (Eq a.period b.period) (And (Eq a.width b.width)
        (And (Eq (symbols a) (symbols b)) (And (together a) (Not (together b))))))) :=
    ⟨rfl,rfl,rfl,rfl,rfl,yes,no⟩
  have loss (predict : Nat → Nat → List Char → Prop) :
      Not (∀ c : Category, Eq c.valid true → iff (predict c.period c.width (symbols c)) (together c)) :=
    fun h => no ((h b rfl).left ((h a rfl).right yes))
  have fromUnion (predict : (Char → Prop) → Prop) :
      Not (∀ c : Category, Eq c.valid true → iff (predict (support c)) (together c)) :=
    loss (fun _ _ xs => predict (member xs))
  And.intro (@least) (And.intro (@membership) (And.intro realizes
    (And.intro collision (And.intro loss fromUnion))))
