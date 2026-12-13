import Lean.Elab.Command

/-!
# Theory of N

From the project root, run `lean -DwarningAsError=true foundation/TheoryOfN.lean` (Lean 4.34.1).
No packages or generated proof files are required.

What information must survive unfolding? `N.orderedBranches` and
`N.reversedBranches` classify the behavior of finite expressions across
both kinds of branch. `ToN.theory` connects these laws to the geometry
of the signed chains. The relation to a measured field is a hypothesis.

The mathematical part uses the staged verifier of `d4e7889:verified_model/FTN.n`, including
its four pillars. The diagonal uses the pointwise Lawvere argument from
`ab9f6e2:verified_model/FTN.lean`. The three functors follow the equations in
`bd94285:stdlib/N.bend` and the unfolding rules below. The concluding theorem states
the scope of certification inside this model.

Theorem 6.5 of 2a693e0:PAPER_v2.md distinguishes witnesses in a five-operation
polarized algebra. The later ab9f6e2 certificate adds a strict stage guard.
In d4e7889 the six fields of FTNPrimitives include a unary dual, a tensor
and composition of morphisms. FTNSeparationFor supplies witnesses for
these fields. It never quantifies over subalphabets. The three questions
about the present vocabulary are treated separately by N.uniformBasis,
N.structuralBasis and N.exactlyFunctors.

Read `FTN.Fundamental` for the statement and `FTN.ftn` for the proof.
`N` gives the structural laws. `N.Source` defines the witnesses. `FTN.Chu`,
`FTN.Arithmetic` and `FTN.Stages` deal with evidence. `FTN.Hamilton` and
`FTN.Tower` develop the geometry. `FTN.Checked` lists the obligations
of a candidate and `FTN.Verified` lists the consequences.
-/

/-! ## Six structural forms and three fundamental functors

Equality of categories means equality of finite unfolded trees. Composition
retains its two children. Only superposition executes the sequence.
-/
namespace N

inductive Category where
  | construct | refute
  | pile (x : Category)
  | tick (x : Category)
  | parallel (x y : Category)
  | sequence (x y : Category)
  deriving DecidableEq

open Category

-- † Polarity
def dual : Category → Category
  | construct => refute
  | refute => construct
  | pile x => pile (dual x)
  | tick x => tick (dual x)
  | parallel a b => parallel (dual a) (dual b)
  | sequence a b => sequence (dual b) (dual a)

-- τ Evolution
def τ : Category → Category
  | construct => tick construct
  | refute => tick refute
  | pile x => pile (τ x)
  | tick x => tick (τ x)
  | parallel a b => parallel (τ a) (τ b)
  | sequence a b => sequence (τ a) (τ b)

-- ⊙ Superposition
def act : Category → Category → Category
  | construct, x => x
  | refute, x => dual x
  | pile a, x => pile (act a x)
  | tick a, x => tick (act a x)
  | parallel a b, x => parallel (act a x) (act b x)
  | sequence a b, x => act a (act b x)

-- Comparing by paired successor cancellation makes the successor law definitional.
def taller : Nat → Nat → Nat
  | 0, n => n
  | m + 1, 0 => m + 1
  | m + 1, n + 1 => (taller m n).succ

-- Maximum tick count along a branch.
def height : Category → Nat
  | construct | refute => 0
  | pile x => height x
  | tick x => (height x).succ
  | parallel a b | sequence a b => taller (height a) (height b)

theorem progress (x : Category) : height (τ x) = (height x).succ := by
  induction x with
  | construct | refute => rfl
  | pile x hx => exact hx
  | tick x hx => exact congrArg Nat.succ hx
  | parallel a b ha hb | sequence a b ha hb =>
    change taller (height (τ a)) (height (τ b)) = (taller (height a) (height b)).succ
    rw [ha, hb]
    rfl

theorem noFixedPoint (x : Category) : τ x ≠ x :=
  fun h => Nat.succ_ne_self (height x) ((progress x).symm.trans (congrArg height h))

def advance : Nat → Category → Category
  | 0, x => x
  | n + 1, x => τ (advance n x)

theorem elapsed (n : Nat) (x : Category) :
    height (advance n x) = height x + n := by
  induction n with
  | zero => rfl
  | succ n hn => exact (progress (advance n x)).trans (congrArg Nat.succ hn)

theorem noReturn (x : Category) (a b : Nat) :
    advance (b + a + 1) x ≠ x := by
  intro h
  have later : height x < height (advance (b + a + 1) x) := by
    rw [elapsed]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  exact Nat.ne_of_lt later (congrArg height h.symm)

-- A covering table would supply a fixed point for every endomap.
def Covers {A : Type u} {B : Type v} (F : A → A → B) :=
  ∀ g : A → B, ∃ r, ∀ x, F r x = g x

theorem lawvere {A : Type u} {B : Type v} (F : A → A → B) (cover : Covers F)
    (g : B → B) : ∃ b, g b = b := by
  obtain ⟨r, h⟩ := cover (fun x => g (F x x))
  exact ⟨F r r, (h r).symm⟩

theorem notPointSurjective {A : Type u} (F : A → A → Category) : ¬ Covers F := by
  intro cover
  obtain ⟨b, h⟩ := lawvere F cover τ
  exact noFixedPoint b h

theorem escapes {A : Type u} (F : A → A → Category) (r : A) :
    τ (F r r) ≠ F r r := noFixedPoint (F r r)

theorem paired {a b c d : Category} (op : Category → Category → Category)
    (h : a = b) (k : c = d) : op a c = op b d := congr (congrArg op h) k

theorem dualCommutes (x : Category) : τ (dual x) = dual (τ x) := by
  induction x with
  | construct | refute => rfl
  | pile x h => exact congrArg pile h
  | tick x h => exact congrArg tick h
  | parallel a b ha hb => exact paired parallel ha hb
  | sequence a b ha hb => exact paired sequence hb ha

theorem actCommutes (r x : Category) : τ (act r x) = act r (τ x) := by
  induction r generalizing x with
  | construct => rfl
  | refute => exact dualCommutes x
  | pile a h => exact congrArg pile (h x)
  | tick a h => exact congrArg tick (h x)
  | parallel a b ha hb => exact paired parallel (ha x) (hb x)
  | sequence a b ha hb => exact (ha (act b x)).trans (congrArg (act a) (hb x))

-- Every candidate D fails on its own input.
theorem noDiagonalMint (D : Category) : ¬ (∀ x, act D x = act x (τ x)) :=
  fun h => escapes act D ((actCommutes D D).trans (h D).symm)

-- Equality as actions loses information about the two forms.
def keep := construct
def keepTwice := sequence keep keep
def sameAction (r s : Category) := ∀ x, act r x = act s x

theorem agree : sameAction keep keepTwice := fun _ => rfl

theorem distinguish (x : Category) : act (τ keep) x ≠ act (τ keepTwice) x := by
  intro h
  have e : tick x = tick (tick x) := h
  exact Nat.succ_ne_self (height x) (congrArg height (Category.tick.inj e).symm)

theorem evolutionSeparates :
    ¬ (∀ r s, sameAction r s → sameAction (τ r) (τ s)) :=
  fun h => distinguish construct (h keep keepTwice agree construct)

theorem involution (x : Category) : dual (dual x) = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel a b ha hb => exact paired parallel ha hb
  | sequence a b ha hb => exact paired sequence ha hb

/-! ### Which structural forms must be available to mint every tree?

A form is a possible head of a normal form. A different question asks which
heads must be available *as input* given unrestricted use of †, τ and ⊙.
The construction below gives a necessary and sufficient condition.
-/

inductive Form where
  | construct | refute | pile | tick | parallel | sequence

inductive Built (use : Form → Prop) : Category → Prop where
  | yes : use .construct → Built use construct
  | no : use .refute → Built use refute
  | up {x} : use .pile → Built use x → Built use (pile x)
  | next {x} : use .tick → Built use x → Built use (tick x)
  | both {x y} : use .parallel → Built use x → Built use y → Built use (parallel x y)
  | thenDo {x y} : use .sequence → Built use x → Built use y → Built use (sequence x y)
  | flip {x} : Built use x → Built use (dual x)
  | evolve {x} : Built use x → Built use (τ x)
  | apply {r x} : Built use r → Built use x → Built use (act r x)

section
variable {use : Form → Prop}

-- Polarity can exchange leaves. Evolution can introduce ticks. No functor
-- introduces a fresh pile, parallel or sequence node from scratch.
def Supported (use : Form → Prop) : Category → Prop
  | construct | refute => use .construct ∨ use .refute
  | tick x => Supported use x
  | pile x => use .pile ∧ Supported use x
  | parallel a b => use .parallel ∧ Supported use a ∧ Supported use b
  | sequence a b => use .sequence ∧ Supported use a ∧ Supported use b

theorem dualSupport {x} : Supported use x → Supported use (dual x) := by
  induction x with
  | construct | refute => exact id
  | tick x h => exact h
  | pile x h => exact fun p => ⟨p.1, h p.2⟩
  | parallel a b ha hb => exact fun p => ⟨p.1, ha p.2.1, hb p.2.2⟩
  | sequence a b ha hb => exact fun p => ⟨p.1, hb p.2.2, ha p.2.1⟩

theorem evolveSupport {x} : Supported use x → Supported use (τ x) := by
  induction x with
  | construct | refute => exact id
  | tick x h => exact h
  | pile x h => exact fun p => ⟨p.1, h p.2⟩
  | parallel a b ha hb | sequence a b ha hb => exact fun p => ⟨p.1, ha p.2.1, hb p.2.2⟩

theorem actSupport {r x} : Supported use r → Supported use x → Supported use (act r x) := by
  induction r generalizing x with
  | construct => exact fun _ => id
  | refute => exact fun _ => dualSupport
  | tick r h => exact h
  | pile r h => exact fun p q => ⟨p.1, h p.2 q⟩
  | parallel a b ha hb => exact fun p q => ⟨p.1, ha p.2.1 q, hb p.2.2 q⟩
  | sequence a b ha hb => exact fun p q => ha p.2.1 (hb p.2.2 q)

theorem support {x} (h : Built use x) : Supported use x := by
  induction h with
  | yes h => exact Or.inl h
  | no h => exact Or.inr h
  | up h _ ih => exact ⟨h, ih⟩
  | next _ _ ih => exact ih
  | both h _ _ a b | thenDo h _ _ a b => exact ⟨h, a, b⟩
  | flip _ ih => exact dualSupport ih
  | evolve _ ih => exact evolveSupport ih
  | apply _ _ a b => exact actSupport a b

def Complete (use : Form → Prop) :=
  (use .construct ∨ use .refute) ∧ use .pile ∧ use .parallel ∧ use .sequence

theorem basis (use : Form → Prop) : (∀ x, Built use x) ↔ Complete use := by
  constructor
  · intro all
    exact ⟨support (all construct), (support (all (pile construct))).1,
      (support (all (parallel construct construct))).1,
      (support (all (sequence construct construct))).1⟩
  · rintro ⟨leaf, up, both, seq⟩ x
    have seed : Built use construct :=
      leaf.elim Built.yes (fun h => Built.flip (Built.no h))
    induction x with
    | construct => exact seed
    | refute => exact Built.flip seed
    | pile x h => exact .up up h
    | tick x h => exact Built.apply (Built.evolve seed) h
    | parallel a b ha hb => exact .both both ha hb
    | sequence a b ha hb => exact .thenDo seq ha hb

end


/-! ### Progress survives interaction on either side

Insert a tick at a subtree. Polarity moves the insertion. Superposition
may copy it, but cannot erase it. Counting ticks over the entire tree gives
a strict order even when a change happens off the longest branch.
-/
inductive Grows : Category → Category → Prop where
  | step (x) : Grows x (tick x)
  | underPile {x y} : Grows x y → Grows (pile x) (pile y)
  | underTick {x y} : Grows x y → Grows (tick x) (tick y)
  | both {x y a b} : Grows x y → Grows a b → Grows (parallel x a) (parallel y b)
  | chain {x y a b} : Grows x y → Grows a b → Grows (sequence x a) (sequence y b)
  | trans {x y z} : Grows x y → Grows y z → Grows x z

def ticks : Category → Nat
  | construct | refute => 0
  | pile x => ticks x
  | tick x => (ticks x).succ
  | parallel x y | sequence x y => ticks x + ticks y

theorem Grows.strict {x y} (h : Grows x y) : ticks x < ticks y := by
  induction h with
  | step _ => exact Nat.lt_succ_self _
  | underPile _ ih => exact ih
  | underTick _ ih => exact Nat.succ_lt_succ ih
  | both _ _ a b | chain _ _ a b => exact Nat.add_lt_add a b
  | trans _ _ a b => exact Nat.lt_trans a b

theorem Grows.flip {x y} (h : Grows x y) : Grows (dual x) (dual y) := by
  induction h with
  | step _ => exact Grows.step _
  | underPile _ ih => exact underPile ih
  | underTick _ ih => exact underTick ih
  | both _ _ a b => exact both a b
  | chain _ _ a b => exact chain b a
  | trans _ _ a b => exact trans a b

theorem Grows.input {x y} (h : Grows x y) (r : Category) : Grows (act r x) (act r y) := by
  induction r generalizing x y with
  | construct => exact h
  | refute => exact h.flip
  | pile _ ih => exact underPile (ih h)
  | tick _ ih => exact underTick (ih h)
  | parallel _ _ a b => exact both (a h) (b h)
  | sequence _ _ a b => exact a (b h)

theorem Grows.operator {r s} (h : Grows r s) (x : Category) : Grows (act r x) (act s x) := by
  induction h generalizing x with
  | step _ => exact step _
  | underPile _ ih => exact underPile (ih x)
  | underTick _ ih => exact underTick (ih x)
  | both _ _ a b => exact both (a x) (b x)
  | chain l _ a b => exact trans (a _) ((b x).input _)
  | trans _ _ a b => exact trans (a x) (b x)

theorem grows (x : Category) : Grows x (τ x) := by
  induction x with
  | construct | refute => exact Grows.step _
  | pile x h => exact .underPile h
  | tick x h => exact .underTick h
  | parallel a b ha hb => exact .both ha hb
  | sequence a b ha hb => exact .chain ha hb

theorem observedProgress (r x : Category) : act (τ r) x ≠ act r x :=
  fun eq => Nat.ne_of_lt ((grows r).operator x).strict (congrArg ticks eq.symm)

/-! ### What a single observation determines

Testing on ⊤ determines the entire action. It forgets internal sequences,
so it cannot justify substitution under τ. -/
def Plain : Category → Prop
  | construct | refute => True
  | pile x | tick x => Plain x
  | parallel a b => Plain a ∧ Plain b
  | sequence _ _ => False

theorem plainDual {x} : Plain x → Plain (dual x) := by
  induction x with
  | construct | refute => exact id
  | pile _ ih | tick _ ih => exact ih
  | parallel _ _ ha hb => exact fun p => ⟨ha p.1, hb p.2⟩
  | sequence _ _ _ _ => exact False.elim

theorem plainAction (r : Category) {x} : Plain x → Plain (act r x) := by
  induction r generalizing x with
  | construct => exact id
  | refute => exact plainDual
  | pile _ ih | tick _ ih => exact ih
  | parallel _ _ ha hb => exact fun p => ⟨ha p, hb p⟩
  | sequence _ _ ha hb => exact fun p => ha (hb p)

theorem plainFlip {x} (h : Plain x) (y) : act (dual x) y = dual (act x y) := by
  induction x with
  | construct => rfl
  | refute => exact (involution y).symm
  | pile _ ih => exact congrArg pile (ih h)
  | tick _ ih => exact congrArg tick (ih h)
  | parallel _ _ ha hb => exact paired parallel (ha h.1) (hb h.2)
  | sequence _ _ _ _ => exact False.elim h

theorem plainCompose (r : Category) {x} (h : Plain x) (y) :
    act (act r x) y = act r (act x y) := by
  induction r generalizing x with
  | construct => rfl
  | refute => exact plainFlip h y
  | pile _ ih => exact congrArg pile (ih h)
  | tick _ ih => exact congrArg tick (ih h)
  | parallel _ _ ha hb => exact paired parallel (ha h) (hb h)
  | sequence a b ha hb =>
    exact (ha (plainAction b h)).trans (congrArg (act a) (hb h))

theorem oneObservation (r s : Category) :
    sameAction r s ↔ act r construct = act s construct :=
  ⟨fun h => h construct, fun e y =>
    (plainCompose r (x := construct) trivial y).symm.trans
      ((congrArg (fun x => act x y) e).trans (plainCompose s (x := construct) trivial y))⟩

-- The value at ⊤ determines the only possible action. On ↑ ⊤, evolution
-- ticks the leaf inside the pile, whereas acting by → ⊤ ticks the outside.
theorem actionCriterion (F : Category → Category) :
    (∃ r, ∀ x, act r x = F x) ↔ ∀ x, act (F construct) x = F x := by
  constructor
  · rintro ⟨r, h⟩ x
    rw [← h construct]
    exact (plainCompose r (x := construct) trivial x).trans (h x)
  · exact fun h => ⟨F construct, h⟩

theorem evolutionOutside : ¬ ∃ r, ∀ x, act r x = τ x := by
  intro h
  have bad : tick (pile construct) = pile (tick construct) :=
    (actionCriterion τ).mp h (pile construct)
  exact Category.noConfusion bad

/-! ### Which of the nine symbols suffice on unknown inputs?

In contrast with `basis`, count the three functors as well. A finite expression
may reuse its inputs or omit them. It must express the same function for every
assignment. Variables here describe substitution in N expressions. This adds
no recursion, case analysis or binders to N. The empty set of variables tests
whether the alphabet itself can supply a leaf. -/
section
inductive Symbol where
  | form (head : Form)
  | polarity | evolution | superposition

abbrev Alphabet := Symbol → Bool

inductive Express (u : Alphabet) {ι : Type} : ((ι → Category) → Category) → Prop where
  | var (i : ι) : Express u (fun x => x i)
  | yes : u (.form .construct) → Express u (fun _ => construct)
  | no : u (.form .refute) → Express u (fun _ => refute)
  | up {a} : u (.form .pile) → Express u a → Express u (fun x => pile (a x))
  | next {a} : u (.form .tick) → Express u a → Express u (fun x => tick (a x))
  | both {a b} : u (.form .parallel) → Express u a → Express u b →
      Express u (fun x => parallel (a x) (b x))
  | chain {a b} : u (.form .sequence) → Express u a → Express u b →
      Express u (fun x => sequence (a x) (b x))
  | flip {a} : u .polarity → Express u a → Express u (fun x => dual (a x))
  | evolve {a} : u .evolution → Express u a → Express u (fun x => τ (a x))
  | apply {a b} : u .superposition → Express u a → Express u b →
      Express u (fun x => act (a x) (b x))

def Spans (u : Alphabet) : Prop :=
  ∀ {ι : Type} {f : (ι → Category) → Category}, Express (fun _ => true) f → Express u f

variable {u : Alphabet} {ι : Type} {f : (ι → Category) → Category}

theorem Express.ground {g : (Empty → Category) → Category} (h : Express u g) :
    Built (fun k => u (.form k)) (g Empty.elim) := by
  induction h with
  | var i => exact nomatch i
  | yes h => exact .yes h
  | no h => exact .no h
  | up h _ p => exact .up h p
  | next h _ p => exact .next h p
  | both h _ _ p q => exact .both h p q
  | chain h _ _ p q => exact .thenDo h p q
  | flip _ _ p => exact .flip p
  | evolve _ _ p => exact .evolve p
  | apply _ _ _ p q => exact .apply p q

-- Either a selected symbol breaks the relation, or every expression preserves it.
theorem Express.preserves (h : Express u f) (R : Category → Category → Prop)
    (yes : u (.form .construct) → R construct construct)
    (no : u (.form .refute) → R refute refute)
    (up : ∀ {a b}, u (.form .pile) → R a b → R (pile a) (pile b))
    (tick : ∀ {a b}, u (.form .tick) → R a b → R (tick a) (tick b))
    (pair : ∀ {a b c d}, u (.form .parallel) → R a b → R c d → R (parallel a c) (parallel b d))
    (chain : ∀ {a b c d}, u (.form .sequence) → R a b → R c d → R (sequence a c) (sequence b d))
    (flip : ∀ {a b}, u .polarity → R a b → R (dual a) (dual b))
    (evolve : ∀ {a b}, u .evolution → R a b → R (τ a) (τ b))
    (apply : ∀ {a b c d}, u .superposition → R a b → R c d → R (act a c) (act b d))
    {x y : ι → Category} (env : ∀ i, R (x i) (y i)) : R (f x) (f y) := by
  induction h with
  | var i => exact env i
  | yes h => exact yes h
  | no h => exact no h
  | up h _ p => exact up h p
  | next h _ p => exact tick h p
  | both h _ _ p q => exact pair h p q
  | chain h _ _ p q => exact chain h p q
  | flip h _ p => exact flip h p
  | evolve h _ p => exact evolve h p
  | apply h _ _ p q => exact apply h p q

-- Compare the actions of a category and its dual on every input.
def BothActions (a b : Category) := sameAction a b ∧ sameAction (dual a) (dual b)

theorem BothActions.flip {a b} (h : BothActions a b) : BothActions (dual a) (dual b) :=
  ⟨h.2, by rw [involution, involution]; exact h.1⟩

theorem BothActions.input (r : Category) {a b} (h : BothActions a b) :
    BothActions (act r a) (act r b) := by
  induction r generalizing a b with
  | construct => exact h
  | refute => exact h.flip
  | pile _ p => exact ⟨fun x => congrArg pile ((p h).1 x), fun x => congrArg pile ((p h).2 x)⟩
  | tick _ p => exact ⟨fun x => congrArg tick ((p h).1 x), fun x => congrArg tick ((p h).2 x)⟩
  | parallel _ _ p q =>
    exact ⟨fun x => paired parallel ((p h).1 x) ((q h).1 x),
      fun x => paired parallel ((p h).2 x) ((q h).2 x)⟩
  | sequence _ _ p q => exact p (q h)

theorem sameChain {a b c d} (p : sameAction a b) (q : sameAction c d) :
    sameAction (sequence a c) (sequence b d) :=
  fun x => (p (act c x)).trans (congrArg (act b) (q x))

-- Every operation except τ preserves agreement of both actions. The triple
-- identity agrees with the single identity on both sides since †³ = †.
-- Evolving first exposes all three leaves as three ticks instead of one.
theorem Spans.needsEvolution (all : Spans u) : u .evolution = true := by
  by_cases e : u .evolution = true
  · exact e
  let t := sequence construct (sequence construct construct)
  have h : Express u (fun x : Unit → Category => τ (x ())) := all (.evolve rfl (.var ()))
  have pair : BothActions (τ t) (τ construct) := h.preserves BothActions
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (fun _ p => ⟨fun x => congrArg pile (p.1 x), fun x => congrArg pile (p.2 x)⟩)
    (fun _ p => ⟨fun x => congrArg tick (p.1 x), fun x => congrArg tick (p.2 x)⟩)
    (fun _ p q => ⟨fun x => paired parallel (p.1 x) (q.1 x),
      fun x => paired parallel (p.2 x) (q.2 x)⟩)
    (fun _ p q => ⟨sameChain p.1 q.1, sameChain q.2 p.2⟩)
    (fun _ p => p.flip) (fun h => (e h).elim)
    (fun {a b c d} _ p q => by rw [p.1 c]; exact q.input b)
    (x := fun _ => t) (y := fun _ => construct)
    (fun _ => ⟨fun _ => rfl, fun x => involution (dual x)⟩)
  have impossible : (3 : Nat) = 1 := congrArg ticks (pair.1 construct)
  exact False.elim (Nat.noConfusion (Nat.succ.inj impossible))

-- Only ⊙ can expose a pile hidden behind a sequence at the root.
def startsPile : Category → Bool
  | pile _ => true
  | construct | refute | tick _ | parallel _ _ | sequence _ _ => false

theorem Spans.needsSuperposition (all : Spans u) : u .superposition = true := by
  by_cases e : u .superposition = true
  · exact e
  let t := sequence (pile construct) construct
  have h : Express u (fun x : Unit → Category => act (x ()) (x ())) :=
    all (.apply rfl (.var ()) (.var ()))
  have impossible : true = false :=
    h.preserves (fun a b => startsPile a = startsPile b)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun {a b} _ p => by cases a <;> cases b <;> exact p)
      (fun {a b} _ p => by cases a <;> cases b <;> exact p)
      (fun h => (e h).elim) (x := fun _ => t) (y := fun _ => construct) (fun _ => rfl)
  exact False.elim (Bool.noConfusion impossible)

def OnlyTop : Category → Prop
  | construct => True
  | refute => False
  | pile a | tick a => OnlyTop a
  | parallel a b | sequence a b => OnlyTop a ∧ OnlyTop b

theorem OnlyTop.evolve {a} (h : OnlyTop a) : OnlyTop (τ a) := by
  induction a with
  | construct | refute => exact h
  | pile _ p | tick _ p => exact p h
  | parallel _ _ p q | sequence _ _ p q => exact ⟨p h.1, q h.2⟩

theorem OnlyTop.apply {a b} (h : OnlyTop a) (k : OnlyTop b) : OnlyTop (act a b) := by
  induction a generalizing b with
  | construct => exact k
  | refute => exact False.elim h
  | pile _ p | tick _ p => exact p h k
  | parallel _ _ p q => exact ⟨p h.1 k, q h.2 k⟩
  | sequence _ _ p q => exact p h.1 (q h.2 k)

theorem Spans.needsNegative (all : Spans u) : u (.form .refute) = true ∨ u .polarity = true := by
  by_cases n : u (.form .refute) = true
  · exact .inl n
  by_cases p : u .polarity = true
  · exact .inr p
  have h : Express u (fun _ : Empty → Category => refute) := all (.no rfl)
  have impossible : OnlyTop refute :=
    h.preserves (fun a _ => OnlyTop a)
      (fun _ => trivial) (fun e => (n e).elim) (fun _ a => a) (fun _ a => a)
      (fun _ a b => ⟨a,b⟩) (fun _ a b => ⟨a,b⟩)
      (fun e => (p e).elim) (fun _ a => a.evolve) (fun _ a b => a.apply b)
      (x := Empty.elim) (y := Empty.elim) (fun i => nomatch i)
  exact False.elim impossible

-- Among the existing nine symbols the only six-symbol basis uses ⊥.
-- The alternative with ⊤ must also supply †. Direct access to → is optional.
def Sufficient (u : Alphabet) : Prop :=
  (u (.form .refute) = true ∨ (u (.form .construct) = true ∧ u .polarity = true)) ∧
  u (.form .pile) = true ∧ u (.form .parallel) = true ∧ u (.form .sequence) = true ∧
  u .evolution = true ∧ u .superposition = true

theorem uniformBasis (u : Alphabet) : Spans u ↔ Sufficient u := by
  constructor
  · intro all
    have closed (c : Category) : Built (fun k => u (.form k)) c := by
      have tree : Express (fun _ => true) (fun _ : Empty → Category => c) := by
        induction c with
        | construct => exact .yes rfl
        | refute => exact .no rfl
        | pile _ p => exact .up rfl p
        | tick _ p => exact .next rfl p
        | parallel _ _ p q => exact .both rfl p q
        | sequence _ _ p q => exact .chain rfl p q
      exact (all tree).ground
    obtain ⟨leaf, up, both, seq⟩ := (basis _).mp closed
    refine ⟨?_, up, both, seq, all.needsEvolution, all.needsSuperposition⟩
    exact all.needsNegative.elim Or.inl (fun p => leaf.elim (fun y => .inr ⟨y,p⟩) Or.inl)
  · rintro ⟨seed, up, both, seq, e, ap⟩ ι f h
    have neg : Express u (fun _ : ι → Category => refute) :=
      seed.elim Express.no (fun p => .flip p.2 (.yes p.1))
    have pos : Express u (fun _ : ι → Category => construct) := .apply ap neg neg
    induction h with
    | var i => exact .var i
    | yes _ => exact pos
    | no _ => exact neg
    | up _ _ a => exact .up up a
    | next _ _ a => exact .apply ap (.evolve e pos) a
    | both _ _ _ a b => exact .both both a b
    | chain _ _ _ a b => exact .chain seq a b
    | flip _ _ a => exact .apply ap neg a
    | evolve _ _ a => exact .evolve e a
    | apply _ _ _ a b => exact .apply ap a b

end

/-! ### Recognizing structure from unique decomposition

An application records one symbol and the actual arguments of that symbol.
Recovering it from the output requires both disjoint ranges across symbols
and joint injectivity in their arguments. No head is designated in advance.
-/
inductive Application where
  | yes | no
  | up (a : Category) | next (a : Category)
  | both (a b : Category) | chain (a b : Category)
  | flip (a : Category) | evolve (a : Category) | apply (a b : Category)

def Application.symbol : Application → Symbol
  | .yes => .form .construct
  | .no => .form .refute
  | .up _ => .form .pile
  | .next _ => .form .tick
  | .both _ _ => .form .parallel
  | .chain _ _ => .form .sequence
  | .flip _ => .polarity
  | .evolve _ => .evolution
  | .apply _ _ => .superposition

def Application.result : Application → Category
  | .yes => construct
  | .no => refute
  | .up a => pile a
  | .next a => tick a
  | .both a b => parallel a b
  | .chain a b => sequence a b
  | .flip a => dual a
  | .evolve a => τ a
  | .apply a b => act a b

def UniqueDecomposition (u : Alphabet) : Prop :=
  (∀ a, Express u (fun _ : Empty → Category => a)) ∧
  ∀ p q : Application, u p.symbol → u q.symbol → p.result = q.result → p = q

theorem Express.lastStep {u : Alphabet} {f : (Empty → Category) → Category}
    (h : Express u f) : ∃ p : Application, u p.symbol = true ∧ p.result = f Empty.elim := by
  cases h with
  | var i => exact nomatch i
  | yes h => exact ⟨.yes, h, rfl⟩
  | no h => exact ⟨.no, h, rfl⟩
  | @up a h _ => exact ⟨.up (a Empty.elim), h, rfl⟩
  | @next a h _ => exact ⟨.next (a Empty.elim), h, rfl⟩
  | @both a b h _ _ => exact ⟨.both (a Empty.elim) (b Empty.elim), h, rfl⟩
  | @chain a b h _ _ => exact ⟨.chain (a Empty.elim) (b Empty.elim), h, rfl⟩
  | @flip a h _ => exact ⟨.flip (a Empty.elim), h, rfl⟩
  | @evolve a h _ => exact ⟨.evolve (a Empty.elim), h, rfl⟩
  | @apply a b h _ _ => exact ⟨.apply (a Empty.elim) (b Empty.elim), h, rfl⟩

def unpack : Category → Application
  | construct => .yes
  | refute => .no
  | pile a => .up a
  | tick a => .next a
  | parallel a b => .both a b
  | sequence a b => .chain a b

-- Once the three overlapping ranges are excluded, every step is recoverable.
theorem Application.recover {u : Alphabet} (flip : u .polarity = false)
    (evolve : u .evolution = false) (apply : u .superposition = false)
    (p : Application) (h : u p.symbol = true) : unpack p.result = p := by
  cases p <;> first
    | rfl
    | exact Bool.noConfusion (flip.symm.trans h)
    | exact Bool.noConfusion (evolve.symm.trans h)
    | exact Bool.noConfusion (apply.symm.trans h)

theorem structuralBasis (u : Alphabet) :
    UniqueDecomposition u ↔ (∀ k, u (.form k) = true) ∧
      u .polarity = false ∧ u .evolution = false ∧ u .superposition = false := by
  constructor
  · rintro ⟨closed, unique⟩
    -- Every complete alphabet contains ∥. Each functor overlaps its range.
    have pair : u (.form .parallel) = true :=
      (support (closed (parallel construct construct)).ground).1
    have flip : u .polarity = false := by
      cases h : u .polarity with
      | false => rfl
      | true =>
        exact nomatch unique (.flip (parallel construct construct))
          (.both refute refute) h pair rfl
    have evolve : u .evolution = false := by
      cases h : u .evolution with
      | false => rfl
      | true =>
        exact nomatch unique (.evolve (parallel construct construct))
          (.both (tick construct) (tick construct)) h pair rfl
    have apply : u .superposition = false := by
      cases h : u .superposition with
      | false => rfl
      | true =>
        exact nomatch unique (.apply construct (parallel construct construct))
          (.both construct construct) h pair rfl
    have all (a : Category) : u (unpack a).symbol = true := by
      obtain ⟨p, hp, rfl⟩ := (closed a).lastStep
      rw [Application.recover flip evolve apply p hp]
      exact hp
    refine ⟨?_, flip, evolve, apply⟩
    intro k
    cases k with
    | construct => exact all construct
    | refute => exact all refute
    | pile => exact all (pile construct)
    | tick => exact all (tick construct)
    | parallel => exact pair
    | sequence => exact all (sequence construct construct)
  · rintro ⟨forms, flip, evolve, apply⟩
    constructor
    · intro a
      induction a with
      | construct => exact .yes (forms _)
      | refute => exact .no (forms _)
      | pile _ p => exact .up (forms _) p
      | tick _ p => exact .next (forms _) p
      | parallel _ _ p q => exact .both (forms _) p q
      | sequence _ _ p q => exact .chain (forms _) p q
    · have recover := Application.recover flip evolve apply
      intro p q hp hq e
      exact (recover p hp).symm.trans ((congrArg unpack e).trans (recover q hq))

-- Give each symbol its first input x and, where binary, hold its other
-- input z fixed. Nullary symbols have constant outputs.
def Symbol.run (s : Symbol) (x z : Category) : Category :=
  Application.result (match s with
    | .form .construct => .yes
    | .form .refute => .no
    | .form .pile => .up x
    | .form .tick => .next x
    | .form .parallel => .both x z
    | .form .sequence => .chain x z
    | .polarity => .flip x
    | .evolution => .evolve x
    | .superposition => .apply x z)

def Distributes (s : Symbol) :=
  ∀ x y z, s.run (parallel x y) z = parallel (s.run x z) (s.run y z)

-- The other three symbols can each be pushed through ∥. For ⊙ the
-- two parallel actions receive the same input z. This is a law about
-- the nine symbols, not a claim about all composite transformations.
theorem exactlyFunctors (s : Symbol) :
    Distributes s ↔ s = .polarity ∨ s = .evolution ∨ s = .superposition := by
  constructor
  · intro h
    have e := h construct construct refute
    cases s with
    | polarity => exact .inl rfl
    | evolution => exact .inr (.inl rfl)
    | superposition => exact .inr (.inr rfl)
    | form f =>
      cases f with
      | parallel => exact Category.noConfusion (Category.parallel.inj e).2
      | construct | refute | pile | tick | sequence => exact Category.noConfusion e
  · rintro (rfl | rfl | rfl) x y z <;> rfl

/-! ### Agreement follows from the local equations

An implementation supplies operations on the six forms. Only its one-step
rules are checked. Induction then gives agreement on all finite inputs.
-/
structure Functors where
  polarity : Category → Category
  evolution : Category → Category
  superposition : Category → Category → Category

def native : Functors := ⟨dual, τ, act⟩

structure Rules (f : Functors) : Prop where
  flipYes : f.polarity construct = refute
  flipNo : f.polarity refute = construct
  flipUp : ∀ x, f.polarity (pile x) = pile (f.polarity x)
  flipStep : ∀ x, f.polarity (tick x) = tick (f.polarity x)
  flipBoth : ∀ x y, f.polarity (parallel x y) = parallel (f.polarity x) (f.polarity y)
  flipOrder : ∀ x y, f.polarity (sequence x y) = sequence (f.polarity y) (f.polarity x)
  nextYes : f.evolution construct = tick construct
  nextNo : f.evolution refute = tick refute
  nextUp : ∀ x, f.evolution (pile x) = pile (f.evolution x)
  nextStep : ∀ x, f.evolution (tick x) = tick (f.evolution x)
  nextBoth : ∀ x y, f.evolution (parallel x y) = parallel (f.evolution x) (f.evolution y)
  nextOrder : ∀ x y, f.evolution (sequence x y) = sequence (f.evolution x) (f.evolution y)
  applyYes : ∀ x, f.superposition construct x = x
  applyNo : ∀ x, f.superposition refute x = f.polarity x
  applyUp : ∀ r x, f.superposition (pile r) x = pile (f.superposition r x)
  applyStep : ∀ r x, f.superposition (tick r) x = tick (f.superposition r x)
  applyBoth : ∀ a b x, f.superposition (parallel a b) x =
    parallel (f.superposition a x) (f.superposition b x)
  applyOrder : ∀ a b x, f.superposition (sequence a b) x =
    f.superposition a (f.superposition b x)

theorem localRules : Rules native := by constructor <;> intros <;> rfl

variable {f : Functors}

theorem Rules.polarity (h : Rules f) (x) : f.polarity x = dual x := by
  induction x with
  | construct => exact h.flipYes
  | refute => exact h.flipNo
  | pile x a => exact (h.flipUp x).trans (congrArg pile a)
  | tick x a => exact (h.flipStep x).trans (congrArg tick a)
  | parallel x y a b => exact (h.flipBoth x y).trans (paired parallel a b)
  | sequence x y a b => exact (h.flipOrder x y).trans (paired sequence b a)

theorem Rules.evolution (h : Rules f) (x) : f.evolution x = τ x := by
  induction x with
  | construct => exact h.nextYes
  | refute => exact h.nextNo
  | pile x a => exact (h.nextUp x).trans (congrArg pile a)
  | tick x a => exact (h.nextStep x).trans (congrArg tick a)
  | parallel x y a b => exact (h.nextBoth x y).trans (paired parallel a b)
  | sequence x y a b => exact (h.nextOrder x y).trans (paired sequence a b)

theorem Rules.superposition (h : Rules f) (r x) : f.superposition r x = act r x := by
  induction r generalizing x with
  | construct => exact h.applyYes x
  | refute => exact (h.applyNo x).trans (h.polarity x)
  | pile r a => exact (h.applyUp r x).trans (congrArg pile (a x))
  | tick r a => exact (h.applyStep r x).trans (congrArg tick (a x))
  | parallel r s a b => exact (h.applyBoth r s x).trans (paired parallel (a x) (b x))
  | sequence r s a b =>
    exact (h.applyOrder r s x).trans ((a _).trans (congrArg (act r) (b x)))

def Agrees (f g : Functors) :=
  (∀ x, f.polarity x = g.polarity x) ∧ (∀ x, f.evolution x = g.evolution x) ∧
    ∀ r x, f.superposition r x = g.superposition r x

theorem agreeOnAll {g} (hf : Rules f) (hg : Rules g) : Agrees f g :=
  ⟨fun x => (hf.polarity x).trans (hg.polarity x).symm,
   fun x => (hf.evolution x).trans (hg.evolution x).symm,
   fun r x => (hf.superposition r x).trans (hg.superposition r x).symm⟩

end N

/-! ## Which operations can pass through a branch?

Allow every finite N expression on any number of unknown trees. Feed all
its inputs parallel pairs, or all sequences. If the result preserves both
branches, what can the expression have done to their children?

The proof tracks whether a sequence at the root came from an input.
A sequence used as an action executes, so it cannot supply that root.
-/
namespace N
open Category
variable {ι : Type} {u : Alphabet} {f : (ι → Category) → Category}

-- A tree made only from leaves and sequence acts by identity or polarity.
def Signs : Category → Prop
  | construct | refute => True
  | sequence x y => Signs x ∧ Signs y
  | pile _ | tick _ | parallel _ _ => False

theorem signsDual (x : Category) : Signs (dual x) ↔ Signs x := by
  induction x with
  | sequence a b h k => exact (and_congr k h).trans and_comm
  | _ => exact Iff.rfl

theorem signsAct {r x} (h : Signs (act r x)) : Signs r ∧ Signs x := by
  induction r generalizing x with
  | construct => exact ⟨trivial,h⟩
  | refute => exact ⟨trivial,(signsDual x).mp h⟩
  | sequence _ _ a b =>
    have ⟨l,t⟩ := a h
    have ⟨m,n⟩ := b t
    exact ⟨⟨l,m⟩,n⟩
  | _ => exact False.elim h

theorem signsAction {r} (h : Signs r) :
    (∀ x, act r x = x) ∨ (∀ x, act r x = dual x) := by
  induction r with
  | construct => exact .inl (fun _ => rfl)
  | refute => exact .inr (fun _ => rfl)
  | sequence a b l r =>
    rcases l h.1 with p|p <;> rcases r h.2 with q|q
    · left; intro x; exact (p _).trans (q x)
    · right; intro x; exact (p _).trans (q x)
    · right; intro x; exact (p _).trans (congrArg dual (q x))
    · left; intro x; exact (p _).trans ((congrArg dual (q x)).trans (involution x))
  | _ => exact False.elim h

theorem noSignsAfter (x) : ¬ Signs (τ x) := by
  induction x with
  | sequence _ _ l _ => exact fun h => l h.1
  | _ => exact id

-- A term evaluated on inputs outside Signs can produce only signs if
-- its value is actually independent of every input.
theorem Express.constantSigns (h : Express u f) {x : ι → Category}
    (hx : ∀ i, ¬ Signs (x i)) (s : Signs (f x)) : ∀ y, f y = f x := by
  induction h with
  | var i => exact False.elim (hx i s)
  | yes | no => exact fun _ => rfl
  | up | next | both => exact False.elim s
  | chain _ _ _ a b => exact fun y => paired sequence (a s.1 y) (b s.2 y)
  | flip _ _ a => exact fun y => congrArg dual (a ((signsDual _).mp s) y)
  | evolve => exact False.elim (noSignsAfter _ s)
  | apply _ _ _ a b =>
    obtain ⟨p,q⟩ := signsAct s
    exact fun y => paired act (a p y) (b q y)

def seqHead : Category → Prop
  | sequence _ _ => True
  | construct | refute | pile _ | tick _ | parallel _ _ => False

theorem seqDual (x) : seqHead (dual x) ↔ seqHead x := by cases x <;> exact Iff.rfl
theorem seqEvolve (x) : seqHead (τ x) ↔ seqHead x := by cases x <;> exact Iff.rfl

theorem seqAct {r x} (h : seqHead (act r x)) : Signs r ∧ seqHead x := by
  induction r generalizing x with
  | construct => exact ⟨trivial,h⟩
  | refute => exact ⟨trivial,(seqDual x).mp h⟩
  | sequence _ _ a b =>
    have ⟨l,t⟩ := a h
    have ⟨m,n⟩ := b t
    exact ⟨⟨l,m⟩,n⟩
  | _ => exact False.elim h

def Tracks (g : (ι → Category) → Category) : Prop :=
  ∃ i n, (∀ x, g x = advance n (x i)) ∨ (∀ x, g x = dual (advance n (x i)))

theorem Tracks.transfer {g : (ι → Category) → Category} (h : Tracks f)
    (e : ∀ x, g x = f x) : Tracks g := by
  obtain ⟨i,n,p|p⟩ := h
  · exact ⟨i,n,.inl (fun x => (e x).trans (p x))⟩
  · exact ⟨i,n,.inr (fun x => (e x).trans (p x))⟩

theorem Tracks.flip (h : Tracks f) : Tracks (fun x => dual (f x)) := by
  obtain ⟨i,n,p|p⟩ := h
  · exact ⟨i,n,.inr (fun x => congrArg dual (p x))⟩
  · exact ⟨i,n,.inl (fun x => (congrArg dual (p x)).trans (involution _))⟩

theorem Tracks.next (h : Tracks f) : Tracks (fun x => τ (f x)) := by
  obtain ⟨i,n,p|p⟩ := h
  · exact ⟨i,n+1,.inl (fun x => congrArg τ (p x))⟩
  · exact ⟨i,n+1,.inr (fun x => (congrArg τ (p x)).trans (dualCommutes _))⟩

theorem Express.tracks (e : Express u f) {x y : ι → Category}
    (hx : ∀ i, ¬ Signs (x i)) (p : seqHead (f x)) (q : ¬ seqHead (f y)) : Tracks f := by
  induction e with
  | var i => exact ⟨i,0,.inl (fun _ => rfl)⟩
  | yes | no | up | next | both => exact False.elim p
  | chain => exact False.elim (q trivial)
  | flip _ _ a => exact (a ((seqDual _).mp p) (fun h => q ((seqDual _).mpr h))).flip
  | evolve _ _ a => exact (a ((seqEvolve _).mp p) (fun h => q ((seqEvolve _).mpr h))).next
  | @apply a b _ ha _ _ ib =>
    obtain ⟨s,r⟩ := seqAct p
    have const := ha.constantSigns hx s
    have h := ib r (fun h => q (by
      change seqHead (act (a y) (b y))
      rw [const y]
      rcases signsAction s with n|n
      · rw [n]; exact h
      · rw [n]; exact (seqDual _).mpr h))
    rcases signsAction s with n|n
    · exact h.transfer (fun z => (congrArg (fun a => act a (b z)) (const z)).trans (n _))
    · exact h.flip.transfer (fun z => (congrArg (fun a => act a (b z)) (const z)).trans (n _))

-- All inputs vary together. Both laws test arbitrary, independent children.
def Preserves (g : (ι → Category) → Category) :=
  (∀ x y, g (fun i => parallel (x i) (y i)) = parallel (g x) (g y)) ∧
  (∀ x y, g (fun i => sequence (x i) (y i)) = sequence (g x) (g y))

def Reverses (g : (ι → Category) → Category) :=
  (∀ x y, g (fun i => parallel (x i) (y i)) = parallel (g x) (g y)) ∧
  (∀ x y, g (fun i => sequence (x i) (y i)) = sequence (g y) (g x))

theorem advancesBranches (i : ι) (n : Nat) :
    Preserves (fun x => advance n (x i)) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n h => exact ⟨fun x y => congrArg τ (h.1 x y),fun x y => congrArg τ (h.2 x y)⟩

theorem reversed : Reverses f ↔ Preserves (fun x => dual (f x)) := by
  constructor
  · exact fun h => ⟨fun x y => congrArg dual (h.1 x y), fun x y => congrArg dual (h.2 x y)⟩
  · intro h
    have cancel {a b} (p : dual a = dual b) : a = b :=
      (involution a).symm.trans ((congrArg dual p).trans (involution b))
    exact ⟨fun x y => cancel (h.1 x y),fun x y => cancel (h.2 x y)⟩

theorem orderedBranches (e : Express u f) :
    Preserves f ↔ ∃ i n, ∀ x, f x = advance n (x i) := by
  constructor
  · intro h
    let t := fun _ : ι => construct
    let p := fun _ : ι => parallel construct construct
    let s := fun _ : ι => sequence (parallel construct construct) construct
    have hs : seqHead (f s) := by unfold s; rw [h.2 p t]; exact trivial
    have hp : ¬ seqHead (f p) := by unfold p; rw [h.1 t t]; exact id
    obtain ⟨i,n,g|g⟩ := e.tracks (x := s) (y := p) (fun _ m => m.1) hs hp
    · exact ⟨i,n,g⟩
    · have z := h.2 p s
      have adv := (advancesBranches i n).2 p s
      dsimp only at adv
      rw [g, g p, g s, adv] at z
      have eq : f p = f s := (g p).trans ((sequence.inj z).1.symm.trans (g s).symm)
      exact False.elim (hp (eq.symm ▸ hs))
  · rintro ⟨i,n,g⟩
    constructor
    · intro x y; rw [g,g x,g y]; exact (advancesBranches i n).1 x y
    · intro x y; rw [g,g x,g y]; exact (advancesBranches i n).2 x y

theorem reversedBranches (e : Express (fun _ => true) f) :
    Reverses f ↔ ∃ i n, ∀ x, f x = dual (advance n (x i)) := by
  refine reversed.trans ((orderedBranches (Express.flip rfl e)).trans ?_)
  constructor
  · rintro ⟨i,n,g⟩
    exact ⟨i,n,fun x => (involution _).symm.trans (congrArg dual (g x))⟩
  · rintro ⟨i,n,g⟩
    exact ⟨i,n,fun x => (congrArg dual (g x)).trans (involution _)⟩

end N

/-! ### Characterizing the three operations

Branch laws distinguish the two unary operations. They also delimit what can
act on an input. Substitution below is a mathematical operation on trees.
It leaves a sequence intact. Superposition interprets it as composition.
-/
namespace N
open Category

def unary (g : Category → Category) (x : Unit → Category) := g (x ())
def Definable (g : Category → Category) := Express (fun _ => true) (unary g)
def Forward (g : Category → Category) := Definable g ∧ Preserves (unary g)
def Identity (g : Category → Category) := ∀ x, g x = x

-- Irreducibility under composition makes no reference to ticks or height.
def Indivisible (g : Category → Category) :=
  ¬ Identity g ∧ ∀ a b, Forward a → Forward b → (∀ x, g x = a (b x)) →
    Identity a ∨ Identity b

variable {g : Category → Category}

theorem forwardPowers (h : Definable g) :
    Preserves (unary g) ↔ ∃ n, ∀ x, g x = advance n x := by
  constructor
  · intro p
    obtain ⟨_,n,e⟩ := (orderedBranches h).mp p
    exact ⟨n,fun x => e (fun _ => x)⟩
  · rintro ⟨n,e⟩
    exact (orderedBranches h).mpr ⟨(),n,fun x => e (x ())⟩

theorem forwardAdvance (n : Nat) : Forward (advance n) := by
  have h : Definable (advance n) := by
    induction n with
    | zero => exact .var ()
    | succ n ih => exact .evolve rfl ih
  exact ⟨h,(forwardPowers h).mpr ⟨n,fun _ => rfl⟩⟩

-- Among all finite branch-preserving expressions, τ alone is a single step.
theorem fundamentalEvolution (h : Definable g) :
    (Preserves (unary g) ∧ Indivisible g) ↔ ∀ x, g x = τ x := by
  constructor
  · rintro ⟨p,ne,atom⟩
    obtain ⟨n,e⟩ := (forwardPowers h).mp p
    cases n with
    | zero => exact False.elim (ne e)
    | succ n =>
      rcases atom τ (advance n) (forwardAdvance 1) (forwardAdvance n) e with a|b
      · exact False.elim (noFixedPoint _ (a construct))
      · exact fun x => (e x).trans (congrArg τ (b x))
  · intro e
    refine ⟨(forwardPowers h).mpr ⟨1,e⟩,fun id => noFixedPoint _ ((e construct).symm.trans (id _)),?_⟩
    intro a b ha hb eq
    obtain ⟨m,p⟩ := (forwardPowers ha.1).mp ha.2
    obtain ⟨n,q⟩ := (forwardPowers hb.1).mp hb.2
    have size := congrArg height ((e construct).symm.trans (eq construct))
    rw [p,q,elapsed,elapsed] at size
    change 1 = 0 + n + m at size
    cases m with
    | zero => exact .inl p
    | succ m =>
      cases n with
      | zero => exact .inr q
      | succ n =>
        have z := Nat.succ.inj size
        change 0 = 0 + n.succ + m at z
        rw [Nat.zero_add,Nat.succ_add] at z
        exact Nat.noConfusion z

theorem advanceDual (n : Nat) (x) : advance n (dual x) = dual (advance n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg τ ih).trans (dualCommutes _)

theorem fundamentalPolarity (h : Definable g) :
    (Reverses (unary g) ∧ (∀ x, g (g x) = x)) ↔ ∀ x, g x = dual x := by
  constructor
  · rintro ⟨rev,inv⟩
    obtain ⟨_,n,e⟩ := (reversedBranches h).mp rev
    have eq (x) : g x = dual (advance n x) := e (fun _ => x)
    have t := inv construct
    rw [eq,eq,advanceDual,involution] at t
    cases n with
    | zero => exact eq
    | succ n =>
      have size := congrArg height t
      rw [elapsed] at size
      exact Nat.noConfusion size
  · intro e
    refine ⟨(reversedBranches h).mpr ⟨(),0,fun x => e (x ())⟩,?_⟩
    intro x
    rw [e,e,involution]

-- Graft b into every positive leaf, and its dual into every negative one.
def graft : Category → Category → Category
  | construct, b => b
  | refute, b => dual b
  | pile x, b => pile (graft x b)
  | tick x, b => tick (graft x b)
  | parallel x y, b => parallel (graft x b) (graft y b)
  | sequence x y, b => sequence (graft x b) (graft y b)

theorem graftDual (a b) : graft (dual a) b = dual (graft a b) := by
  induction a with
  | construct => rfl
  | refute => exact (involution _).symm
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence r l

theorem graftAssoc (a b c) : graft (graft a b) c = graft a (graft b c) := by
  induction a with
  | construct => rfl
  | refute => exact graftDual b c
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

theorem graftPlain {a} (h : Plain a) (x) : graft a x = act a x := by
  induction a with
  | construct | refute => rfl
  | pile _ p => exact congrArg pile (p h)
  | tick _ p => exact congrArg tick (p h)
  | parallel _ _ p q => exact paired parallel (p h.1) (q h.2)
  | sequence _ _ _ _ => exact False.elim h

-- Right substitution at all leaves is evolution when b is a single tick.
theorem graftStep (a) : graft a (tick construct) = τ a := by
  induction a with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

-- A superposition first executes the operator on ⊤, then grafts its input.
theorem superposition (r x) : act r x = graft (act r construct) x :=
  (plainCompose r (x := construct) trivial x).symm.trans
    (graftPlain (plainAction r (x := construct) trivial) x).symm

-- This criterion ranges over all functions, including those outside N syntax.
theorem nativeActions (g : Category → Category) :
    (∃ r, ∀ x, act r x = g x) ↔
    Plain (g construct) ∧ ∀ x b, g (graft x b) = graft (g x) b := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨h construct ▸ plainAction r (x := construct) trivial,?_⟩
    intro x b
    rw [← h, ← h x, superposition r (graft x b), superposition r x, graftAssoc]
  · rintro ⟨p,h⟩
    exact ⟨g construct,fun x => (graftPlain p x).symm.trans (h construct x).symm⟩


theorem graftUnit (x) : graft x construct = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

theorem graftAdvance (x n) : graft x (advance n construct) = advance n x := by
  induction n with
  | zero => exact graftUnit _
  | succ n h =>
    change graft x (τ (advance n construct)) = τ (advance n x)
    rw [← graftStep, ← graftAssoc, h, graftStep]

-- Use pointwise agreement. A different spelling of an expression counts.
def Writable (F : Category → Category) := ∃ g, Definable g ∧ ∀ x, g x = F x

-- Without a syntactic restriction, every transformation commuting with
-- all actions and preserving both branches is right grafting by g ⊤.
theorem uniformChanges (g : Category → Category) :
    (Preserves (unary g) ∧ ∀ r x, g (act r x) = act r (g x)) ↔
      ∀ x, g x = graft x (g construct) := by
  constructor
  · rintro ⟨p,h⟩ x
    induction x with
    | construct => rfl
    | refute => exact h refute construct
    | pile x a => exact (h (pile construct) x).trans (congrArg pile a)
    | tick x a => exact (h (tick construct) x).trans (congrArg tick a)
    | parallel x y a b =>
      exact (p.1 (fun _ => x) (fun _ => y)).trans (paired parallel a b)
    | sequence x y a b =>
      exact (p.2 (fun _ => x) (fun _ => y)).trans (paired sequence a b)
  · intro h
    constructor
    · constructor <;> intro x y <;> unfold unary
      · exact (h _).trans (paired parallel (h _).symm (h _).symm)
      · exact (h _).trans (paired sequence (h _).symm (h _).symm)
    · intro r x
      have a := ((nativeActions (act r)).mp ⟨r,fun _ => rfl⟩).2 x (g construct)
      exact (h _).trans (a.symm.trans (congrArg (act r) (h x).symm))

-- Right grafting always respects both branch laws. The exact limit of
-- today's syntax is the substitutions generated by the one forward step.
theorem writableGraft (b) :
    Writable (fun x => graft x b) ↔ ∃ n, b = advance n construct := by
  constructor
  · rintro ⟨g,h,e⟩
    have branches : Preserves (unary g) := by
      constructor <;> intro x y <;> unfold unary <;> rw [e,e,e] <;> rfl
    obtain ⟨n,p⟩ := (forwardPowers h).mp branches
    exact ⟨n,(e construct).symm.trans (p construct)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨advance n,(forwardAdvance n).1,fun x => (graftAdvance x n).symm⟩

-- Exchanging signs while retaining the order of every sequence is an
-- involution of trees. It cannot be expressed on an unknown tree in N.
theorem signChangeTwice (x) : graft (graft x refute) refute = x :=
  (graftAssoc x refute refute).trans (graftUnit x)

theorem signChangeOutside : ¬ Writable (fun x => graft x refute) := by
  intro h
  obtain ⟨n,eq⟩ := (writableGraft refute).mp h
  have z := congrArg height eq
  rw [elapsed,show height construct = 0 from rfl,Nat.zero_add] at z
  change 0 = n at z
  cases z
  exact Category.noConfusion eq

end N

/-! ### Which alphabets can write every closed tree?

We distinguish expressing every closed value, expressing operations on
unknown trees and recovering the unique structure of an unfolded tree.
-/
namespace N.Vocabulary
open Category

def Ground (u : Alphabet) := ∀ a, Express u (fun _ : Empty → Category => a)

-- One test tree contains all three compulsory forms, both leaf signs,
-- and a tick outside a pile. Its unfolded tree has seven nodes.
def probe := tick (pile (parallel construct (sequence construct refute)))
def Writes (u : Alphabet) := Express u (fun _ : Empty → Category => probe)

-- Without → and τ, no tick occurs anywhere. Without → and ⊙,
-- τ can introduce a tick at a leaf, but never immediately above a pile.
def Unticked : Category → Prop
  | construct | refute => True
  | tick _ => False
  | pile x => Unticked x
  | parallel a b | sequence a b => Unticked a ∧ Unticked b

theorem Unticked.flip {x} (h : Unticked x) : Unticked (dual x) := by
  induction x with
  | construct | refute | tick _ => exact h
  | pile _ p => exact p h
  | parallel _ _ p q => exact ⟨p h.1,q h.2⟩
  | sequence _ _ p q => exact ⟨q h.2,p h.1⟩

theorem Unticked.apply {x y} (h : Unticked x) (k : Unticked y) : Unticked (act x y) := by
  induction x generalizing y with
  | construct => exact k
  | refute => exact k.flip
  | tick _ => exact h
  | pile _ p => exact p h k
  | parallel _ _ p q => exact ⟨p h.1 k,q h.2 k⟩
  | sequence _ _ p q => exact p h.1 (q h.2 k)

def Free : Category → Prop
  | tick y => startsPile y = false
  | construct | refute | pile _ | parallel _ _ | sequence _ _ => True

variable {u : Alphabet}

theorem tickSource (h : Writes u) :
    u (.form .tick) = true ∨ u .evolution = true ∧ u .superposition = true := by
  by_cases t : u (.form .tick) = true
  · exact .inl t
  right
  constructor
  · by_cases e : u .evolution = true
    · exact e
    exact False.elim (h.preserves (fun x _ => Unticked x)
      (fun _ => trivial) (fun _ => trivial) (fun _ p => p) (fun k => (t k).elim)
      (fun _ p q => ⟨p,q⟩) (fun _ p q => ⟨p,q⟩)
      (fun _ p => p.flip) (fun k => (e k).elim) (fun _ p q => p.apply q)
      (x := Empty.elim) (y := Empty.elim) (fun i => nomatch i))
  · by_cases a : u .superposition = true
    · exact a
    have d : ∀ x, Free x → Free (dual x) := by
      intro x; cases x with
      | tick y => cases y <;> exact id
      | _ => exact id
    have v : ∀ x, Free x → Free (τ x) := by
      intro x; cases x with
      | tick y => cases y <;> exact id
      | construct | refute => exact fun _ => rfl
      | _ => exact id
    exact Bool.noConfusion (show true = false from h.preserves (fun x _ => Free x)
      (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) (fun k => (t k).elim)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ => d _) (fun _ => v _) (fun k => (a k).elim)
      (x := Empty.elim) (y := Empty.elim) (fun i => nomatch i))

def Core (u : Alphabet) :=
  u (.form .pile) = true ∧ u (.form .parallel) = true ∧ u (.form .sequence) = true

def Enough (u : Alphabet) :=
    Core u ∧ (u (.form .construct) = true ∨ u (.form .refute) = true) ∧
    (u (.form .refute) = true ∨ u .polarity = true) ∧
    (u (.form .construct) = true ∨ u .polarity = true ∨ u .superposition = true) ∧
    (u (.form .tick) = true ∨ u .evolution = true ∧ u .superposition = true)

theorem allOfEnough (q : Enough u) : Ground u := by
  obtain ⟨⟨up,both,seq⟩,seed,neg,pos,t⟩ := q
  intro x
  have n : Express u (fun _ : Empty → Category => refute) :=
    neg.elim Express.no (fun f => seed.elim (fun c => .flip f (.yes c)) Express.no)
  have p : Express u (fun _ : Empty → Category => construct) :=
    pos.elim Express.yes (fun k => k.elim (fun f => .flip f n) (fun a => .apply a n n))
  induction x with
  | construct => exact p
  | refute => exact n
  | pile _ h => exact .up up h
  | tick _ h => exact t.elim (fun k => .next k h) (fun k => .apply k.2 (.evolve k.1 p) h)
  | parallel _ _ h k => exact .both both h k
  | sequence _ _ h k => exact .chain seq h k

theorem probeIff (u : Alphabet) : Writes u ↔ Enough u := by
  constructor
  · intro h
    have a := support h.ground
    refine ⟨⟨a.1,a.2.1,a.2.2.2.1⟩,a.2.2.1,?_,?_,tickSource h⟩
    · by_cases n : u (.form .refute) = true
      · exact .inl n
      by_cases d : u .polarity = true
      · exact .inr d
      exact False.elim (h.preserves (fun x _ => OnlyTop x)
        (fun _ => trivial) (fun k => (n k).elim) (fun _ p => p) (fun _ p => p)
        (fun _ p q => ⟨p,q⟩) (fun _ p q => ⟨p,q⟩)
        (fun k => (d k).elim) (fun _ p => p.evolve) (fun _ p q => p.apply q)
        (x := Empty.elim) (y := Empty.elim) (fun i => nomatch i)).2.2
    · by_cases y : u (.form .construct) = true
      · exact .inl y
      by_cases d : u .polarity = true
      · exact .inr (.inl d)
      by_cases z : u .superposition = true
      · exact .inr (.inr z)
      exact False.elim (h.preserves (fun x _ => OnlyTop (dual x))
        (fun k => (y k).elim) (fun _ => trivial) (fun _ p => p) (fun _ p => p)
        (fun _ p q => ⟨p,q⟩) (fun _ p q => ⟨q,p⟩)
        (fun k => (d k).elim) (fun _ p => by rw [← dualCommutes]; exact p.evolve)
        (fun k => (z k).elim)
        (x := Empty.elim) (y := Empty.elim) (fun i => nomatch i)).1
  · intro q
    exact allOfEnough q probe

theorem groundIff (u : Alphabet) : Ground u ↔ Enough u :=
  ⟨fun h => (probeIff _).mp (h probe), allOfEnough⟩

-- ↑, ∥ and ∘ are mandatory in every successful alphabet. The
-- remaining six choices enumerate all candidates exactly once.
structure Mask where
  yes : Bool
  no : Bool
  tick : Bool
  flip : Bool
  evolve : Bool
  apply : Bool
  deriving DecidableEq

def read (u : Alphabet) : Mask :=
  ⟨u (.form .construct),u (.form .refute),u (.form .tick),u .polarity,u .evolution,u .superposition⟩

def Mask.alphabet (m : Mask) : Alphabet
  | .form .construct => m.yes
  | .form .refute => m.no
  | .form .tick => m.tick
  | .form .pile | .form .parallel | .form .sequence => true
  | .polarity => m.flip
  | .evolution => m.evolve
  | .superposition => m.apply

theorem present (h : Core u) (s : Symbol) : (read u).alphabet s = u s := by
  cases s with
  | form f => cases f <;> first | rfl | exact h.1.symm | exact h.2.1.symm | exact h.2.2.symm
  | _ => rfl

theorem reparse (m : Mask) : Core m.alphabet ∧ read m.alphabet = m :=
  ⟨⟨rfl,rfl,rfl⟩,rfl⟩

abbrev Closed (m : Mask) : Prop :=
  (m.yes ∨ m.no) ∧ (m.no ∨ m.flip) ∧ (m.yes ∨ m.flip ∨ m.apply) ∧ (m.tick ∨ m.evolve ∧ m.apply)
abbrev Uniform (m : Mask) : Prop :=
  (m.no ∨ m.yes ∧ m.flip) ∧ m.evolve ∧ m.apply
abbrev Structural (m : Mask) : Prop :=
  m.yes ∧ m.no ∧ m.tick ∧ ¬ m.flip ∧ ¬ m.evolve ∧ ¬ m.apply

def Classifies (P : Alphabet → Prop) (test : Mask → Prop) :=
  ∀ u, P u ↔ Core u ∧ test (read u)

theorem closed : Classifies Ground Closed := groundIff
theorem uniform : Classifies Spans Uniform := by
  intro u
  refine (uniformBasis u).trans ?_
  exact ⟨fun ⟨l,p,b,s,e,a⟩ => ⟨⟨p,b,s⟩,l,e,a⟩, fun ⟨⟨p,b,s⟩,l,e,a⟩ => ⟨l,p,b,s,e,a⟩⟩

theorem structural : Classifies UniqueDecomposition Structural := by
  intro u
  refine (structuralBasis u).trans ?_
  have b : ∀ x : Bool, x = false ↔ ¬ x = true := by decide
  constructor
  · rintro ⟨f,p,e,a⟩
    exact ⟨⟨f _,f _,f _⟩,f _,f _,f _,(b _).mp p,(b _).mp e,(b _).mp a⟩
  · rintro ⟨⟨p,r,s⟩,y,n,t,f,e,a⟩
    exact ⟨fun k => by cases k <;> assumption,(b _).mpr f,(b _).mpr e,(b _).mpr a⟩

abbrev Sub (m n : Mask) : Prop :=
  (m.yes → n.yes) ∧ (m.no → n.no) ∧ (m.tick → n.tick) ∧
  (m.flip → n.flip) ∧ (m.evolve → n.evolve) ∧ (m.apply → n.apply)

def Included (u v : Alphabet) := ∀ s, u s = true → v s = true

theorem subIff {v : Alphabet} (h : Core v) : Included u v ↔ Sub (read u) (read v) := by
  constructor
  · exact fun f => ⟨f _,f _,f _,f _,f _,f _⟩
  · rintro ⟨y,n,t,f,e,a⟩ s
    cases s with
    | form k => cases k <;> first | exact y | exact n | exact t | exact fun _ => h.1
                                  | exact fun _ => h.2.1 | exact fun _ => h.2.2
    | _ => first | exact f | exact e | exact a

def Irredundant (P : Alphabet → Prop) (u : Alphabet) :=
  P u ∧ ∀ v, P v → Included v u → Included u v

abbrev Minimal (test : Mask → Prop) (m : Mask) :=
  test m ∧ ∀ n, test n → Sub n m → Sub m n

theorem irredundant {P test} (h : Classifies P test) :
    Classifies (Irredundant P) (Minimal test) := by
  intro u
  constructor
  · rintro ⟨p,k⟩
    obtain ⟨c,m⟩ := (h _).mp p
    refine ⟨c,m,fun n q le => (subIff (reparse n).1).mp ?_⟩
    exact k n.alphabet ((h _).mpr ⟨(reparse n).1,q⟩) ((subIff c).mpr le)
  · rintro ⟨c,m,k⟩
    refine ⟨(h _).mpr ⟨c,m⟩,fun v q le => ?_⟩
    obtain ⟨d,n⟩ := (h _).mp q
    exact (subIff d).mpr (k _ n ((subIff c).mp le))

def size (m : Mask) :=
  3 + m.yes.toNat + m.no.toNat + m.tick.toNat + m.flip.toNat + m.evolve.toNat + m.apply.toNat

-- Test all six choices with the kernel's decision procedure.
local instance {P : Mask → Prop} [DecidablePred P] : Decidable (∀ v, P v) :=
  decidable_of_iff (∀ a b c d e f, P ⟨a,b,c,d,e,f⟩)
    ⟨fun h ⟨a,b,c,d,e,f⟩ => h a b c d e f, fun h a b c d e f => h ⟨a,b,c,d,e,f⟩⟩

def six : Mask := ⟨false,true,false,false,true,true⟩
def seven : Mask := ⟨true,false,false,true,true,true⟩

theorem minimalUniform : ∀ m, Minimal Uniform m ↔ m = six ∨ m = seven := by decide
theorem minimalClosed : ∀ m, Minimal Closed m ↔ m = six ∨ m = seven ∨
    m = ⟨true,true,true,false,false,false⟩ ∨ m = ⟨true,false,true,true,false,false⟩ ∨
    m = ⟨false,true,true,true,false,false⟩ ∨ m = ⟨false,true,true,false,false,true⟩ := by decide

theorem sizes : ∀ m, (Closed m → 6 ≤ size m) ∧
    ((Uniform m ∧ size m = 6) ↔ m = six) ∧
    (Structural m ↔ m = ⟨true,true,true,false,false,false⟩) ∧
    ¬ (Structural m ∧ Uniform m) := by decide

def sumBits (f : Bool → Nat) := f false + f true

def count (test : Mask → Prop) [DecidablePred test] :=
  sumBits fun c => sumBits fun n => sumBits fun t =>
  sumBits fun f => sumBits fun e => sumBits fun a =>
    if test ⟨c,n,t,f,e,a⟩ then 1 else 0

theorem census :
    count Closed = 23 ∧ count Uniform = 10 ∧ count Structural = 1 ∧
    count (Minimal Closed) = 6 ∧ count (Minimal Uniform) = 2 ∧
    count (fun m => Closed m ∧ size m = 6) = 5 ∧
    count (fun m => Uniform m ∧ size m = 6) = 1 := by decide

-- Removing → from a closed-complete alphabet forces τ and ⊙. These
-- also recover all operations on unknown inputs, regardless of size.
theorem withoutTick (u : Alphabet) (t : u (.form .tick) = false) : Ground u ↔ Spans u := by
  have same : ∀ m, m.tick = false → (Closed m ↔ Uniform m) := by decide
  exact (closed u).trans ((and_congr_right fun _ => same (read u) t).trans (uniform u).symm)

theorem uniformMinimalIff (u : Alphabet) :
    Irredundant Spans u ↔ Core u ∧ (read u = six ∨ read u = seven) :=
  (irredundant uniform u).trans (and_congr_right fun _ => minimalUniform _)

theorem noCommonAlphabet (u : Alphabet) (h : UniqueDecomposition u) : ¬ Spans u :=
  fun g => (sizes (read u)).2.2.2 ⟨((structural u).mp h).2, ((uniform u).mp g).2⟩

-- An exact test for uniform expressiveness using only closed trees.
def eraseTick (u : Alphabet) : Alphabet
  | .form .tick => false
  | .form .construct => u (.form .construct)
  | .form .refute => u (.form .refute)
  | .form .pile => u (.form .pile)
  | .form .parallel => u (.form .parallel)
  | .form .sequence => u (.form .sequence)
  | .polarity => u .polarity
  | .evolution => u .evolution
  | .superposition => u .superposition

theorem closedTest (u : Alphabet) : Spans u ↔ Ground (eraseTick u) :=
  (uniformBasis u).trans ((uniformBasis (eraseTick u)).symm.trans
    (withoutTick (eraseTick u) rfl).symm)

theorem groundTest (u : Alphabet) : Ground u ↔ Writes u :=
  (groundIff u).trans (probeIff u).symm

theorem uniformTest (u : Alphabet) : Spans u ↔ Writes (eraseTick u) :=
  (closedTest u).trans (groundTest _)

-- A single test for all closed trees must contain ↑, →, ∥ and ∘.
-- The two unary and two binary forms require six outgoing edges.
structure Trace where
  up : Bool
  next : Bool
  pair : Bool
  seq : Bool

local instance {P : Trace → Prop} [DecidablePred P] : Decidable (∀ v, P v) :=
  decidable_of_iff (∀ a b c d, P ⟨a,b,c,d⟩)
    ⟨fun h ⟨a,b,c,d⟩ => h a b c d, fun h a b c d => h ⟨a,b,c,d⟩⟩

def Trace.arity (m : Trace) := m.up.toNat + m.next.toNat + 2*m.pair.toNat + 2*m.seq.toNat

def Trace.under (m n : Trace) :=
  (m.up → n.up) ∧ (m.next → n.next) ∧ (m.pair → n.pair) ∧ (m.seq → n.seq)

def Trace.both (m n : Trace) : Trace :=
  ⟨m.up || n.up, m.next || n.next, true, m.seq || n.seq⟩

def Trace.chain (m n : Trace) : Trace :=
  ⟨m.up || n.up, m.next || n.next, m.pair || n.pair, true⟩

def trace : Category → Trace
  | construct | refute => ⟨false,false,false,false⟩
  | pile x => {trace x with up := true}
  | tick x => {trace x with next := true}
  | parallel x y => (trace x).both (trace y)
  | sequence x y => (trace x).chain (trace y)

def edges : Category → Nat
  | construct | refute => 0
  | pile x | tick x => edges x + 1
  | parallel x y | sequence x y => edges x + edges y + 2

theorem edgeBound (x : Category) : (trace x).arity ≤ edges x := by
  have p : ∀ m : Trace, ({m with up := true} : Trace).arity ≤ m.arity + 1 := by decide
  have t : ∀ m : Trace, ({m with next := true} : Trace).arity ≤ m.arity + 1 := by decide
  have r : ∀ m n : Trace, (m.both n).arity ≤ m.arity + n.arity + 2 := by decide
  have s : ∀ m n : Trace, (m.chain n).arity ≤ m.arity + n.arity + 2 := by decide
  induction x with
  | construct | refute => exact Nat.le_refl _
  | pile _ h => exact Nat.le_trans (p _) (Nat.succ_le_succ h)
  | tick _ h => exact Nat.le_trans (t _) (Nat.succ_le_succ h)
  | parallel _ _ h k => exact Nat.le_trans (r _ _) (Nat.add_le_add_right (Nat.add_le_add h k) 2)
  | sequence _ _ h k => exact Nat.le_trans (s _ _) (Nat.add_le_add_right (Nat.add_le_add h k) 2)

def Trace.alphabet (m : Trace) : Alphabet
  | .form .construct | .form .refute => true
  | .form .tick => m.next
  | .form .pile => m.up
  | .form .parallel => m.pair
  | .form .sequence => m.seq
  | .polarity | .evolution | .superposition => false

theorem writeTrace (x : Category) (m : Trace) (h : (trace x).under m) :
    Express m.alphabet (fun _ : Empty → Category => x) := by
  have l : ∀ a b c : Bool, ((a || b) → c) → a → c := by decide
  have r : ∀ a b c : Bool, ((a || b) → c) → b → c := by decide
  induction x with
  | construct => exact .yes rfl
  | refute => exact .no rfl
  | pile _ p => exact .up (h.1 rfl) (p ⟨fun _ => h.1 rfl,h.2⟩)
  | tick _ p => exact .next (h.2.1 rfl) (p ⟨h.1,fun _ => h.2.1 rfl,h.2.2⟩)
  | parallel _ _ p q =>
    exact .both (h.2.2.1 rfl)
      (p ⟨l _ _ _ h.1,l _ _ _ h.2.1,fun _ => h.2.2.1 rfl,l _ _ _ h.2.2.2⟩)
      (q ⟨r _ _ _ h.1,r _ _ _ h.2.1,fun _ => h.2.2.1 rfl,r _ _ _ h.2.2.2⟩)
  | sequence _ _ p q =>
    exact .chain (h.2.2.2 rfl)
      (p ⟨l _ _ _ h.1,l _ _ _ h.2.1,l _ _ _ h.2.2.1,fun _ => h.2.2.2 rfl⟩)
      (q ⟨r _ _ _ h.1,r _ _ _ h.2.1,r _ _ _ h.2.2.1,fun _ => h.2.2.2 rfl⟩)

theorem shortest (x : Category)
    (test : ∀ u, Express u (fun _ : Empty → Category => x) → Ground u) :
    edges probe + 1 ≤ edges x + 1 := by
  have p := (groundIff _).mp (test _ (writeTrace x (trace x) ⟨id,id,id,id⟩))
  have t : (trace x).next = true := p.2.2.2.2.elim id (fun a => Bool.noConfusion a.1)
  have d : (trace x).arity = 6 := by
    unfold Trace.arity
    rw [show (trace x).up = true from p.1.1,t,show (trace x).pair = true from p.1.2.1,
      show (trace x).seq = true from p.1.2.2]
    rfl
  exact Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq d.symm) (edgeBound x))

-- Write a direct tick using τ and ⊙ only where a tick actually occurs.
def Trace.derived (m : Trace) : Alphabet
  | .evolution | .superposition => m.next
  | .polarity => false
  | .form k => m.alphabet (.form k)

theorem Trace.translate (m : Trace) {f : (Empty → Category) → Category}
    (h : Express m.alphabet f) : Express (eraseTick m.derived) f := by
  induction h with
  | var i => nomatch i
  | yes _ => exact .yes rfl
  | no _ => exact .no rfl
  | up a _ h => exact .up a h
  | next a _ h => exact .apply a (.evolve a (.yes rfl)) h
  | both a _ _ h k => exact .both a h k
  | chain a _ _ h k => exact .chain a h k
  | flip a _ _ | evolve a _ _ | apply a _ _ _ _ => exact Bool.noConfusion a

theorem shortestUniform (x : Category)
    (test : ∀ u, Express (eraseTick u) (fun _ : Empty → Category => x) → Spans u) :
    edges probe + 1 ≤ edges x + 1 := by
  have p := (uniformBasis _).mp (test _ ((trace x).translate (writeTrace x _ ⟨id,id,id,id⟩)))
  have d : (trace x).arity = 6 := by
    unfold Trace.arity
    rw [show (trace x).up = true from p.2.1,show (trace x).next = true from p.2.2.2.2.1,
      show (trace x).pair = true from p.2.2.1,show (trace x).seq = true from p.2.2.2.1]
    rfl
  exact Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq d.symm) (edgeBound x))

end N.Vocabulary

/-! ### Which forms can be recovered from interaction?

A tick at the root and evolution at the leaves are the left and right
substitutions by the same tree. Test a structural head by asking whether
*any* tree with that head can serve as a definable right substitution.
No representation of the tree as a string is needed.
-/
namespace N.Vocabulary
open Category

theorem twoSides (x : Category) :
    graft (tick construct) x = tick x ∧ graft x (tick construct) = τ x :=
  ⟨rfl, graftStep x⟩

def RightHead (k : Form) : Prop :=
  ∃ b, (unpack b).symbol = .form k ∧ Writable (fun x => graft x b)

theorem rightHead (k : Form) : RightHead k ↔ k = .construct ∨ k = .tick := by
  constructor
  · rintro ⟨b,head,w⟩
    obtain ⟨n,rfl⟩ := (writableGraft b).mp w
    have p (i : Nat) : advance i construct = construct ∨
        ∃ a, advance i construct = tick a := by
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        right
        change ∃ a, τ (advance i construct) = tick a
        rcases ih with h | ⟨a,h⟩
        · rw [h]; exact ⟨_,rfl⟩
        · rw [h]; exact ⟨_,rfl⟩
    rcases p n with e | ⟨a,e⟩ <;> rw [e] at head
    · exact .inl (Symbol.form.inj head.symm)
    · exact .inr (Symbol.form.inj head.symm)
  · rintro (rfl|rfl)
    · exact ⟨construct,rfl,(writableGraft _).mpr ⟨0,rfl⟩⟩
    · exact ⟨tick construct,rfl,(writableGraft _).mpr ⟨1,rfl⟩⟩

-- The complement among the six forms is exactly the shared part of
-- the two bases. Quantify over all shortest uniformly expressive menus.
theorem sharedForms {u v : Alphabet} (hu : UniqueDecomposition u)
    (hv : Spans v) (short : size (read v) = 6) (k : Form) :
    (u (.form k) = true ∧ v (.form k) = true) ↔ ¬ RightHead k := by
  have core := (uniform v).mp hv
  have eq := (sizes _).2.1.mp ⟨core.2,short⟩
  have form := ((structuralBasis u).mp hu).1 k
  rw [← present core.1, eq]
  refine Iff.trans ?_ (not_congr (rightHead k)).symm
  constructor
  · rintro ⟨_,h⟩ (rfl|rfl) <;> exact Bool.noConfusion h
  · intro h
    refine ⟨form,?_⟩
    cases k <;> first | rfl | exact (h (.inl rfl)).elim | exact (h (.inr rfl)).elim

-- Every closed-complete menu contains ↑, ∥, ∘. A swap changes exactly
-- two of the remaining flags. Size stays six at both ends of a swap.
def changes (m n : Mask) :=
  (m.yes != n.yes).toNat + (m.no != n.no).toNat + (m.tick != n.tick).toNat +
  (m.flip != n.flip).toNat + (m.evolve != n.evolve).toNat + (m.apply != n.apply).toNat

def forms : Mask := ⟨true,true,true,false,false,false⟩
def middle : Mask := ⟨false,true,true,false,false,true⟩

-- The shortest exchange that never loses a closed tree has to replace
-- ⊤ by ⊙ first. Only then may → be replaced by τ.
theorem exchange (m : Mask) :
    (Closed m ∧ size m = 6 ∧ changes forms m = 2 ∧ changes m six = 2) ↔ m = middle := by
  rcases m with ⟨a,b,c,d,e,f⟩
  revert a b c d e f
  decide

-- With a fork, no map can preserve parallel while exchanging both ends.
-- In particular this rules out extensions of the chain mirror that do so.
theorem noParallelMirror (f : Category → Category)
    (keepPair : ∀ x y, f (parallel x y) = parallel (f x) (f y)) :
    ¬ ∀ x, f (τ x) = tick (f x) := by
  intro e
  have h := e (parallel construct construct)
  change f (parallel _ _) = tick _ at h
  rw [keepPair] at h
  exact Category.noConfusion h

-- The full action cannot be reversed even if we give up preservation
-- of parallel. ⊤ is a left unit. A reversal onto all trees would make
-- its image a right unit, distinguishing two identical actions.
theorem noActionMirror (f : Category → Category) (onto : ∀ y, ∃ x, f x = y) :
    ¬ ∀ a b, f (act a b) = act (f b) (f a) := by
  intro anti
  have unit (y) : act y (f construct) = y := by
    obtain ⟨x,rfl⟩ := onto y
    exact (anti construct x).symm
  have e := agree (f construct)
  rw [unit,unit] at e
  exact Category.noConfusion e

-- A distinct obstruction applies to structural substitution itself.
-- The right input can lose the leaf sign when it is self-dual.
theorem graftCancel (a : Category) {x y} (e : graft a x = graft a y) : x = y := by
  induction a with
  | construct => exact e
  | refute => exact (involution x).symm.trans ((congrArg dual e).trans (involution y))
  | pile _ h => exact h (pile.inj e)
  | tick _ h => exact h (tick.inj e)
  | parallel _ _ h _ => exact h (parallel.inj e).1
  | sequence _ _ h _ => exact h (sequence.inj e).1

theorem noGraftMirror (f : Category → Category) (inj : ∀ x y, f x = f y → x = y) :
    ¬ ∀ a b, f (graft a b) = graft (f b) (f a) := by
  intro anti
  let s := sequence construct refute
  have e : graft (f s) (f construct) = graft (f s) (f refute) :=
    (anti construct s).symm.trans (anti refute s)
  exact Category.noConfusion (inj _ _ (graftCancel _ e))

end N.Vocabulary

/-! ### Does changing the vocabulary lower the minimum?

Each new symbol may denote an arbitrary N expression. A closed tree
is built from those symbols alone. Pile, parallel and tick each require
a separate source. Even with all three absent, two distinguishable
leaves and arbitrarily nested sequences still require three symbols.
Both original bases attain this bound.
-/
namespace N.Macros
open Category

-- A menu may use any N expression as a single operation, including
-- constants, repeated or unused inputs and nested superpositions.
structure Menu (σ : Type) where
  arity : σ → Type
  run : (s : σ) → (arity s → Category) → Category
  term : ∀ s, Express (fun _ => true) (run s)

inductive Mint {σ : Type} (m : Menu σ) : Category → Prop where
  | use (s : σ) (x : m.arity s → Category) (args : ∀ i, Mint m (x i)) : Mint m (m.run s x)

-- Three features persist even on the operator side of superposition.
inductive Feature where | pile | pair | tick

def has (k : Feature) : Category → Prop
  | construct | refute => False
  | pile a => k = .pile ∨ has k a
  | tick a => k = .tick ∨ has k a
  | parallel a b => k = .pair ∨ has k a ∨ has k b
  | sequence a b => has k a ∨ has k b

theorem flip (k : Feature) (a) : has k (dual a) ↔ has k a := by
  induction a with
  | construct | refute => exact Iff.rfl
  | pile _ h | tick _ h => exact or_congr Iff.rfl h
  | parallel _ _ h j => exact or_congr Iff.rfl (or_congr h j)
  | sequence _ _ h j => exact (or_congr j h).trans or_comm

theorem apply (k : Feature) (a b) : has k (act a b) ↔ has k a ∨ has k b := by
  induction a generalizing b with
  | construct => exact ⟨Or.inr,fun h => h.elim False.elim id⟩
  | refute => exact (flip k b).trans ⟨Or.inr,fun h => h.elim False.elim id⟩
  | pile _ h | tick _ h => exact (or_congr Iff.rfl (h b)).trans or_assoc.symm
  | parallel _ _ h j =>
    change (_ ∨ has k (act _ b) ∨ has k (act _ b)) ↔ (_ ∨ _ ∨ _) ∨ _
    refine (or_congr Iff.rfl (or_congr (h b) (j b))).trans ?_
    exact ⟨fun p => p.elim (fun e => .inl (.inl e)) (fun q => q.elim
      (fun r => r.imp (fun e => .inr (.inl e)) id)
      (fun r => r.imp (fun e => .inr (.inr e)) id)),
      fun p => p.elim (fun q => q.imp_right (fun r =>
        r.imp Or.inl Or.inl)) (fun e => .inr (.inl (.inr e)))⟩
  | sequence _ _ h j => exact (h _).trans ((or_congr Iff.rfl (j b)).trans or_assoc.symm)

variable {σ ι : Type} {m : Menu σ} {f : (ι → Category) → Category}

def base (f : (ι → Category) → Category) := f (fun _ => construct)

theorem evolve (k : Feature) (a) : has k (τ a) ↔ k = .tick ∨ has k a := by
  induction a with
  | construct | refute => exact Iff.rfl
  | pile _ h | tick _ h =>
    exact (or_congr Iff.rfl h).trans (or_assoc.symm.trans ((or_congr or_comm Iff.rfl).trans or_assoc))
  | parallel _ _ h j =>
    refine (or_congr Iff.rfl (or_congr h j)).trans ?_
    exact ⟨fun r => r.elim (fun t => .inr (.inl t)) (fun t => t.elim
      (fun q => q.imp_right (fun p => .inr (.inl p)))
      (fun q => q.imp_right (fun p => .inr (.inr p)))),
      fun r => r.elim (fun t => .inr (.inl (.inl t)))
        (fun t => t.imp_right (Or.imp Or.inr Or.inr))⟩
  | sequence _ _ h j =>
    exact (or_congr h j).trans ⟨fun p => p.elim (Or.imp_right Or.inl) (Or.imp_right Or.inr),
      fun q => q.elim (fun e => .inl (.inl e)) (Or.imp Or.inr Or.inr)⟩

def Below (a b : Category) := ∀ k, has k a → has k b
theorem Below.trans {a b c : Category} (p : Below a b) (q : Below b c) : Below a c :=
  fun k h => q k (p k h)

-- Each feature comes from the fixed part or a contributing input.
-- Every contributing input passes on all of its persistent features.
def Trace (x : ι → Category) (a b : Category) :=
  Below a b ∧ ∀ k, has k b → has k a ∨ ∃ i, has k (x i) ∧ Below (x i) b

theorem Trace.unary {x : ι → Category} {a b : Category} (h : Trace x a b)
    (g : Category → Category) (q : Feature → Prop)
    (p : ∀ k y, has k (g y) ↔ q k ∨ has k y) : Trace x (g a) (g b) := by
  refine ⟨fun k r => (p _ _).mpr (((p _ _).mp r).imp_right (h.1 k)),fun k r => ?_⟩
  rcases (p _ _).mp r with t|t
  · exact .inl ((p _ _).mpr (.inl t))
  rcases h.2 k t with u|⟨i,l,w⟩
  · exact .inl ((p _ _).mpr (.inr u))
  exact .inr ⟨i,l,w.trans (fun j z => (p j b).mpr (.inr z))⟩

theorem Trace.binary {x : ι → Category} {a b c d : Category} (h : Trace x a b)
    (l : Trace x c d) (g : Category → Category → Category) (q : Feature → Prop)
    (p : ∀ k y z, has k (g y z) ↔ q k ∨ has k y ∨ has k z) :
    Trace x (g a c) (g b d) := by
  refine ⟨fun k r => (p _ _ _).mpr (((p _ _ _).mp r).imp_right (Or.imp (h.1 k) (l.1 k))),
    fun k r => ?_⟩
  rcases (p _ _ _).mp r with t|t|t
  · exact .inl ((p _ _ _).mpr (.inl t))
  · rcases h.2 k t with u|⟨i,m,w⟩
    · exact .inl ((p _ _ _).mpr (.inr (.inl u)))
    exact .inr ⟨i,m,w.trans (fun j z => (p j b d).mpr (.inr (.inl z)))⟩
  rcases l.2 k t with u|⟨i,m,w⟩
  · exact .inl ((p _ _ _).mpr (.inr (.inr u)))
  exact .inr ⟨i,m,w.trans (fun j z => (p j b d).mpr (.inr (.inr z)))⟩

theorem originate (e : Express (fun _ => true) f) (x : ι → Category) :
    Trace x (base f) (f x) := by
  unfold base
  have none {P : Prop} : P ↔ False ∨ P := ⟨Or.inr,fun h => h.elim False.elim id⟩
  induction e with
  | var i => exact ⟨fun _ => False.elim,fun _ h => .inr ⟨i,h,fun _ => id⟩⟩
  | yes | no => exact ⟨fun _ => id,fun _ => Or.inl⟩
  | up _ _ a => exact a.unary pile (· = .pile) (fun _ _ => Iff.rfl)
  | next _ _ a => exact a.unary tick (· = .tick) (fun _ _ => Iff.rfl)
  | both _ _ _ a b => exact a.binary b parallel (· = .pair) (fun _ _ _ => Iff.rfl)
  | chain _ _ _ a b => exact a.binary b sequence (fun _ => False) (fun _ _ _ => none)
  | flip _ _ a => exact a.unary dual (fun _ => False) (fun k y => (flip k y).trans none)
  | evolve _ _ a => exact a.unary τ (· = .tick) evolve
  | apply _ _ _ a b => exact a.binary b act (fun _ => False) (fun k y z => (apply k y z).trans none)

def Alone (k : Feature) (a : Category) := has k a ∧ ∀ j, has j a → j = k

theorem singleton {a} (h : Mint m a) {k} (p : Alone k a) :
    ∃ s, Alone k (base (m.run s)) := by
  induction h with
  | use s x _ ih =>
    have t := originate (m.term s) x
    rcases t.2 k p.1 with w|⟨i,l,b⟩
    · exact ⟨s,w,fun j z => p.2 j (t.1 j z)⟩
    exact ih i ⟨l,fun j z => p.2 j (b j z)⟩

def Bare (x : Category) := ∀ k, ¬ has k x
def Fixed (f : (ι → Category) → Category) := ∀ x, f x = base f

-- A constant may be disguised by unused argument slots.
theorem contributing (e : Express (fun _ => true) f) (x : ι → Category)
    (b : Bare (f x)) : Fixed f ∨ ∃ i, Bare (x i) := by
  unfold Fixed base
  induction e with
  | var i => exact .inr ⟨i,b⟩
  | yes | no => exact .inl (fun _ => rfl)
  | up => exact (b .pile (.inl rfl)).elim
  | next => exact (b .tick (.inl rfl)).elim
  | both => exact (b .pair (.inl rfl)).elim
  | chain _ _ _ a c =>
    rcases a (fun k p => b k (.inl p)) with l|i
    · exact (c (fun k p => b k (.inr p))).imp_left (fun r y => paired sequence (l y) (r y))
    · exact .inr i
  | flip _ _ a =>
    exact (a (fun k p => b k ((flip k _).mpr p))).imp_left (fun h y => congrArg dual (h y))
  | evolve => exact (b .tick ((evolve _ _).mpr (.inl rfl))).elim
  | apply _ _ _ a c =>
    rcases a (fun k p => b k ((apply _ _ _).mpr (.inl p))) with l|i
    · exact (c (fun k p => b k ((apply _ _ _).mpr (.inr p)))).imp_left
        (fun r y => paired act (l y) (r y))
    · exact .inr i

theorem seed {a} (h : Mint m a) (b : Bare a) :
    ∃ s, Fixed (m.run s) ∧ Bare (base (m.run s)) := by
  induction h with
  | use s x _ ih =>
    rcases contributing (m.term s) x b with l|⟨i,j⟩
    · exact ⟨s,l,(l x) ▸ b⟩
    exact ih i j

-- Count sequence nodes down both branches of a sequence and the left
-- branch of a parallel. Applying any operator preserves its input's count.
def seqs : Category → Nat
  | construct | refute => 0
  | pile a | tick a | parallel a _ => seqs a
  | sequence a b => (seqs a + seqs b).succ

theorem seqsFlip (a) : seqs (dual a) = seqs a := by
  induction a with
  | construct | refute => rfl
  | pile _ h | tick _ h | parallel _ _ h _ => exact h
  | sequence a b h j => exact congrArg Nat.succ ((congr (congrArg Nat.add j) h).trans (Nat.add_comm _ _))

theorem seqsApply (a b) : seqs (act a b) = seqs b := by
  induction a generalizing b with
  | construct => rfl
  | refute => exact seqsFlip b
  | pile _ h | tick _ h | parallel _ _ h _ => exact h b
  | sequence _ _ h j => exact (h _).trans (j b)

-- At count zero on blank inputs, a pure result with positive count
-- can only have inherited that count from a pure input.
theorem nextNonzero (n : Nat) : n.succ ≠ 0 := fun e => nomatch e

theorem inheritCount (e : Express (fun _ => true) f) (x : ι → Category)
    (b : Bare (f x)) :
    (seqs (f x) = 0 → seqs (base f) = 0) ∧
    (seqs (base f) = 0 → seqs (f x) = 0 ∨ ∃ i, Bare (x i) ∧ seqs (x i) = seqs (f x)) := by
  unfold base
  induction e with
  | var i => exact ⟨fun _ => rfl,fun _ => .inr ⟨i,b,rfl⟩⟩
  | yes | no => exact ⟨id,fun _ => .inl rfl⟩
  | up => exact (b .pile (.inl rfl)).elim
  | next => exact (b .tick (.inl rfl)).elim
  | both => exact (b .pair (.inl rfl)).elim
  | chain => exact ⟨fun h => (nextNonzero _ h).elim,fun h => (nextNonzero _ h).elim⟩
  | flip _ _ a =>
    rw [seqsFlip,seqsFlip]
    exact a (fun k p => b k ((flip k _).mpr p))
  | evolve => exact (b .tick ((evolve _ _).mpr (.inl rfl))).elim
  | apply _ _ _ _ c =>
    rw [seqsApply,seqsApply]
    exact c (fun k p => b k ((apply _ _ _).mpr (.inr p)))

def Emits (m : Menu σ) (s : σ) (a : Category) := ∃ x, m.run s x = a

theorem leafSource {a} (h : Mint m a) (b : Bare a) (z : seqs a = 0) :
    ∃ s, Bare (base (m.run s)) ∧ seqs (base (m.run s)) = 0 ∧ Emits m s a := by
  cases h with
  | use s x _ =>
    exact ⟨s,fun k p => b k ((originate (m.term s) x).1 _ p),
      (inheritCount (m.term s) x b).1 z, x, rfl⟩

theorem seqSource {a} (h : Mint m a) (b : Bare a) (z : seqs a ≠ 0) :
    ∃ s, Bare (base (m.run s)) ∧ seqs (base (m.run s)) ≠ 0 ∧
      ∃ x, seqs (m.run s x) = seqs a := by
  induction h with
  | use s x _ ih =>
    by_cases t : seqs (base (m.run s)) = 0
    · rcases (inheritCount (m.term s) x b).2 t with q|⟨i,l,p⟩
      · exact (z q).elim
      obtain ⟨r,h,n,y,e⟩ := ih i l (fun h => z (p.symm.trans h))
      exact ⟨r,h,n,y,e.trans p⟩
    exact ⟨s,fun k p => b k ((originate (m.term s) x).1 _ p),t,x,rfl⟩

-- The constant, a maker of a different leaf, and a maker of a
-- different positive sequence count must be three distinct operations.
theorem threeBare (all : ∀ a, Mint m a) :
    ∃ s t u, Bare (base (m.run s)) ∧ Bare (base (m.run t)) ∧ Bare (base (m.run u)) ∧
      s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨s,c,b⟩ := seed (all construct) (fun _ => id)
  obtain ⟨a,r,n,d⟩ : ∃ a, Bare a ∧ seqs a = 0 ∧ base (m.run s) ≠ a := by
    cases base (m.run s) with
    | construct => exact ⟨refute,fun _ => id,rfl,fun e => nomatch e⟩
    | _ => exact ⟨construct,fun _ => id,rfl,fun e => nomatch e⟩
  obtain ⟨z,h,p,q⟩ : ∃ z, Bare z ∧ seqs z ≠ 0 ∧ seqs (base (m.run s)) ≠ seqs z := by
    by_cases one : seqs (base (m.run s)) = 1
    · exact ⟨sequence construct (sequence construct construct),
        fun _ e => e.elim id (fun l => l.elim id id), nextNonzero _,
        fun eq => Nat.noConfusion (Nat.succ.inj (one.symm.trans eq))⟩
    exact ⟨sequence construct construct,fun _ e => e.elim id id,nextNonzero _,one⟩
  obtain ⟨t,r',n',x,v⟩ := leafSource (all a) r n
  obtain ⟨u,h',p',y,w⟩ := seqSource (all z) h p
  refine ⟨s,t,u,b,r',h',?_,?_,?_⟩
  · rintro rfl
    exact d ((c x).symm.trans v)
  · rintro rfl
    exact q ((congrArg seqs (c y)).symm.trans w)
  · rintro rfl
    exact p' n'

theorem six (all : ∀ a, Mint m a) : ∃ a b c d e f : σ, [a,b,c,d,e,f].Nodup := by
  obtain ⟨a,p⟩ := singleton (all (pile construct)) (k := .pile)
    ⟨.inl rfl,fun _ h => h.elim id False.elim⟩
  obtain ⟨b,q⟩ := singleton (all (parallel construct construct)) (k := .pair)
    ⟨.inl rfl,fun _ h => h.elim id (fun r => r.elim False.elim False.elim)⟩
  obtain ⟨c,r⟩ := singleton (all (tick construct)) (k := .tick)
    ⟨.inl rfl,fun _ h => h.elim id False.elim⟩
  obtain ⟨d,e,f,u,v,w,de,df,ef⟩ := threeBare all
  refine ⟨a,b,c,d,e,f,?_⟩
  have distinct {k j : Feature} {x y : σ} (l : Alone k (base (m.run x)))
      (t : Alone j (base (m.run y))) (n : k ≠ j) : x ≠ y := by
    rintro rfl
    exact n (t.2 _ l.1)
  have apart {k : Feature} {x y : σ} (l : Alone k (base (m.run x)))
      (t : Bare (base (m.run y))) : x ≠ y := by
    rintro rfl
    exact t _ l.1
  have skip {x y : σ} {l : List σ} (h : x ≠ y) (k : x ∉ l) : x ∉ y :: l :=
    fun z => by
      cases z with
      | head => exact h rfl
      | tail _ p => exact k p
  have cons {x : σ} {l : List σ} (k : x ∉ l) (n : l.Nodup) : (x :: l).Nodup :=
    List.Pairwise.cons (fun _ p h => k (h.symm ▸ p)) n
  repeat' first | apply cons | exact List.nodup_nil
  · exact skip (distinct p q (fun z => nomatch z)) (skip (distinct p r (fun z => nomatch z))
      (skip (apart p u) (skip (apart p v) (skip (apart p w) List.not_mem_nil))))
  · exact skip (distinct q r (fun z => nomatch z))
      (skip (apart q u) (skip (apart q v) (skip (apart q w) List.not_mem_nil)))
  · exact skip (apart r u) (skip (apart r v) (skip (apart r w) List.not_mem_nil))
  · exact skip de (skip df List.not_mem_nil)
  · exact skip ef List.not_mem_nil
  · exact List.not_mem_nil

-- Use the six existing form names as indices. The second menu replaces
-- construct by superposition and root tick by evolution.
def slots (active : Bool) : Form → Type
  | .refute => Empty
  | .construct => if active then Bool else Empty
  | .pile | .tick => Unit
  | .parallel | .sequence => Bool

def basis (active : Bool) : Menu Form where
  arity := slots active
  run := fun s => by
    cases s with
    | construct =>
      cases active
      · exact fun _ => construct
      · exact fun x => act (x false) (x true)
    | refute => exact fun _ => refute
    | pile => exact fun x => pile (x ())
    | tick => exact fun x => if active then τ (x ()) else tick (x ())
    | parallel => exact fun x => parallel (x false) (x true)
    | sequence => exact fun x => sequence (x false) (x true)
  term := by
    intro s
    cases s with
    | construct =>
      cases active
      · exact .yes rfl
      · exact .apply rfl (.var false) (.var true)
    | refute => exact .no rfl
    | pile => exact .up rfl (.var ())
    | tick =>
      cases active
      · exact .next rfl (.var ())
      · exact .evolve rfl (.var ())
    | parallel => exact .both rfl (.var false) (.var true)
    | sequence => exact .chain rfl (.var false) (.var true)

theorem bothAttain (active : Bool) (a : Category) : Mint (basis active) a := by
  have neg : Mint (basis active) refute :=
    Mint.use (m := basis active) .refute Empty.elim (fun i => Empty.elim i)
  have run {r x} (hr : Mint (basis true) r) (hx : Mint (basis true) x) :
      Mint (basis true) (act r x) :=
    Mint.use (m := basis true) .construct (fun (b : Bool) => if b then x else r)
      (by intro b; change Bool at b; cases b; exact hr; exact hx)
  have pos : Mint (basis active) construct := by
    cases active
    · exact Mint.use (m := basis false) .construct Empty.elim (fun i => Empty.elim i)
    · exact run neg neg
  induction a with
  | construct => exact pos
  | refute => exact neg
  | pile x hx => exact Mint.use (m := basis active) .pile (fun _ => x) (fun _ => hx)
  | tick x hx =>
    cases active
    · exact Mint.use (m := basis false) .tick (fun _ => x) (fun _ => hx)
    · have t : Mint (basis true) (tick construct) :=
        Mint.use (m := basis true) .tick (fun _ => construct) (fun _ => pos)
      exact run t hx
  | parallel x y hx hy =>
    exact Mint.use (m := basis active) .parallel (fun (b : Bool) => if b then y else x)
      (by intro b; change Bool at b; cases b; exact hx; exact hy)
  | sequence x y hx hy =>
    exact Mint.use (m := basis active) .sequence (fun (b : Bool) => if b then y else x)
      (by intro b; change Bool at b; cases b; exact hx; exact hy)

-- Unique decomposition requires at least that each operation recover
-- every argument. A unary expression built from such operations cannot
-- merge two inputs without becoming constant on every input.
def Recovers (m : Menu σ) := ∀ s x y, m.run s x = m.run s y → ∀ i, x i = y i

inductive Unary (m : Menu σ) : (Category → Category) → Prop where
  | input : Unary m (fun x => x)
  | use (s : σ) (g : m.arity s → Category → Category) (args : ∀ i, Unary m (g i)) :
      Unary m (fun x => m.run s (fun i => g i x))

theorem collision (p : Recovers m) {g} (h : Unary m g) {x y} (ne : x ≠ y)
    (eq : g x = g y) (a b) : g a = g b := by
  induction h with
  | input => exact (ne eq).elim
  | use s g _ ih =>
    exact (m.term s).preserves Eq (fun _ => rfl) (fun _ => rfl)
      (fun _ => congrArg pile) (fun _ => congrArg tick)
      (fun _ => paired parallel) (fun _ => paired sequence)
      (fun _ => congrArg dual) (fun _ => congrArg τ) (fun _ => paired act)
      (x := fun i => g i a) (y := fun i => g i b)
      (fun i => ih i (p s _ _ eq i))

theorem incompatible (p : Recovers m) {g} (h : Unary m g) :
    ¬ ∀ x, g x = act x construct := by
  intro e
  have c : g construct = g keepTwice := (e construct).trans (e keepTwice).symm
  have d := collision p h (fun bad => Category.noConfusion bad) c construct refute
  rw [e,e] at d
  exact Category.noConfusion d

end N.Macros

/-! ## Constructions used in the proofs

The definitions below are ordinary Lean terms over the same Category.
An m_ name denotes a closed construction. A rule_ name takes arguments.
The index distinguishes different readings of one rule.
-/
namespace N.Source
open Category

-- Identity, interaction and composition
def «rule_0_¬» (x : Category) : Category := act refute x
def m_I : Category := «rule_0_¬» refute
def «rule_0_·» (f : Category → Category) (x : Category) : Category := f x
def rule_0_B (f g : Category → Category) (x : Category) : Category := f («rule_0_·» g x)
def rule_0_W (f : Category → Category → Category) (x : Category) : Category := f x x
def rule_0_M (x : Category) : Category := rule_0_W act x
def rule_0_S (f : Category → Category → Category) (g : Category → Category) (x : Category) : Category :=
  f x («rule_0_·» g x)

-- Numerals and their operations
def m_0 : Category := m_I
def m_1 : Category := τ m_0
def «rule_0_+» (l m : Category) : Category := act l m
def m_2 : Category := «rule_0_+» m_1 m_1
def m_3 : Category := «rule_0_+» m_2 m_1
def m_4 : Category := «rule_0_+» m_2 m_2
def m_5 : Category := «rule_0_+» m_3 m_2
def m_6 : Category := «rule_0_+» m_3 m_3
def m_7 : Category := «rule_0_+» m_4 m_3
def m_8 : Category := «rule_0_+» m_4 m_4
def m_9 : Category := «rule_0_+» m_5 m_4
def m_10 : Category := «rule_0_+» m_5 m_5
def «rule_0_[2]» (x : Category) : Category := rule_0_W «rule_0_+» x
def «rule_0_[3]» (x : Category) : Category := rule_0_S «rule_0_+» «rule_0_[2]» x
def «rule_0_[6]» (near : Category) : Category := rule_0_B «rule_0_[2]» «rule_0_[3]» near
def «rule_0_[1]» (x : Category) : Category := x
def «rule_0_[7]» (near : Category) : Category := «rule_0_+» near («rule_0_[6]» near)
def rule_0_s (x : Category) : Category := «rule_0_+» m_1 x
def «rule_0_⊕» (l m : Category) : Category := act l m

-- Ordered sequences
def «rule_0_≫» (x₁ x₂ : Category) : Category := sequence x₂ x₁
def «rule_0_≫₃» (x₁ x₂ x₃ : Category) : Category := «rule_0_≫» («rule_0_≫» x₁ x₂) x₃
def «rule_0_≫₄» (x₁ x₂ x₃ x₄ : Category) : Category := «rule_0_≫» («rule_0_≫₃» x₁ x₂ x₃) x₄
def «rule_0_≫₅» (x₁ x₂ x₃ x₄ x₅ : Category) : Category := «rule_0_≫» («rule_0_≫₄» x₁ x₂ x₃ x₄) x₅
def «rule_0_≫₆» (x₁ x₂ x₃ x₄ x₅ x₆ : Category) : Category := «rule_0_≫» («rule_0_≫₅» x₁ x₂ x₃ x₄ x₅) x₆
def «rule_0_≫₇» (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : Category) : Category :=
  «rule_0_≫» («rule_0_≫₆» x₁ x₂ x₃ x₄ x₅ x₆) x₇
def «rule_0_≫₈» (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Category) : Category :=
  «rule_0_≫» («rule_0_≫₇» x₁ x₂ x₃ x₄ x₅ x₆ x₇) x₈

-- Bit patterns. Independent equations check every value below.
def m_0₂ : Category := m_I
def m_1₂ : Category := refute

def m_00₂ : Category := rule_0_W parallel m_0₂
def m_01₂ : Category := parallel m_0₂ m_1₂
def m_10₂ : Category := «rule_0_¬» m_01₂
def m_11₂ : Category := «rule_0_¬» m_00₂
def m_0₁₆ : Category := rule_0_W parallel m_00₂
def m_1₁₆ : Category := parallel m_00₂ m_01₂
def m_2₁₆ : Category := parallel m_00₂ m_10₂
def m_3₁₆ : Category := rule_0_S parallel «rule_0_¬» m_00₂
def m_4₁₆ : Category := parallel m_01₂ m_00₂
def m_5₁₆ : Category := rule_0_W parallel m_01₂
def m_6₁₆ : Category := rule_0_S parallel «rule_0_¬» m_01₂
def m_7₁₆ : Category := parallel m_01₂ m_11₂
def m_8₁₆ : Category := «rule_0_¬» m_7₁₆
def m_9₁₆ : Category := «rule_0_¬» m_6₁₆
def m_A₁₆ : Category := «rule_0_¬» m_5₁₆
def m_B₁₆ : Category := «rule_0_¬» m_4₁₆
def m_C₁₆ : Category := «rule_0_¬» m_3₁₆
def m_D₁₆ : Category := «rule_0_¬» m_2₁₆
def m_E₁₆ : Category := «rule_0_¬» m_1₁₆
def m_F₁₆ : Category := «rule_0_¬» m_0₁₆

def m_00₁₆ : Category := rule_0_W parallel m_0₁₆
def m_01₁₆ : Category := parallel m_0₁₆ m_1₁₆
def m_02₁₆ : Category := parallel m_0₁₆ m_2₁₆
def m_03₁₆ : Category := parallel m_0₁₆ m_3₁₆
def m_04₁₆ : Category := parallel m_0₁₆ m_4₁₆
def m_05₁₆ : Category := parallel m_0₁₆ m_5₁₆
def m_06₁₆ : Category := parallel m_0₁₆ m_6₁₆
def m_07₁₆ : Category := parallel m_0₁₆ m_7₁₆
def m_08₁₆ : Category := parallel m_0₁₆ m_8₁₆
def m_09₁₆ : Category := parallel m_0₁₆ m_9₁₆
def m_0A₁₆ : Category := parallel m_0₁₆ m_A₁₆
def m_0B₁₆ : Category := parallel m_0₁₆ m_B₁₆
def m_0C₁₆ : Category := parallel m_0₁₆ m_C₁₆
def m_0D₁₆ : Category := parallel m_0₁₆ m_D₁₆
def m_0E₁₆ : Category := parallel m_0₁₆ m_E₁₆
def m_0F₁₆ : Category := rule_0_S parallel «rule_0_¬» m_0₁₆

def m_10₁₆ : Category := parallel m_1₁₆ m_0₁₆
def m_11₁₆ : Category := rule_0_W parallel m_1₁₆
def m_12₁₆ : Category := parallel m_1₁₆ m_2₁₆
def m_13₁₆ : Category := parallel m_1₁₆ m_3₁₆
def m_14₁₆ : Category := parallel m_1₁₆ m_4₁₆
def m_15₁₆ : Category := parallel m_1₁₆ m_5₁₆
def m_16₁₆ : Category := parallel m_1₁₆ m_6₁₆
def m_17₁₆ : Category := parallel m_1₁₆ m_7₁₆
def m_18₁₆ : Category := parallel m_1₁₆ m_8₁₆
def m_19₁₆ : Category := parallel m_1₁₆ m_9₁₆
def m_1A₁₆ : Category := parallel m_1₁₆ m_A₁₆
def m_1B₁₆ : Category := parallel m_1₁₆ m_B₁₆
def m_1C₁₆ : Category := parallel m_1₁₆ m_C₁₆
def m_1D₁₆ : Category := parallel m_1₁₆ m_D₁₆
def m_1E₁₆ : Category := rule_0_S parallel «rule_0_¬» m_1₁₆
def m_1F₁₆ : Category := parallel m_1₁₆ m_F₁₆

def m_20₁₆ : Category := parallel m_2₁₆ m_0₁₆
def m_21₁₆ : Category := parallel m_2₁₆ m_1₁₆
def m_22₁₆ : Category := rule_0_W parallel m_2₁₆
def m_23₁₆ : Category := parallel m_2₁₆ m_3₁₆
def m_24₁₆ : Category := parallel m_2₁₆ m_4₁₆
def m_25₁₆ : Category := parallel m_2₁₆ m_5₁₆
def m_26₁₆ : Category := parallel m_2₁₆ m_6₁₆
def m_27₁₆ : Category := parallel m_2₁₆ m_7₁₆
def m_28₁₆ : Category := parallel m_2₁₆ m_8₁₆
def m_29₁₆ : Category := parallel m_2₁₆ m_9₁₆
def m_2A₁₆ : Category := parallel m_2₁₆ m_A₁₆
def m_2B₁₆ : Category := parallel m_2₁₆ m_B₁₆
def m_2C₁₆ : Category := parallel m_2₁₆ m_C₁₆
def m_2D₁₆ : Category := rule_0_S parallel «rule_0_¬» m_2₁₆
def m_2E₁₆ : Category := parallel m_2₁₆ m_E₁₆
def m_2F₁₆ : Category := parallel m_2₁₆ m_F₁₆

def m_30₁₆ : Category := parallel m_3₁₆ m_0₁₆
def m_31₁₆ : Category := parallel m_3₁₆ m_1₁₆
def m_32₁₆ : Category := parallel m_3₁₆ m_2₁₆
def m_33₁₆ : Category := rule_0_W parallel m_3₁₆
def m_34₁₆ : Category := parallel m_3₁₆ m_4₁₆
def m_35₁₆ : Category := parallel m_3₁₆ m_5₁₆
def m_36₁₆ : Category := parallel m_3₁₆ m_6₁₆
def m_37₁₆ : Category := parallel m_3₁₆ m_7₁₆
def m_38₁₆ : Category := parallel m_3₁₆ m_8₁₆
def m_39₁₆ : Category := parallel m_3₁₆ m_9₁₆
def m_3A₁₆ : Category := parallel m_3₁₆ m_A₁₆
def m_3B₁₆ : Category := parallel m_3₁₆ m_B₁₆
def m_3C₁₆ : Category := rule_0_S parallel «rule_0_¬» m_3₁₆
def m_3D₁₆ : Category := parallel m_3₁₆ m_D₁₆
def m_3E₁₆ : Category := parallel m_3₁₆ m_E₁₆
def m_3F₁₆ : Category := parallel m_3₁₆ m_F₁₆

def m_40₁₆ : Category := parallel m_4₁₆ m_0₁₆
def m_41₁₆ : Category := parallel m_4₁₆ m_1₁₆
def m_42₁₆ : Category := parallel m_4₁₆ m_2₁₆
def m_43₁₆ : Category := parallel m_4₁₆ m_3₁₆
def m_44₁₆ : Category := rule_0_W parallel m_4₁₆
def m_45₁₆ : Category := parallel m_4₁₆ m_5₁₆
def m_46₁₆ : Category := parallel m_4₁₆ m_6₁₆
def m_47₁₆ : Category := parallel m_4₁₆ m_7₁₆
def m_48₁₆ : Category := parallel m_4₁₆ m_8₁₆
def m_49₁₆ : Category := parallel m_4₁₆ m_9₁₆
def m_4A₁₆ : Category := parallel m_4₁₆ m_A₁₆
def m_4B₁₆ : Category := rule_0_S parallel «rule_0_¬» m_4₁₆
def m_4C₁₆ : Category := parallel m_4₁₆ m_C₁₆
def m_4D₁₆ : Category := parallel m_4₁₆ m_D₁₆
def m_4E₁₆ : Category := parallel m_4₁₆ m_E₁₆
def m_4F₁₆ : Category := parallel m_4₁₆ m_F₁₆

def m_50₁₆ : Category := parallel m_5₁₆ m_0₁₆
def m_51₁₆ : Category := parallel m_5₁₆ m_1₁₆
def m_52₁₆ : Category := parallel m_5₁₆ m_2₁₆
def m_53₁₆ : Category := parallel m_5₁₆ m_3₁₆
def m_54₁₆ : Category := parallel m_5₁₆ m_4₁₆
def m_55₁₆ : Category := rule_0_W parallel m_5₁₆
def m_56₁₆ : Category := parallel m_5₁₆ m_6₁₆
def m_57₁₆ : Category := parallel m_5₁₆ m_7₁₆
def m_58₁₆ : Category := parallel m_5₁₆ m_8₁₆
def m_59₁₆ : Category := parallel m_5₁₆ m_9₁₆
def m_5A₁₆ : Category := rule_0_S parallel «rule_0_¬» m_5₁₆
def m_5B₁₆ : Category := parallel m_5₁₆ m_B₁₆
def m_5C₁₆ : Category := parallel m_5₁₆ m_C₁₆
def m_5D₁₆ : Category := parallel m_5₁₆ m_D₁₆
def m_5E₁₆ : Category := parallel m_5₁₆ m_E₁₆
def m_5F₁₆ : Category := parallel m_5₁₆ m_F₁₆

def m_60₁₆ : Category := parallel m_6₁₆ m_0₁₆
def m_61₁₆ : Category := parallel m_6₁₆ m_1₁₆
def m_62₁₆ : Category := parallel m_6₁₆ m_2₁₆
def m_63₁₆ : Category := parallel m_6₁₆ m_3₁₆
def m_64₁₆ : Category := parallel m_6₁₆ m_4₁₆
def m_65₁₆ : Category := parallel m_6₁₆ m_5₁₆
def m_66₁₆ : Category := rule_0_W parallel m_6₁₆
def m_67₁₆ : Category := parallel m_6₁₆ m_7₁₆
def m_68₁₆ : Category := parallel m_6₁₆ m_8₁₆
def m_69₁₆ : Category := rule_0_S parallel «rule_0_¬» m_6₁₆
def m_6A₁₆ : Category := parallel m_6₁₆ m_A₁₆
def m_6B₁₆ : Category := parallel m_6₁₆ m_B₁₆
def m_6C₁₆ : Category := parallel m_6₁₆ m_C₁₆
def m_6D₁₆ : Category := parallel m_6₁₆ m_D₁₆
def m_6E₁₆ : Category := parallel m_6₁₆ m_E₁₆
def m_6F₁₆ : Category := parallel m_6₁₆ m_F₁₆

def m_70₁₆ : Category := parallel m_7₁₆ m_0₁₆
def m_71₁₆ : Category := parallel m_7₁₆ m_1₁₆
def m_72₁₆ : Category := parallel m_7₁₆ m_2₁₆
def m_73₁₆ : Category := parallel m_7₁₆ m_3₁₆
def m_74₁₆ : Category := parallel m_7₁₆ m_4₁₆
def m_75₁₆ : Category := parallel m_7₁₆ m_5₁₆
def m_76₁₆ : Category := parallel m_7₁₆ m_6₁₆
def m_77₁₆ : Category := rule_0_W parallel m_7₁₆
def m_78₁₆ : Category := rule_0_S parallel «rule_0_¬» m_7₁₆
def m_79₁₆ : Category := parallel m_7₁₆ m_9₁₆
def m_7A₁₆ : Category := parallel m_7₁₆ m_A₁₆
def m_7B₁₆ : Category := parallel m_7₁₆ m_B₁₆
def m_7C₁₆ : Category := parallel m_7₁₆ m_C₁₆
def m_7D₁₆ : Category := parallel m_7₁₆ m_D₁₆
def m_7E₁₆ : Category := parallel m_7₁₆ m_E₁₆
def m_7F₁₆ : Category := parallel m_7₁₆ m_F₁₆

def m_80₁₆ : Category := parallel m_8₁₆ m_0₁₆
def m_81₁₆ : Category := parallel m_8₁₆ m_1₁₆
def m_82₁₆ : Category := parallel m_8₁₆ m_2₁₆
def m_83₁₆ : Category := parallel m_8₁₆ m_3₁₆
def m_84₁₆ : Category := parallel m_8₁₆ m_4₁₆
def m_85₁₆ : Category := parallel m_8₁₆ m_5₁₆
def m_86₁₆ : Category := parallel m_8₁₆ m_6₁₆
def m_87₁₆ : Category := rule_0_S parallel «rule_0_¬» m_8₁₆
def m_88₁₆ : Category := rule_0_W parallel m_8₁₆
def m_89₁₆ : Category := parallel m_8₁₆ m_9₁₆
def m_8A₁₆ : Category := parallel m_8₁₆ m_A₁₆
def m_8B₁₆ : Category := parallel m_8₁₆ m_B₁₆
def m_8C₁₆ : Category := parallel m_8₁₆ m_C₁₆
def m_8D₁₆ : Category := parallel m_8₁₆ m_D₁₆
def m_8E₁₆ : Category := parallel m_8₁₆ m_E₁₆
def m_8F₁₆ : Category := parallel m_8₁₆ m_F₁₆

def m_90₁₆ : Category := parallel m_9₁₆ m_0₁₆
def m_91₁₆ : Category := parallel m_9₁₆ m_1₁₆
def m_92₁₆ : Category := parallel m_9₁₆ m_2₁₆
def m_93₁₆ : Category := parallel m_9₁₆ m_3₁₆
def m_94₁₆ : Category := parallel m_9₁₆ m_4₁₆
def m_95₁₆ : Category := parallel m_9₁₆ m_5₁₆
def m_96₁₆ : Category := rule_0_S parallel «rule_0_¬» m_9₁₆
def m_97₁₆ : Category := parallel m_9₁₆ m_7₁₆
def m_98₁₆ : Category := parallel m_9₁₆ m_8₁₆
def m_99₁₆ : Category := rule_0_W parallel m_9₁₆
def m_9A₁₆ : Category := parallel m_9₁₆ m_A₁₆
def m_9B₁₆ : Category := parallel m_9₁₆ m_B₁₆
def m_9C₁₆ : Category := parallel m_9₁₆ m_C₁₆
def m_9D₁₆ : Category := parallel m_9₁₆ m_D₁₆
def m_9E₁₆ : Category := parallel m_9₁₆ m_E₁₆
def m_9F₁₆ : Category := parallel m_9₁₆ m_F₁₆

def m_A0₁₆ : Category := parallel m_A₁₆ m_0₁₆
def m_A1₁₆ : Category := parallel m_A₁₆ m_1₁₆
def m_A2₁₆ : Category := parallel m_A₁₆ m_2₁₆
def m_A3₁₆ : Category := parallel m_A₁₆ m_3₁₆
def m_A4₁₆ : Category := parallel m_A₁₆ m_4₁₆
def m_A5₁₆ : Category := rule_0_S parallel «rule_0_¬» m_A₁₆
def m_A6₁₆ : Category := parallel m_A₁₆ m_6₁₆
def m_A7₁₆ : Category := parallel m_A₁₆ m_7₁₆
def m_A8₁₆ : Category := parallel m_A₁₆ m_8₁₆
def m_A9₁₆ : Category := parallel m_A₁₆ m_9₁₆
def m_AA₁₆ : Category := rule_0_W parallel m_A₁₆
def m_AB₁₆ : Category := parallel m_A₁₆ m_B₁₆
def m_AC₁₆ : Category := parallel m_A₁₆ m_C₁₆
def m_AD₁₆ : Category := parallel m_A₁₆ m_D₁₆
def m_AE₁₆ : Category := parallel m_A₁₆ m_E₁₆
def m_AF₁₆ : Category := parallel m_A₁₆ m_F₁₆

def m_B0₁₆ : Category := parallel m_B₁₆ m_0₁₆
def m_B1₁₆ : Category := parallel m_B₁₆ m_1₁₆
def m_B2₁₆ : Category := parallel m_B₁₆ m_2₁₆
def m_B3₁₆ : Category := parallel m_B₁₆ m_3₁₆
def m_B4₁₆ : Category := rule_0_S parallel «rule_0_¬» m_B₁₆
def m_B5₁₆ : Category := parallel m_B₁₆ m_5₁₆
def m_B6₁₆ : Category := parallel m_B₁₆ m_6₁₆
def m_B7₁₆ : Category := parallel m_B₁₆ m_7₁₆
def m_B8₁₆ : Category := parallel m_B₁₆ m_8₁₆
def m_B9₁₆ : Category := parallel m_B₁₆ m_9₁₆
def m_BA₁₆ : Category := parallel m_B₁₆ m_A₁₆
def m_BB₁₆ : Category := rule_0_W parallel m_B₁₆
def m_BC₁₆ : Category := parallel m_B₁₆ m_C₁₆
def m_BD₁₆ : Category := parallel m_B₁₆ m_D₁₆
def m_BE₁₆ : Category := parallel m_B₁₆ m_E₁₆
def m_BF₁₆ : Category := parallel m_B₁₆ m_F₁₆

def m_C0₁₆ : Category := parallel m_C₁₆ m_0₁₆
def m_C1₁₆ : Category := parallel m_C₁₆ m_1₁₆
def m_C2₁₆ : Category := parallel m_C₁₆ m_2₁₆
def m_C3₁₆ : Category := rule_0_S parallel «rule_0_¬» m_C₁₆
def m_C4₁₆ : Category := parallel m_C₁₆ m_4₁₆
def m_C5₁₆ : Category := parallel m_C₁₆ m_5₁₆
def m_C6₁₆ : Category := parallel m_C₁₆ m_6₁₆
def m_C7₁₆ : Category := parallel m_C₁₆ m_7₁₆
def m_C8₁₆ : Category := parallel m_C₁₆ m_8₁₆
def m_C9₁₆ : Category := parallel m_C₁₆ m_9₁₆
def m_CA₁₆ : Category := parallel m_C₁₆ m_A₁₆
def m_CB₁₆ : Category := parallel m_C₁₆ m_B₁₆
def m_CC₁₆ : Category := rule_0_W parallel m_C₁₆
def m_CD₁₆ : Category := parallel m_C₁₆ m_D₁₆
def m_CE₁₆ : Category := parallel m_C₁₆ m_E₁₆
def m_CF₁₆ : Category := parallel m_C₁₆ m_F₁₆

def m_D0₁₆ : Category := parallel m_D₁₆ m_0₁₆
def m_D1₁₆ : Category := parallel m_D₁₆ m_1₁₆
def m_D2₁₆ : Category := rule_0_S parallel «rule_0_¬» m_D₁₆
def m_D3₁₆ : Category := parallel m_D₁₆ m_3₁₆
def m_D4₁₆ : Category := parallel m_D₁₆ m_4₁₆
def m_D5₁₆ : Category := parallel m_D₁₆ m_5₁₆
def m_D6₁₆ : Category := parallel m_D₁₆ m_6₁₆
def m_D7₁₆ : Category := parallel m_D₁₆ m_7₁₆
def m_D8₁₆ : Category := parallel m_D₁₆ m_8₁₆
def m_D9₁₆ : Category := parallel m_D₁₆ m_9₁₆
def m_DA₁₆ : Category := parallel m_D₁₆ m_A₁₆
def m_DB₁₆ : Category := parallel m_D₁₆ m_B₁₆
def m_DC₁₆ : Category := parallel m_D₁₆ m_C₁₆
def m_DD₁₆ : Category := rule_0_W parallel m_D₁₆
def m_DE₁₆ : Category := parallel m_D₁₆ m_E₁₆
def m_DF₁₆ : Category := parallel m_D₁₆ m_F₁₆

def m_E0₁₆ : Category := parallel m_E₁₆ m_0₁₆
def m_E1₁₆ : Category := rule_0_S parallel «rule_0_¬» m_E₁₆
def m_E2₁₆ : Category := parallel m_E₁₆ m_2₁₆
def m_E3₁₆ : Category := parallel m_E₁₆ m_3₁₆
def m_E4₁₆ : Category := parallel m_E₁₆ m_4₁₆
def m_E5₁₆ : Category := parallel m_E₁₆ m_5₁₆
def m_E6₁₆ : Category := parallel m_E₁₆ m_6₁₆
def m_E7₁₆ : Category := parallel m_E₁₆ m_7₁₆
def m_E8₁₆ : Category := parallel m_E₁₆ m_8₁₆
def m_E9₁₆ : Category := parallel m_E₁₆ m_9₁₆
def m_EA₁₆ : Category := parallel m_E₁₆ m_A₁₆
def m_EB₁₆ : Category := parallel m_E₁₆ m_B₁₆
def m_EC₁₆ : Category := parallel m_E₁₆ m_C₁₆
def m_ED₁₆ : Category := parallel m_E₁₆ m_D₁₆
def m_EE₁₆ : Category := rule_0_W parallel m_E₁₆
def m_EF₁₆ : Category := parallel m_E₁₆ m_F₁₆

def m_F0₁₆ : Category := rule_0_S parallel «rule_0_¬» m_F₁₆
def m_F1₁₆ : Category := parallel m_F₁₆ m_1₁₆
def m_F2₁₆ : Category := parallel m_F₁₆ m_2₁₆
def m_F3₁₆ : Category := parallel m_F₁₆ m_3₁₆
def m_F4₁₆ : Category := parallel m_F₁₆ m_4₁₆
def m_F5₁₆ : Category := parallel m_F₁₆ m_5₁₆
def m_F6₁₆ : Category := parallel m_F₁₆ m_6₁₆
def m_F7₁₆ : Category := parallel m_F₁₆ m_7₁₆
def m_F8₁₆ : Category := parallel m_F₁₆ m_8₁₆
def m_F9₁₆ : Category := parallel m_F₁₆ m_9₁₆
def m_FA₁₆ : Category := parallel m_F₁₆ m_A₁₆
def m_FB₁₆ : Category := parallel m_F₁₆ m_B₁₆
def m_FC₁₆ : Category := parallel m_F₁₆ m_C₁₆
def m_FD₁₆ : Category := parallel m_F₁₆ m_D₁₆
def m_FE₁₆ : Category := parallel m_F₁₆ m_E₁₆
def m_FF₁₆ : Category := rule_0_W parallel m_F₁₆

-- Constructions and witnesses
def m_lift : Category := pile m_I
def m_step : Category := τ m_I
def m_unary : Category := parallel m_lift m_step
def m_copy : Category := rule_0_W parallel m_I
def m_storedIdentity : Category := rule_0_W sequence m_I
def m_binary : Category := parallel m_copy m_storedIdentity
def m_leaves : Category := parallel m_I refute
def m_forms : Category := parallel m_leaves (parallel m_unary m_binary)
def m_roundTrip : Category := rule_0_W sequence refute
def m_dualLift : Category := «rule_0_¬» m_lift
def m_liftDual : Category := act m_lift refute
def m_dualStep : Category := «rule_0_¬» m_step
def m_stepDual : Category := τ refute
def m_evolvedCopy : Category := τ m_copy
def m_copyNext : Category := act m_copy m_step
def m_symmetries : Category :=
  parallel (parallel m_dualLift m_liftDual) (parallel (parallel m_dualStep m_stepDual) (parallel m_evolvedCopy m_copyNext))
def m_tickLift : Category := act m_step m_lift
def m_evolveLift : Category := τ m_lift
def m_groupLeft : Category := act («rule_0_¬» m_storedIdentity) m_I
def m_groupRight : Category := «rule_0_¬» (act m_storedIdentity m_I)
def m_firstEdge : Category := parallel m_0 m_1
def m_evolvedEdge : Category := τ m_firstEdge
def m_nextEdge : Category := rule_0_S parallel rule_0_s m_1
def m_a : Category := m_1
def m_b : Category := m_2
def m_forward : Category := sequence m_1 m_a
def m_s₀ : Category := m_2
def m_t : Category := act m_forward m_s₀
def m_viaT : Category := parallel m_s₀ («rule_0_+» m_b m_t)
def m_gap : Category := «rule_0_+» m_b m_a
def m_afterCancel : Category := parallel m_0 (rule_0_s m_gap)
def m_stageOrder : Category := act m_afterCancel m_s₀
def m_yes : Category := m_I
def m_no : Category := refute
def m_bits : Category := parallel m_yes m_no
def m_fixedYes : Category := rule_0_S act «rule_0_¬» m_yes
def m_fixedNo : Category := rule_0_S act «rule_0_¬» m_no
def m_fixedPoints : Category := parallel m_fixedYes m_fixedNo
def m_selfDual : Category := sequence m_yes m_no
def m_dualSequence : Category := «rule_0_¬» m_selfDual
def m_table : Category := rule_0_M m_bits
def m_diagonal : Category := parallel (rule_0_M m_yes) (rule_0_M m_no)
def m_escape : Category := «rule_0_¬» m_diagonal
def m_frontier : Category := parallel m_table m_escape
def m_p : Category := τ m_selfDual
def m_q : Category := m_2
def m_pp : Category := rule_0_M m_p
def m_pq : Category := act m_p m_q
def m_qp : Category := act m_q m_p
def m_qq : Category := rule_0_M m_q
def m_rowP : Category := parallel m_pp m_pq
def m_rowQ : Category := parallel m_qp m_qq
def m_entries : Category := parallel m_pp m_qq
def m_byPolarity : Category := «rule_0_¬» m_entries
def m_byEvolution : Category := τ m_entries
def m_byInput : Category := parallel (rule_0_S act τ m_p) (rule_0_S act τ m_q)
def m_rows : Category := parallel m_rowP m_rowQ
def m_evolution : Category := parallel m_rows m_byEvolution
def m_identities : Category := parallel m_I m_storedIdentity
def m_before : Category := act m_identities m_0
def m_after : Category := act (τ m_identities) m_0
def m_bothTruth : Category := act m_copy m_yes
def m_bothFalse : Category := «rule_0_¬» m_bothTruth
def m_leftBranch : Category := act m_lift m_no
def m_rightBranch : Category := act m_step m_no
def m_alternatives : Category := parallel m_leftBranch m_rightBranch
def m_polarity : Category :=
  parallel (parallel m_roundTrip m_alternatives) (parallel m_bothTruth m_bothFalse)
def m_newGuest : Category := m_0
def m_oldGuest : Category := m_step
def m_hotel : Category := parallel m_newGuest m_oldGuest
def m_roomShift : Category := act m_oldGuest m_s₀
def m_roomPair : Category := rule_0_S parallel rule_0_s m_s₀
def m_twiceThree : Category := rule_0_W sequence m_3
def m_thriceTwo : Category := sequence m_2 (sequence m_2 m_2)
def m_six : Category := act m_twiceThree m_0
def m_sixAgain : Category := act m_thriceTwo m_0
def m_timesSix : Category := parallel m_twiceThree m_thriceTwo
def m_duration : Category := act m_timesSix m_s₀
def m_arithmetic : Category := parallel (parallel m_six m_sixAgain) m_duration
def m_scaleProbe : Category := rule_0_B «rule_0_[7]» «rule_0_[6]» m_1
def m_gapStep : Category := rule_0_s m_a
def m_laterStage : Category := «rule_0_+» m_gapStep m_s₀
def m_certificate : Category := parallel m_s₀ m_laterStage
def m_nextCertificate : Category := rule_0_S parallel rule_0_s m_s₀
def m_thenCertificate : Category := τ m_nextCertificate
def m_movedInput : Category := rule_0_S parallel rule_0_s (τ m_s₀)
def m_reflections : Category :=
  parallel m_certificate (parallel m_nextCertificate (parallel m_thenCertificate m_movedInput))
def m_evenPair : Category := rule_0_W parallel m_yes
def m_unitSigns : Category := rule_0_M m_evenPair
def m_iSigns : Category := act m_evenPair m_bits
def m_jSigns : Category := rule_0_M m_bits
def m_kSigns : Category := act m_bits m_evenPair
def m_hamiltonSigns : Category := parallel (parallel m_unitSigns m_iSigns) (parallel m_jSigns m_kSigns)
def m_iLow : Category := m_no
def m_iHigh : Category := m_yes
def m_jLow : Category := m_yes
def m_jHigh : Category := m_no
def m_kLow : Category := «rule_0_⊕» m_iLow m_jLow
def m_kHigh : Category := «rule_0_⊕» m_iHigh m_jHigh
def m_kAxis : Category := parallel m_kLow m_kHigh
def m_ijSign : Category := m_iHigh
def m_jiSign : Category := «rule_0_⊕» m_jLow m_jHigh
def m_ij : Category := parallel m_ijSign m_kAxis
def m_ji : Category := parallel m_jiSign m_kAxis
def m_orderMatters : Category := parallel m_ij m_ji
def m_realAxis : Category := parallel m_yes m_evenPair
def m_onePlusI : Category := parallel m_realAxis (parallel m_yes (parallel m_iLow m_iHigh))
def m_onePlusJ : Category := parallel m_realAxis (parallel m_yes (parallel m_jLow m_jHigh))
def m_factorsIJ : Category := parallel m_evenPair (parallel m_yes m_ijSign)
def m_factorsJI : Category := parallel m_evenPair (parallel m_yes m_jiSign)
def m_unitSquare : Category := τ (rule_0_M m_yes)
def m_factorNorm : Category := «rule_0_+» m_unitSquare m_unitSquare
def m_firstThree : Category := «rule_0_+» m_factorNorm m_unitSquare
def m_normIJ : Category := «rule_0_+» m_firstThree (τ (rule_0_M m_ijSign))
def m_normJI : Category := «rule_0_+» m_firstThree (τ (rule_0_M m_jiSign))
def m_normProduct : Category := «rule_0_+» m_factorNorm («rule_0_+» m_factorNorm m_0)
def m_factorNorms : Category := parallel m_normProduct (parallel m_normIJ m_normJI)
def m_hurwitz : Category :=
  parallel (parallel m_onePlusI m_onePlusJ) (parallel (parallel m_factorsIJ m_factorsJI) m_factorNorms)
def m_leftHalf : Category := m_step
def m_rightHalf : Category := m_lift
def m_octLeft : Category := act m_rightHalf m_ij
def m_octRight : Category := act m_rightHalf m_ji
def m_octDefect : Category := parallel m_octLeft m_octRight
def m_nextDefect : Category := parallel (act m_leftHalf m_octLeft) (act m_leftHalf m_octRight)
def m_jkSign : Category := m_jLow
def m_kjSign : Category := m_kHigh
def m_kkSign : Category := m_kLow
def m_jjSign : Category := m_jHigh
def m_sedLeft : Category := parallel m_jkSign m_kjSign
def m_sedRight : Category := parallel m_kkSign («rule_0_¬» m_jjSign)
def m_sedCancellation : Category := parallel m_sedLeft m_sedRight
def m_towerDefects : Category := parallel m_octDefect (parallel m_nextDefect m_sedCancellation)
def m_geometry : Category :=
  parallel (parallel m_hamiltonSigns m_orderMatters) (parallel m_hurwitz m_towerDefects)
def m_commutesThrough : Category := m_1
def m_associatesThrough : Category := τ m_commutesThrough
def m_normThrough : Category := τ m_associatesThrough
def m_lastLevels : Category := parallel m_commutesThrough (parallel m_associatesThrough m_normThrough)
def m_firstFailures : Category := τ m_lastLevels
def m_laterLevels : Category := act m_lastLevels m_1
def m_ladder : Category := parallel m_lastLevels m_firstFailures
def m_algebra : Category := parallel m_geometry m_ladder
def m_checkedAt : Category := «rule_0_+» m_6 m_2
def m_provedAt : Category := τ m_checkedAt
def m_reflectedAt : Category := τ m_provedAt
def m_firstSeal : Category := rule_0_S parallel rule_0_s m_checkedAt
def m_secondSeal : Category := τ m_firstSeal
def m_seals : Category := parallel m_firstSeal m_secondSeal
def m_beforeCheck : Category := rule_0_S parallel rule_0_s m_7
def m_literalSeals : Category := parallel (parallel m_8 m_9) (parallel m_9 m_10)
def m_structure : Category := parallel m_forms (parallel m_symmetries (parallel m_before m_after))
def m_logical : Category := parallel m_polarity (parallel m_frontier m_evolution)
def m_staged : Category :=
  parallel m_stageOrder (parallel m_reflections (parallel (parallel m_hotel m_roomPair) m_seals))
def m_FTN : Category :=
  parallel m_structure (parallel m_logical (parallel m_staged (parallel m_arithmetic m_algebra)))
def m_ordered : Category := sequence m_lift m_step
def m_advanced : Category := τ m_ordered
def m_reversed : Category := «rule_0_¬» m_advanced
def m_inPlace : Category := sequence m_dualLift m_dualStep
def m_opposite : Category := «rule_0_¬» m_ordered
def m_orientation : Category := parallel m_inPlace m_opposite
def m_branches : Category := parallel (parallel m_advanced m_reversed) m_orientation
def m_firstTurn : Category := parallel m_tickLift m_evolveLift
def m_secondTurn : Category := τ m_firstTurn
def m_Motion : Category := parallel m_firstTurn m_secondTurn
def «m_○» : Category := m_step
def m_ψ : Category := act m_lift «m_○»
def m_V : Category := act m_copy «m_○»
def m_coupled : Category := act m_lift m_V
def m_otherOrder : Category := act m_copy m_ψ
def m_twoShells : Category := act m_ψ m_V
def m_atRoot : Category := act «m_○» m_ψ
def m_atLeaves : Category := act m_ψ «m_○»
def m_nextVacuum : Category := τ m_ψ
def rule_0_paceTwice (near : Category) : Category := rule_0_M (act m_I near)
def rule_0_paceOnce (near : Category) : Category := act (rule_0_M m_I) near
def m_oneStep : Category := τ m_I
def rule_0_clockInside (near : Category) : Category := τ (act m_I near)
def rule_0_clockOutside (near : Category) : Category := act m_oneStep near
def m_innerTick : Category := rule_0_clockInside m_lift
def m_outerTick : Category := rule_0_clockOutside m_lift
def m_clockProbe : Category := parallel m_innerTick m_outerTick
def m_bc : Category := «rule_0_≫» m_I m_I
def m_bcd : Category := «rule_0_≫» m_bc m_I
def m_longCut : Category := «rule_0_≫» m_I m_bcd
def m_shortCut : Category := «rule_0_≫₃» m_I m_bc m_I
def m_nowBoth : Category := parallel (act m_longCut m_0) (act m_shortCut m_0)
def m_globalBoth : Category := parallel (act (τ m_longCut) m_0) (act (τ m_shortCut) m_0)
def m_longLocal : Category := «rule_0_≫» m_I (τ m_bcd)
def m_shortLocal : Category := «rule_0_≫₃» m_I (τ m_bc) m_I
def m_localBoth : Category := parallel (act m_longLocal m_0) (act m_shortLocal m_0)
def rule_0_forkDeep (near : Category) : Category := τ (act near m_lift)
def rule_0_forkShallow (near : Category) : Category := act (τ near) m_lift
def rule_0_forkHigher (kira : Category → Category) : Category := τ (τ (kira m_lift))
def m_forkInside : Category := rule_0_forkDeep m_I
def m_forkOutside : Category := rule_0_forkShallow m_I
def m_forkProbe : Category := parallel m_forkInside m_forkOutside
def m_pastCopy : Category := act m_copy m_selfDual
def m_pastLeaves : Category := act m_leaves m_selfDual
def rule_0_straight (kira l m : Category → Category) (near : Category) : Category := kira (l (m near))
def rule_1_straight (kira : Category → Category) (l : Category → Category → Category)
    (m near : Category) : Category :=
  kira (l m near)
def rule_2_straight (kira : Category → Category → Category) (l : Category)
    (m : Category → Category) (near : Category) : Category :=
  kira l (m near)
def rule_3_straight (kira : Category → Category → Category) (l : Category → Category)
    (m near : Category) : Category :=
  kira (l m) near
def rule_4_straight (kira : Category → Category → Category → Category) (l m near : Category) : Category :=
  kira l m near
def rule_0_crossed (kira l m : Category → Category) (near : Category) : Category := kira (m (l near))
def rule_1_crossed (kira : Category → Category) (l : Category)
    (m : Category → Category → Category) (near : Category) : Category :=
  kira (m l near)
def rule_2_crossed (kira : Category → Category → Category) (l : Category → Category)
    (m near : Category) : Category :=
  kira m (l near)
def rule_3_crossed (kira : Category → Category → Category) (l : Category)
    (m : Category → Category) (near : Category) : Category :=
  kira (m l) near
def rule_4_crossed (kira : Category → Category → Category → Category) (l m near : Category) : Category :=
  kira m l near
def rule_0_together (near : Category) : Category := rule_3_straight parallel pile near (pile near)
def rule_1_together (near : Category) : Category := rule_2_straight parallel (pile near) pile near
def rule_0_apart (near : Category) : Category := rule_3_crossed parallel (pile near) pile near
def rule_1_apart (near : Category) : Category := rule_2_crossed parallel pile near (pile near)
def rule_0_observe (kira l : Category → Category) (m : Category) : Category :=
  parallel (kira (l m)) (parallel (kira (τ (l m))) (kira (l (τ m))))
def rule_1_observe (kira : Category → Category → Category) (l m : Category) : Category :=
  parallel (kira l m) (parallel (kira (τ l) m) (kira l (τ m)))
def rule_0_reverseAct (l m : Category) : Category := act m l
def m_naturalOrder : Category := rule_1_observe act m_0 m_0
def m_naturalReverse : Category := rule_1_observe rule_0_reverseAct m_0 m_0
def m_liftOrder : Category := rule_1_observe act m_lift m_I
def m_liftReverse : Category := rule_1_observe rule_0_reverseAct m_lift m_I
def m_paceOne : Category := rule_0_observe «rule_0_[1]» rule_0_s m_0
def m_paceTwo : Category := rule_0_observe «rule_0_[1]» «rule_0_[2]» m_0
def rule_0_storedScale (near : Category) : Category := sequence («rule_0_[2]» near) m_I
def rule_0_run (near : Category) : Category := act near m_I
def m_beforeRun : Category := rule_0_observe «rule_0_[1]» rule_0_storedScale m_0
def m_afterRun : Category := rule_0_observe rule_0_run rule_0_storedScale m_0
def m_ToN : Category := parallel m_FTN (parallel m_branches m_Motion)
def rule_0_samples (f : Category → Category) (x : Category) : Category :=
  parallel (f x) (parallel (f (τ x)) (f (τ (τ x))))
def m_meeting : Category :=
  parallel (rule_0_samples rule_0_run m_storedIdentity) (rule_0_samples rule_0_run m_oneStep)

end N.Source

/-! ## Polarized witnesses

These are the Chu operations of the archived argument.
The structural forms of N and the operations on evidence have different types.
In particular the comparison of a guard with evolution requires a strict gap. -/
namespace FTN.Chu
universe u

structure Object where
  Pos : Type u
  Neg : Type u
  clash : Pos → Neg → Empty

theorem exclusion (X : Object) (p : X.Pos) (r : X.Neg) : False :=
  (X.clash p r).elim

structure Hom (X Y : Object.{u}) where
  forward : X.Pos → Y.Pos
  backward : Y.Neg → X.Neg
  exchange : ∀ p r, Y.clash (forward p) r = X.clash p (backward r)

variable {X Y Z W : Object.{u}}

def identity (X : Object) : Hom X X := ⟨id, id, fun _ _ => rfl⟩

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun p => g.forward (f.forward p), fun r => f.backward (g.backward r),
   fun p r => (g.exchange (f.forward p) r).trans (f.exchange p (g.backward r))⟩

theorem composition (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    compose (identity X) f = f ∧ compose f (identity Y) = f ∧
    compose (compose f g) h = compose f (compose g h) := ⟨rfl, rfl, rfl⟩

def dual (X : Object) : Object := ⟨X.Neg, X.Pos, fun r p => X.clash p r⟩

def transpose (f : Hom X Y) : Hom (dual Y) (dual X) :=
  ⟨f.backward, f.forward, fun r p => (f.exchange p r).symm⟩

theorem contravariant (f : Hom X Y) (g : Hom Y Z) :
    dual (dual X) = X ∧ transpose (transpose f) = f ∧
    transpose (compose f g) = compose (transpose g) (transpose f) :=
  ⟨rfl, rfl, rfl⟩

def truth : Object.{u} := ⟨PUnit, PEmpty, fun _ e => nomatch e⟩

def tensor (X Y : Object.{u}) : Object :=
  ⟨X.Pos × Y.Pos, X.Neg ⊕ Y.Neg,
   fun p => Sum.elim (X.clash p.1) (Y.clash p.2)⟩

def choice (X Y : Object.{u}) := dual (tensor (dual X) (dual Y))

-- Both forward and backward components are required to round-trip.
structure Iso (X Y : Object.{u}) where
  toHom : Hom X Y
  inv : Hom Y X
  posLeft : ∀ x, inv.forward (toHom.forward x) = x
  posRight : ∀ y, toHom.forward (inv.forward y) = y
  negLeft : ∀ r, toHom.backward (inv.backward r) = r
  negRight : ∀ r, inv.backward (toHom.backward r) = r

-- Truth has witnesses and no refutations at every universe level.
theorem closure :
    (¬ Nonempty (Hom truth.{u} (dual truth))) ∧
    Nonempty (Hom (dual truth.{u}) truth) ∧ dual truth.{u} ≠ truth :=
  ⟨fun ⟨f⟩ => PEmpty.elim (f.forward PUnit.unit),
   ⟨⟨PEmpty.elim, PEmpty.elim, fun e => PEmpty.elim e⟩⟩,
   fun h => PEmpty.elim (cast (congrArg Object.Pos h.symm) PUnit.unit)⟩

-- Each witness carries a type at the previous level, as in the source proof.
def lift (X : Object.{u}) : Object.{u+1} :=
  ⟨Type u × X.Pos, Type u × X.Neg, fun p r => X.clash p.2 r.2⟩

def mapLift (f : Hom X Y) : Hom (lift X) (lift Y) :=
  ⟨fun p => (p.1, f.forward p.2), fun r => (r.1, f.backward r.2),
   fun p r => f.exchange p.2 r.2⟩

theorem liftDual (X : Object) : lift (dual X) = dual (lift X) := rfl

theorem liftEvidence (X : Object) :
    (Nonempty (lift X).Pos ↔ Nonempty X.Pos) ∧
    (Nonempty (lift X).Neg ↔ Nonempty X.Neg) :=
  ⟨⟨fun ⟨p⟩ => ⟨p.2⟩, fun ⟨p⟩ => ⟨(X.Pos, p)⟩⟩,
   ⟨fun ⟨r⟩ => ⟨r.2⟩, fun ⟨r⟩ => ⟨(X.Neg, r)⟩⟩⟩

theorem downward (X : Object) (h : ¬ Nonempty (lift X).Neg) : ¬ Nonempty X.Neg :=
  fun hx => h ((liftEvidence X).2.mpr hx)

-- The old guarded modality factors as tensor with a strict comparison.
def gate (s t : Nat) : Object.{u} :=
  ⟨ULift.{u} (PLift (s < t)), ULift.{u} (PLift (¬ s < t)),
   fun p r => False.elim (r.down.down p.down.down)⟩

def later (s t : Nat) (X : Object.{u}) := tensor (gate.{u} s t) X

variable {s t : Nat}

def withGap (h : s < t) (A : Type u) (a : A) : (gate.{u} s t).Pos × A :=
  (⟨⟨h⟩⟩, a)

def readGap (h : s < t) (A : Type u) : (gate.{u} s t).Neg ⊕ A → A
  | .inl r => False.elim (r.down.down h)
  | .inr a => a

theorem gapRoundTrip (h : s < t) {A : Type u} (a : (gate.{u} s t).Neg ⊕ A) :
    Sum.inr (readGap h A a) = a := by
  cases a with
  | inl r => exact False.elim (r.down.down h)
  | inr => rfl

-- When the gap is open, the extra positive evidence is unique and the
-- extra refutation is impossible. Both disappear without losing information.
def dualLater (h : s < t) (X : Object.{u}) :
    Iso (dual (later s t X)) (later s t (dual X)) :=
  ⟨⟨fun r => withGap h X.Neg (readGap h X.Neg r),
     fun p => withGap h X.Pos (readGap h X.Pos p),
     fun r p => (X.clash (readGap h X.Pos p) (readGap h X.Neg r)).elim⟩,
   ⟨fun r => Sum.inr r.2, fun p => Sum.inr p.2, fun _ _ => rfl⟩,
   gapRoundTrip h, fun _ => rfl, fun _ => rfl, gapRoundTrip h⟩

theorem closedGate (h : ¬ s < t) (X : Object) :
    ¬ Nonempty (Hom (dual (later s t X)) (later s t (dual X))) :=
  fun ⟨f⟩ => h (f.forward (.inl ⟨⟨h⟩⟩)).1.down.down

theorem dualLaterIff (s t : Nat) (X : Object) :
    Nonempty (Iso (dual (later s t X)) (later s t (dual X))) ↔ s < t := by
  constructor
  · rintro ⟨e⟩
    exact (Nat.lt_or_ge s t).elim id (fun h =>
      False.elim (closedGate (Nat.not_lt_of_ge h) X ⟨e.toHom⟩))
  · exact fun h => ⟨dualLater h X⟩

-- Syntax preserves the parallel form under †. In this semantics the dual
-- of tensor is choice. Identifying the two loses a refutation branch.
theorem dualTensorObstruction :
    ¬ Nonempty (Iso (dual (tensor truth.{u} truth)) (tensor (dual truth) (dual truth))) := by
  rintro ⟨e⟩
  let l : (tensor (dual truth.{u}) (dual truth)).Neg := .inl PUnit.unit
  let r : (tensor (dual truth.{u}) (dual truth)).Neg := .inr PUnit.unit
  have same : e.toHom.backward l = e.toHom.backward r := by
    change (_ : PUnit.{u+1} × PUnit.{u+1}) = _
    exact Subsingleton.elim _ _
  have eq : l = r := (e.negRight l).symm.trans
    ((congrArg e.inv.backward same).trans (e.negRight r))
  have bad : true = false := congrArg (Sum.elim (fun _ => true) (fun _ => false)) eq
  cases bad

-- The obstruction occurs already on a single parallel pair in `N.Source`.
-- Exchanging tensor and choice is the valid De Morgan law.
theorem deMorgan (X Y : Object.{u}) : dual (tensor X Y) = choice (dual X) (dual Y) := rfl

theorem noUniformTensor (read : N.Category → Object.{u})
    (yes : read .construct = truth)
    (flip : ∀ x, read (N.dual x) = dual (read x))
    (both : ∀ x y, read (.parallel x y) = tensor (read x) (read y)) : False := by
  have h := flip (.parallel .construct .construct)
  change read (.parallel (N.dual .construct) (N.dual .construct)) = _ at h
  rw [both, both, flip, yes] at h
  have invertible {A B : Object.{u}} (e : A = B) : Nonempty (Iso A B) := by
    cases e
    exact ⟨⟨identity A, identity A, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  exact dualTensorObstruction (invertible h.symm)

-- Hold both readings of the same parallel tree. Each coordinate contains
-- a full evidence object. Reversal exchanges the readings and dualizes each.
abbrev Readings := Object.{u} × Object.{u}

def reverseReadings (x : Readings.{u}) : Readings.{u} := (dual x.2, dual x.1)

def readParallel (x y : Readings.{u}) : Readings.{u} :=
  (tensor x.1 y.1, choice x.2 y.2)

theorem parallelReversal (x y : Readings.{u}) :
    reverseReadings (readParallel x y) =
      readParallel (reverseReadings x) (reverseReadings y) := rfl

-- Once the first reading is tensor, respecting † forces the other reading.
theorem parallelForced (p : Readings.{u} → Readings.{u} → Readings.{u})
    (first : ∀ x y, (p x y).1 = tensor x.1 y.1)
    (flip : ∀ x y, reverseReadings (p x y) = p (reverseReadings x) (reverseReadings y))
    (x y : Readings.{u}) : p x y = readParallel x y := by
  have back := (congrArg Prod.fst (flip x y)).trans
    (first (reverseReadings x) (reverseReadings y))
  exact Prod.ext (first x y) (congrArg dual back)


def pair := choice truth.{u} truth

def swap : Hom pair.{u} pair :=
  ⟨Sum.swap, id, fun _ r => PEmpty.elim r.1⟩

theorem distinctTypes : PUnit.{u+1} ≠ PEmpty.{u+1} :=
  fun eq => PEmpty.elim (cast eq PUnit.unit)

structure Operations where
  top : Object.{u}
  negate : Object.{u} → Object.{u}
  combine : Object.{u} → Object.{u} → Object.{u}
  chain : ∀ {A B C : Object.{u}}, Hom A B → Hom B C → Hom A C
  raise : Object.{u} → Object.{u+1}
  guard : Nat → Nat → Object.{u} → Object.{u}

def reference : Operations := ⟨truth, dual, tensor, compose, lift, later⟩

-- Agreement means equality at every input, with no assumption of function
-- extensionality or of uniqueness outside the specified operations.
structure Agrees (a b : Operations.{u}) : Prop where
  top : a.top = b.top
  negate : ∀ X, a.negate X = b.negate X
  combine : ∀ X Y, a.combine X Y = b.combine X Y
  chain : ∀ {X Y Z : Object.{u}} (f : Hom X Y) (g : Hom Y Z), a.chain f g = b.chain f g
  raise : ∀ X, a.raise X = b.raise X
  guard : ∀ s t X, a.guard s t X = b.guard s t X

def Checked (a : Operations) := Agrees a reference

theorem referenceChecked : Checked reference.{u} :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem agreement {a b : Operations} (ha : Checked a) (hb : Checked b) : Agrees a b :=
  ⟨ha.top.trans hb.top.symm,
   fun X => (ha.negate X).trans (hb.negate X).symm,
   fun X Y => (ha.combine X Y).trans (hb.combine X Y).symm,
   fun f g => (ha.chain f g).trans (hb.chain f g).symm,
   fun X => (ha.raise X).trans (hb.raise X).symm,
   fun s t X => (ha.guard s t X).trans (hb.guard s t X).symm⟩

def choiceOf (a : Operations) :=
  a.negate (a.combine (a.negate a.top) (a.negate a.top))

def distinct (A : Type u) := ∃ x y : A, x ≠ y

-- Distinguishing observations are weaker than a minimality theorem about
-- every possible presentation of these operations.
structure Separation (a : Operations.{u}) : Prop where
  construction : Nonempty a.top.Pos
  refutation : Nonempty (a.negate a.top).Neg
  alternatives : distinct (choiceOf a).Pos
  composition : ∃ p, swap.{u}.forward p ≠ p ∧ (a.chain swap swap).forward p = p
  lifting : distinct (a.raise a.top).Pos
  advancing : ∀ s, Nonempty (a.guard s (s+1) a.top).Pos ∧
    ¬ Nonempty (Hom (a.guard s (s+1) a.top) (a.guard s s a.top))

theorem separation {a : Operations.{u}} (h : Checked a) : Separation a := by
  constructor
  · rw [h.top]
    exact ⟨PUnit.unit⟩
  · rw [h.negate, h.top]
    exact ⟨PUnit.unit⟩
  · unfold choiceOf
    rw [h.negate, h.combine, h.negate, h.top]
    exact ⟨.inl PUnit.unit, .inr PUnit.unit, fun e => nomatch e⟩
  · rw [h.chain]
    exact ⟨.inl PUnit.unit, (fun e => nomatch e), rfl⟩
  · rw [h.raise, h.top]
    exact ⟨(PUnit, PUnit.unit), (PEmpty, PUnit.unit),
      fun e => distinctTypes (congrArg Prod.fst e)⟩
  · intro s
    rw [h.guard, h.guard, h.top]
    let p := withGap (Nat.lt_succ_self s) truth.{u}.Pos PUnit.unit
    exact ⟨⟨p⟩, fun ⟨f⟩ => Nat.lt_irrefl s (f.forward p).1.down.down⟩

structure Laws : Prop where
  checked : Checked reference.{u}
  unique : ∀ {a b : Operations.{u}}, Checked a → Checked b → Agrees a b
  witnesses : ∀ {a : Operations.{u}}, Checked a → Separation a
  excludes : ∀ (X : Object.{u}), X.Pos → X.Neg → False
  polarized : (¬ Nonempty (Hom truth.{u} (dual truth))) ∧
    Nonempty (Hom (dual truth.{u}) truth) ∧ dual truth.{u} ≠ truth
  category : ∀ {X Y Z W : Object.{u}} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    compose (identity X) f = f ∧ compose f (identity Y) = f ∧
    compose (compose f g) h = compose f (compose g h)
  polarity : ∀ {X Y Z : Object.{u}} (f : Hom X Y) (g : Hom Y Z),
    dual (dual X) = X ∧ transpose (transpose f) = f ∧
    transpose (compose f g) = compose (transpose g) (transpose f)
  liftedPolarity : ∀ X : Object.{u}, lift (dual X) = dual (lift X)
  liftedEvidence : ∀ X : Object.{u},
    (Nonempty (lift X).Pos ↔ Nonempty X.Pos) ∧ (Nonempty (lift X).Neg ↔ Nonempty X.Neg)
  guardedPolarity : ∀ s t (X : Object.{u}),
    Nonempty (Iso (dual (later s t X)) (later s t (dual X))) ↔ s < t
  tensorBoundary :
    ¬ Nonempty (Iso (dual (tensor truth.{u} truth)) (tensor (dual truth) (dual truth)))
  exchange : ∀ X Y : Object.{u}, dual (tensor X Y) = choice (dual X) (dual Y)
  obstruction : ∀ read : N.Category → Object.{u}, read .construct = truth →
    (∀ x, read (N.dual x) = dual (read x)) →
    (∀ x y, read (.parallel x y) = tensor (read x) (read y)) → False
  parallel : ∀ x y : Readings.{u}, reverseReadings (readParallel x y) =
    readParallel (reverseReadings x) (reverseReadings y)
  forced : ∀ p : Readings.{u} → Readings.{u} → Readings.{u},
    (∀ x y, (p x y).1 = tensor x.1 y.1) →
    (∀ x y, reverseReadings (p x y) = p (reverseReadings x) (reverseReadings y)) →
    ∀ x y, p x y = readParallel x y

theorem laws : Laws.{u} :=
  ⟨referenceChecked, agreement, separation, exclusion, closure, composition,
   contravariant, liftDual, liftEvidence, dualLaterIff, dualTensorObstruction,
   deMorgan, noUniformTensor, parallelReversal, parallelForced⟩

end FTN.Chu

/-! ## Constructive arithmetic and polynomial reflection -/
namespace FTN.Arithmetic

-- Arithmetic in naturals. Keep division and prime factorization constructive.
theorem addCancel {c a b : Nat} (h : c + a = c + b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left lt c) h)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left gt c) h.symm)

theorem mulCancel {c a b : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hc)
                  (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) hc)

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem divisorBound {d n : Nat} (hn : 0 < n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact Nat.le_add_left _ _

theorem dvdSum {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, (Nat.mul_add d u v).symm⟩

theorem dvdScale {d a : Nat} (ha : d ∣ a) (k : Nat) : d ∣ a * k := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨u * k, mulAssoc d u k⟩

theorem dvdDiff {d a b : Nat} (ha : d ∣ a) (hab : d ∣ a + b) : d ∣ b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, hv⟩ := hab
  cases d with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add] at hv
    exact ⟨0, hv⟩
  | succ d =>
    have huv := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hv)) (Nat.succ_pos d)
    obtain ⟨w, hw⟩ := Nat.le.dest huv
    rw [← hw, Nat.mul_add] at hv
    exact ⟨w, addCancel hv⟩

structure Division (n d : Nat) where
  q : Nat
  r : Nat
  recombine : n = d * q + r
  smaller : r < d

def divide (d : Nat) (hd : 0 < d) : (n : Nat) → Division n d
  | 0 => ⟨0, 0, rfl, hd⟩
  | n + 1 =>
    let v := divide d hd n
    if e : v.r + 1 = d then
      ⟨v.q + 1, 0, (congrArg Nat.succ v.recombine).trans (congrArg (d * v.q + ·) e), hd⟩
    else
      ⟨v.q, v.r + 1, congrArg Nat.succ v.recombine, Nat.lt_of_le_of_ne v.smaller e⟩

def decideDivides (d n : Nat) : Decidable (d ∣ n) := by
  by_cases hd : d = 0
  · subst d
    by_cases hn : n = 0
    · exact isTrue ⟨0, hn⟩
    · exact isFalse (fun ⟨k, eq⟩ => hn (eq.trans (Nat.zero_mul k)))
  · let v := divide d (Nat.pos_of_ne_zero hd) n
    by_cases hr : v.r = 0
    · exact isTrue ⟨v.q, v.recombine.trans (congrArg (d * v.q + ·) hr)⟩
    · apply isFalse
      intro hn
      have dr : d ∣ v.r := dvdDiff (show d ∣ d * v.q from ⟨v.q, rfl⟩) (v.recombine ▸ hn)
      exact Nat.not_le_of_lt v.smaller (divisorBound (Nat.pos_of_ne_zero hr) dr)

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

-- Search from zero up to a known witness, carrying the failed prefix.
def least (P : Nat → Prop) (test : ∀ i, Decidable (P i)) (n : Nat) :
    Sum {i // P i ∧ ∀ j, j < i → ¬ P j} (PLift (∀ j, j ≤ n → ¬ P j)) := by
  induction n with
  | zero =>
    cases test 0 with
    | isTrue h => exact .inl ⟨0, h, fun j lt => False.elim (Nat.not_succ_le_zero j lt)⟩
    | isFalse h => exact .inr ⟨fun j le => (Nat.eq_zero_of_le_zero le).symm ▸ h⟩
  | succ n ih =>
    cases ih with
    | inl found => exact .inl found
    | inr miss =>
      cases test (n+1) with
      | isTrue h => exact .inl ⟨n+1, h, fun j lt => miss.down j (Nat.le_of_lt_succ lt)⟩
      | isFalse h =>
        apply Sum.inr
        constructor
        intro j le
        rcases Nat.lt_or_eq_of_le le with lt | eq
        · exact miss.down j (Nat.le_of_lt_succ lt)
        · exact eq.symm ▸ h

def primeDivisor (n : Nat) (hn : 1 < n) : {p // Prime p ∧ p ∣ n} := by
  let P := fun i : Nat => 1 < i ∧ i ∣ n
  have test : ∀ i, Decidable (P i) := fun i =>
    let _ : Decidable (i ∣ n) := decideDivides i n
    inferInstanceAs (Decidable (1 < i ∧ i ∣ n))
  cases least P test n with
  | inr miss => exact False.elim (miss.down n (Nat.le_refl _) ⟨hn, 1, (Nat.mul_one n).symm⟩)
  | inl found =>
    refine ⟨found.val, ⟨found.property.1.1, ?_⟩, found.property.1.2⟩
    intro d h
    have hp : 0 < found.val := Nat.lt_trans (Nat.succ_pos 0) found.property.1.1
    rcases Nat.lt_or_eq_of_le (divisorBound hp h) with lt | eq
    · rcases Nat.lt_or_eq_of_le (Nat.pos_of_dvd_of_pos h hp) with gt | one
      · obtain ⟨k, hk⟩ := found.property.1.2
        exact False.elim (found.property.2 d lt ⟨gt, hk.symm ▸ dvdScale h k⟩)
      · exact Or.inl one.symm
    · exact Or.inr eq

-- The two orientations keep both Bézout coefficients in the naturals.
structure Bezout (a b : Nat) where
  g : Nat
  u : Nat
  v : Nat
  left : g ∣ a
  right : g ∣ b
  diff : a * u = b * v + g ∨ b * v = a * u + g

theorem Bezout.greatest {a b : Nat} (z : Bezout a b) (d : Nat)
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ z.g := by
  rcases z.diff with f | r
  · exact dvdDiff (dvdScale hb z.v) (f ▸ dvdScale ha z.u)
  · exact dvdDiff (dvdScale ha z.u) (r ▸ dvdScale hb z.v)

-- Structural recursion on a strict upper bound. Both algorithms compute.
def smallerInputs {P : Nat → Type}
    (step : ∀ n, (∀ m, m < n → P m) → P n) :
    (k : Nat) → ∀ n, n < k → P n
  | 0, n, h => False.elim (Nat.not_succ_le_zero n h)
  | k+1, n, h => step n fun m lt =>
    smallerInputs step k m (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ h))

@[elab_as_elim] def recurse {motive : Nat → Type} (n : Nat)
    (ind : ∀ k, (∀ m, m < k → motive m) → motive k) : motive n :=
  smallerInputs ind (n+1) n (Nat.lt_succ_self _)

def bezout (a b : Nat) : Bezout a b := by
  induction b using recurse generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      exact ⟨a, 1, 0, ⟨1, (Nat.mul_one a).symm⟩, ⟨0, rfl⟩,
             .inl ((Nat.mul_one a).trans (Nat.zero_add a).symm)⟩
    · let d := divide b (Nat.pos_of_ne_zero hb) a
      let z := ih d.r d.smaller b
      refine ⟨z.g, z.v, d.q * z.v + z.u, ?_, z.left, ?_⟩
      · exact Eq.mpr (congrArg (fun k => z.g ∣ k) d.recombine)
          (dvdSum (dvdScale z.left d.q) z.right)
      · have ha : a * z.v = b * (d.q * z.v) + d.r * z.v :=
          (congrArg (· * z.v) d.recombine).trans
            ((addMul _ _ _).trans (congrArg (· + d.r * z.v) (mulAssoc _ _ _)))
        rw [ha, Nat.mul_add b]
        rcases z.diff with f | r
        · right
          rw [f, Nat.add_assoc]
        · left
          rw [r, Nat.add_assoc]

theorem euclid {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  let z := bezout p a
  rcases hp.2 z.g z.left with one | same
  · right
    have pu : p ∣ p * z.u * b := dvdScale (show p ∣ p * z.u from ⟨_,rfl⟩) b
    have av : p ∣ a * z.v * b := by
      rw [mulAssoc, Nat.mul_comm z.v, ← mulAssoc]
      exact dvdScale h z.v
    rcases z.diff with f | r
    · rw [f, one, addMul, Nat.one_mul] at pu
      exact dvdDiff av pu
    · rw [r, one, addMul, Nat.one_mul] at av
      exact dvdDiff pu av
  · exact Or.inl (same ▸ z.right)

def product : List Nat → Nat
  | [] => 1
  | p :: ps => p * product ps

def AllPrime : List Nat → Prop
  | [] => True
  | p :: ps => Prime p ∧ AllPrime ps

def factor (n : Nat) (hn : 0 < n) : {xs // AllPrime xs ∧ product xs = n} := by
  induction n using recurse with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨[], True.intro, one.symm⟩
    · let p := primeDivisor n (Nat.lt_of_le_of_ne hn (Ne.symm one))
      have hp := Nat.lt_trans (Nat.succ_pos 0) p.property.1.1
      let d := divide p.val hp n
      have dr : p.val ∣ d.r := dvdDiff (show p.val ∣ p.val * d.q from ⟨_,rfl⟩)
        (d.recombine ▸ p.property.2)
      have hr : d.r = 0 := by
        by_cases e : d.r = 0
        · exact e
        · exact False.elim (Nat.not_le_of_lt d.smaller (divisorBound (Nat.pos_of_ne_zero e) dr))
      have eq : n = p.val * d.q := d.recombine.trans (congrArg (p.val * d.q + ·) hr)
      have hq : 0 < d.q := Nat.pos_of_ne_zero fun h => Nat.ne_of_lt hn
        (eq.trans (congrArg (p.val * ·) h)).symm
      have lt : d.q < n := Nat.lt_of_lt_of_eq
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul _).symm)
          (Nat.mul_lt_mul_of_pos_right p.property.1.1 hq)) eq.symm
      let rest := ih d.q lt hq
      exact ⟨p.val :: rest.val, ⟨p.property.1, rest.property.1⟩,
             (congrArg (p.val * ·) rest.property.2).trans eq.symm⟩

theorem primeNotOne {p : Nat} (hp : Prime p) (h : p ∣ 1) : False :=
  Nat.not_le_of_lt hp.1 (divisorBound (Nat.succ_pos 0) h)

-- Move a matching prime to the front, accounting for all transpositions.
theorem removePrime {p : Nat} (hp : Prime p) (ys : List Nat) (hy : AllPrime ys)
    (h : p ∣ product ys) :
    ∃ zs, AllPrime zs ∧ product ys = p * product zs ∧ (p :: zs).Perm ys := by
  induction ys with
  | nil => exact False.elim (primeNotOne hp h)
  | cons q qs ih =>
    rcases euclid (a := q) (b := product qs) hp h with divides | rest
    · rcases hy.1.2 _ divides with one | same
      · exact False.elim (Nat.ne_of_lt hp.1 one.symm)
      · subst q
        exact ⟨qs, hy.2, rfl, .refl _⟩
    · obtain ⟨zs, hz, eq, perm⟩ := ih hy.2 rest
      refine ⟨q :: zs, ⟨hy.1, hz⟩, ?_, .trans (.swap q p zs) (.cons q perm)⟩
      change q * product qs = p * (q * product zs)
      rw [eq, ← mulAssoc, Nat.mul_comm q p, mulAssoc]

theorem unique (xs ys : List Nat) (hx : AllPrime xs) (hy : AllPrime ys)
    (eq : product xs = product ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons q qs => exact False.elim (primeNotOne hy.1 ⟨product qs, eq⟩)
  | cons p ps ih =>
    obtain ⟨zs, hz, ey, perm⟩ := removePrime hx.1 ys hy ⟨_, eq.symm⟩
    have hp := Nat.lt_trans (Nat.succ_pos 0) hx.1.1
    exact .trans (.cons p (ih zs hx.2 hz (mulCancel hp (eq.trans ey)))) perm

-- One permutation argument accounts for reordering factors, variables and
-- summands. Soundness does not depend on the sorting order being canonical.
def fold {A : Type} (op : Nat → Nat → Nat) (unit : Nat) (value : A → Nat) :
    List A → Nat
  | [] => unit
  | a :: xs => op (value a) (fold op unit value xs)

theorem foldPerm {A : Type} (op : Nat → Nat → Nat) (unit : Nat) (value : A → Nat)
    (swap : ∀ x y z, op x (op y z) = op y (op x z)) {xs ys : List A}
    (h : xs.Perm ys) : fold op unit value xs = fold op unit value ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (op (value a)) ih
  | swap _ _ _ => exact swap _ _ _
  | trans _ _ ih jk => exact ih.trans jk

def multiplicity (p : Nat) := fold Nat.add 0 (fun q => if p = q then 1 else 0)

theorem counts (xs ys : List Nat) (hx : AllPrime xs) (hy : AllPrime ys)
    (eq : product xs = product ys) (p : Nat) : multiplicity p xs = multiplicity p ys :=
  foldPerm _ _ _ Nat.add_left_comm (unique xs ys hx hy eq)

def put {A : Type} (le : A → A → Bool) (x : A) : List A → List A
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: put le x ys

theorem putPerm {A : Type} (le : A → A → Bool) (x : A) (ys : List A) :
    (put le x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact .refl _
    · exact .trans (.cons y ih) (.swap x y ys)

def combine {A : Type} (le : A → A → Bool) : List A → List A → List A
  | [], ys => ys
  | x :: xs, ys => put le x (combine le xs ys)

theorem combineSound {A : Type} (le : A → A → Bool) (op : Nat → Nat → Nat)
    (unit : Nat) (value : A → Nat) (identity : ∀ n, op unit n = n)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (swap : ∀ x y z, op x (op y z) = op y (op x z)) (xs ys : List A) :
    fold op unit value (combine le xs ys) =
      op (fold op unit value xs) (fold op unit value ys) := by
  induction xs with
  | nil => exact (identity _).symm
  | cons x xs ih =>
    exact (foldPerm op unit value swap (putPerm le x (combine le xs ys))).trans
      ((congrArg (op (value x)) ih).trans (assoc _ _ _).symm)

abbrev Mono := List Nat
abbrev Poly := List Mono

def lex : Mono → Mono → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then lex xs ys else decide (x < y)

def evalMono (ρ : Nat → Nat) := fold Nat.mul 1 ρ
def evalPoly (ρ : Nat → Nat) := fold Nat.add 0 (evalMono ρ)
def mulMono : Mono → Mono → Mono := combine (fun x y => decide (x ≤ y))
def addPoly : Poly → Poly → Poly := combine lex

theorem mulMonoSound (ρ : Nat → Nat) (x y : Mono) :
    evalMono ρ (mulMono x y) = evalMono ρ x * evalMono ρ y := by
  apply combineSound _ _ _ _ Nat.one_mul mulAssoc
  intro a b c
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]

theorem addPolySound (ρ : Nat → Nat) (x y : Poly) :
    evalPoly ρ (addPoly x y) = evalPoly ρ x + evalPoly ρ y :=
  combineSound _ _ _ _ Nat.zero_add Nat.add_assoc Nat.add_left_comm x y

def scale (x : Mono) : Poly → Poly
  | [] => []
  | y :: ys => addPoly [mulMono x y] (scale x ys)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, ys => addPoly (scale x ys) (mulPoly xs ys)

theorem scaleSound (ρ : Nat → Nat) (x : Mono) (ys : Poly) :
    evalPoly ρ (scale x ys) = evalMono ρ x * evalPoly ρ ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [scale, addPolySound, ih]
    change evalMono ρ (mulMono x y) + _ = _ * (evalMono ρ y + evalPoly ρ ys)
    rw [mulMonoSound, Nat.mul_add]

theorem mulPolySound (ρ : Nat → Nat) (xs ys : Poly) :
    evalPoly ρ (mulPoly xs ys) = evalPoly ρ xs * evalPoly ρ ys := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [mulPoly, addPolySound, ih, scaleSound]
    exact (addMul _ _ _).symm

inductive Expr where
  | zero | one | var (i : Nat)
  | add (x y : Expr)
  | mul (x y : Expr)

def eval (ρ : Nat → Nat) : Expr → Nat
  | .zero => 0
  | .one => 1
  | .var i => ρ i
  | .add x y => eval ρ x + eval ρ y
  | .mul x y => eval ρ x * eval ρ y

def norm : Expr → Poly
  | .zero => []
  | .one => [[]]
  | .var i => [[i]]
  | .add x y => addPoly (norm x) (norm y)
  | .mul x y => mulPoly (norm x) (norm y)

theorem normSound (ρ : Nat → Nat) (e : Expr) : evalPoly ρ (norm e) = eval ρ e := by
  induction e with
  | zero | one => rfl
  | var i => exact Nat.mul_one _
  | add x y hx hy => rw [norm, eval, addPolySound, hx, hy]
  | mul x y hx hy => rw [norm, eval, mulPolySound, hx, hy]

theorem semiringReflection {x y : Expr} (h : norm x = norm y) (ρ : Nat → Nat) :
    eval ρ x = eval ρ y :=
  (normSound ρ x).symm.trans ((congrArg (evalPoly ρ) h).trans (normSound ρ y))

-- The identity input recovers the acting number in each Cayley map.
structure Cayley (op : Nat → Nat → Nat) : Prop where
  compose : ∀ a b x, op (op a b) x = op a (op b x)
  reflect : ∀ a b, (∀ x, op a x = op b x) → a = b

theorem cayley (op : Nat → Nat → Nat) (unit : Nat) (law : ∀ n, op n unit = n)
    (assoc : ∀ a b x, op (op a b) x = op a (op b x)) : Cayley op :=
  ⟨assoc, fun a b h => (law a).symm.trans ((h unit).trans (law b))⟩

structure Laws : Prop where
  addCancel : ∀ c a b : Nat, c + a = c + b → a = b
  mulCancel : ∀ c a b : Nat, 0 < c → c * a = c * b → a = b
  division : ∀ n d, 0 < d → ∃ q r : Nat, n = d * q + r ∧ r < d
  divisibility : ∀ d n : Nat, d ∣ n ∨ ¬ d ∣ n
  divisor : ∀ n : Nat, 1 < n → ∃ p, Prime p ∧ p ∣ n
  gcd : ∀ a b, ∃ z : Bezout a b, ∀ d : Nat, d ∣ a → d ∣ b → d ∣ z.g
  euclid : ∀ p a b : Nat, Prime p → p ∣ a * b → p ∣ a ∨ p ∣ b
  existence : ∀ n : Nat, 0 < n → ∃ xs, AllPrime xs ∧ product xs = n
  uniqueness : ∀ xs ys, AllPrime xs → AllPrime ys → product xs = product ys →
    xs.Perm ys ∧ ∀ p, multiplicity p xs = multiplicity p ys
  plus : Cayley Nat.add
  times : Cayley Nat.mul
  normalization : ∀ ρ x, evalPoly ρ (norm x) = eval ρ x
  reflection : ∀ x y, norm x = norm y → ∀ ρ, eval ρ x = eval ρ y

theorem synthesis : Laws where
  addCancel := fun _ _ _ h => addCancel h
  mulCancel := fun _ _ _ h => mulCancel h
  division := fun n d hd => let z := divide d hd n; ⟨z.q, z.r, z.recombine, z.smaller⟩
  divisibility := fun d n => match decideDivides d n with
    | .isTrue h => .inl h
    | .isFalse h => .inr h
  divisor := fun n h => let p := primeDivisor n h; ⟨p.val, p.property⟩
  gcd := fun a b => ⟨bezout a b, (bezout a b).greatest⟩
  euclid := fun _ _ _ h => euclid h
  existence := fun n h => let xs := factor n h; ⟨xs.val, xs.property⟩
  uniqueness := fun xs ys hx hy eq => ⟨unique xs ys hx hy eq, counts xs ys hx hy eq⟩
  plus := cayley _ 0 Nat.add_zero Nat.add_assoc
  times := cayley _ 1 Nat.mul_one mulAssoc
  normalization := normSound
  reflection := fun _ _ h => semiringReflection h

end FTN.Arithmetic

/-! ## Strictly later certificates

The object language has six arithmetic claims and one reflection constructor.
A claim of consistency names only a source stage. Its meaning is determined by
that stage's own judgment. Lean checks this model of reflection externally.
The construction gives no stage a proof of its own consistency. -/

namespace FTN.Stages

-- The finite and infinite hotels. Rooms (n+1) adds one distinguished point.
def Rooms : Nat → Type
  | 0 => Empty
  | n + 1 => Unit ⊕ Rooms n

structure Iso (A B : Type) where
  f : A → B
  g : B → A
  left : ∀ x, g (f x) = x
  right : ∀ y, f (g y) = y

def hotel : Iso (Unit ⊕ Nat) Nat where
  f := fun | .inl _ => 0 | .inr n => n + 1
  g := fun | 0 => .inl () | n + 1 => .inr n
  left := by intro x; cases x <;> rfl
  right := by intro n; cases n <;> rfl

-- Delete r. If r is a room in the tail, move the head into the vacancy.
def delete {A : Type} (r x : Unit ⊕ A) (h : x ≠ r) : A :=
  match x, r with
  | .inr a, _ => a
  | .inl _, .inr a => a
  | .inl _, .inl _ => False.elim (h rfl)

theorem delete_injective {A : Type} (r x y : Unit ⊕ A) (hx : x ≠ r) (hy : y ≠ r) :
    delete r x hx = delete r y hy → x = y := by
  cases r with
  | inl u =>
    cases x with
    | inl _ => exact (hx rfl).elim
    | inr a =>
      cases y with
      | inl _ => exact (hy rfl).elim
      | inr b => exact fun h => congrArg Sum.inr h
  | inr z =>
    cases x <;> cases y
    · exact fun _ => rfl
    · exact fun h => (hy (congrArg Sum.inr h.symm)).elim
    · exact fun h => (hx (congrArg Sum.inr h)).elim
    · exact fun h => congrArg Sum.inr h

theorem finite_no_embedding (n : Nat) (f : (Unit ⊕ Rooms n) → Rooms n)
    (inj : ∀ x y, f x = f y → x = y) : False := by
  induction n with
  | zero => exact Empty.elim (f (.inl ()))
  | succ n ih =>
    have away (x : Rooms (n + 1)) : f (.inr x) ≠ f (.inl ()) :=
      fun h => nomatch inj _ _ h
    apply ih (fun x => delete (f (.inl ())) (f (.inr x)) (away x))
    intro x y h
    exact Sum.inr.inj (inj _ _ (delete_injective _ _ _ (away x) (away y) h))

theorem finite_no_hotel (n : Nat) (e : Iso (Unit ⊕ Rooms n) (Rooms n)) : False :=
  finite_no_embedding n e.f fun x y h =>
    (e.left x).symm.trans ((congrArg e.g h).trans (e.left y))

-- The only stability used here is decidability of an individual Boolean test.
theorem collapse (check : Nat → Bool) (h : ¬ ¬ ∀ n, check n = true) (n : Nat) :
    check n = true := by
  cases e : check n with
  | true => rfl
  | false => exact (h fun yes => Bool.false_ne_true (e.symm.trans (yes n))).elim

-- Both diagonals use the same argument. Only the fixed-point-free map changes.
theorem escape {A : Type _} (f : A → A → Bool) : ¬ N.Covers f := by
  intro onto
  obtain ⟨b, h⟩ := N.lawvere f onto Bool.not
  cases b <;> cases h

inductive Atom where
  | absurd
  | equation (a b : Bool)
  | pi01 (check : Nat → Bool)
  | diagonal (f : Nat → Nat → Bool)
  | finiteHotel (n : Nat)
  | infiniteHotel

def Holds : Atom → Prop
  | .absurd => False
  | .equation a b => a = b
  | .pi01 check => ∀ n, check n = true
  | .diagonal f => N.Covers f
  | .finiteHotel n => Nonempty (Iso (Unit ⊕ Rooms n) (Rooms n))
  | .infiniteHotel => Nonempty (Iso (Unit ⊕ Nat) Nat)

-- Each introduction rule states its own evidence. In particular, no finite
-- prefix of successful tests introduces an unbounded Π₁ claim.
inductive Evidence : Atom → Prop where
  | refl (x : Bool) : Evidence (.equation x x)
  | pi01 {f} (h : ¬ ¬ ∀ n, f n = true) : Evidence (.pi01 f)
  | diagonal {f} (h : N.Covers f) : Evidence (.diagonal f)
  | finite {n} (e : Iso (Unit ⊕ Rooms n) (Rooms n)) : Evidence (.finiteHotel n)
  | infinite (e : Iso (Unit ⊕ Nat) Nat) : Evidence .infiniteHotel

theorem read {a} : Evidence a → Holds a := by
  intro p
  cases p with
  | refl => rfl
  | pi01 h => exact collapse _ h
  | diagonal h => exact h
  | finite e | infinite e => exact ⟨e⟩

inductive History : Nat → Atom → Prop where
  | here {t a} (p : Evidence a) : History t a
  | inheritAt {t a} (p : History t a) : History (t + 1) a

theorem readHistory {t a} (p : History t a) : Holds a := by
  induction p with
  | here p => exact read p
  | inheritAt _ h => exact h

inductive Claim where
  | arithmetic (a : Atom)
  | consistent (source : Nat)

abbrev Judgment := Nat → Claim → Prop

-- Consistency and non-explosion have separate witnesses. Even if the claim
-- of absurdity is absent, the concrete false equation must be absent too.
def Safe (D : Judgment) (s : Nat) :=
  ¬ D s (.arithmetic .absurd) ∧ ¬ D s (.arithmetic (.equation true false))

def Truth (D : Judgment) : Claim → Prop
  | .arithmetic a => Holds a
  | .consistent s => Safe D s

-- First construct the reference derivation without any recursion on truth.
def Derives (t : Nat) : Claim → Prop
  | .arithmetic a => History t a
  | .consistent s =>
      s < t ∧ ¬ History s .absurd ∧ ¬ History s (.equation true false)

theorem safeAt (s : Nat) : Safe Derives s :=
  ⟨fun p => readHistory p, fun p => Bool.false_ne_true (Eq.symm (readHistory p))⟩

structure Candidate where
  proof : Judgment
  admit : Judgment
  reflect : Nat → Claim
  advance : Nat → Nat → Bool

-- Require only local rules of other implementations. Atomic inheritance
-- reads the preceding stage. Reflection reads the two source judgments.
def Step (v : Candidate) (t : Nat) : Claim → Prop
  | .arithmetic a => Evidence a ∨ (match t with
      | 0 => False
      | k + 1 => v.proof k (.arithmetic a))
  | .consistent s => v.advance s t = true ∧ Safe v.proof s

structure Checked (v : Candidate) : Prop where
  rule : ∀ t c, v.proof t c ↔ Step v t c
  publicProof : ∀ t c, v.admit t c ↔ v.proof t c
  source : ∀ s, v.reflect s = .consistent s
  clock : ∀ s t, v.advance s t = true ↔ s < t

def reference : Candidate := ⟨Derives, Derives, .consistent, fun s t => decide (s < t)⟩

theorem reference_checked : Checked reference where
  rule := by
    intro t c
    cases c with
    | arithmetic a =>
      constructor
      · intro p
        change History t a at p
        cases p with
        | here e => exact Or.inl e
        | inheritAt p => exact Or.inr p
      · intro p
        cases p with
        | inl e => exact History.here e
        | inr h =>
          cases t with
          | zero => exact False.elim h
          | succ k => exact History.inheritAt h
    | consistent s =>
      exact and_congr ⟨fun h => decide_eq_true h, of_decide_eq_true⟩ Iff.rfl
  publicProof := fun _ _ => Iff.rfl
  source := fun _ => rfl
  clock := fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩

variable {v w : Candidate}

-- A unique derivability relation follows by induction, including both
-- directions on all claims. No uniqueness of implementation code is needed.
theorem atomic {v : Candidate} (h : Checked v) (t : Nat) (a : Atom) :
    v.proof t (.arithmetic a) ↔ History t a := by
  induction t with
  | zero => exact (h.rule _ _).trans (reference_checked.rule 0 (.arithmetic a)).symm
  | succ t ih =>
    exact (h.rule _ _).trans ((or_congr Iff.rfl ih).trans
      (reference_checked.rule (t + 1) (.arithmetic a)).symm)

theorem safe (h : Checked v) (s : Nat) : Safe v.proof s :=
  ⟨fun p => (safeAt s).1 ((atomic h s _).mp p),
   fun p => (safeAt s).2 ((atomic h s _).mp p)⟩

theorem strict (h : Checked v) (s t : Nat) : v.proof t (.consistent s) ↔ s < t :=
  (h.rule _ _).trans ⟨fun p => (h.clock s t).mp p.1,
    fun gap => ⟨(h.clock s t).mpr gap, safe h s⟩⟩

theorem agreement (h : Checked v) (t : Nat) (c : Claim) :
    v.proof t c ↔ Derives t c := by
  cases c with
  | arithmetic a => exact atomic h t a
  | consistent s => exact (strict h s t).trans (strict reference_checked s t).symm

theorem admission (h : Checked v) (t : Nat) (c : Claim) :
    v.admit t c ↔ Derives t c := (h.publicProof t c).trans (agreement h t c)

theorem equivalent (hv : Checked v) (hw : Checked w) (t : Nat) (c : Claim) :
    v.admit t c ↔ w.admit t c := (admission hv t c).trans (admission hw t c).symm

theorem sound (h : Checked v) (t : Nat) (c : Claim) : v.proof t c → Truth v.proof c := by
  cases c with
  | arithmetic a => exact fun p => readHistory ((atomic h t a).mp p)
  | consistent s => exact fun _ => safe h s

theorem admitted (h : Checked v) (t : Nat) (c : Claim) : v.admit t c → Truth v.proof c :=
  fun p => sound h t c ((h.publicProof t c).mp p)

theorem publicSafe (h : Checked v) (t : Nat) : Safe v.admit t :=
  ⟨fun p => (safe h t).1 ((h.publicProof t _).mp p),
   fun p => (safe h t).2 ((h.publicProof t _).mp p)⟩

theorem allLater (h : Checked v) (s t : Nat) : v.admit t (v.reflect s) ↔ s < t := by
  rw [h.source s]
  exact (h.publicProof t _).trans (strict h s t)

-- Inheritance also preserves certificates issued by earlier stages.
theorem inheritProof (h : Checked v) (s t : Nat) (le : s ≤ t) (c : Claim) :
    v.proof s c → v.proof t c := by
  intro p
  cases c with
  | arithmetic a =>
    apply (atomic h t a).mpr
    have d := (atomic h s a).mp p
    induction le with
    | refl => exact d
    | step _ ih => exact History.inheritAt ih
  | consistent r => exact (strict h r t).mpr (Nat.lt_of_lt_of_le ((strict h r s).mp p) le)

theorem pi01 (h : Checked v) (s : Nat) (check : Nat → Bool) :
    v.admit s (.arithmetic (.pi01 check)) ↔ ∀ n, check n = true :=
  ⟨admitted h s _, fun tests => (admission h s _).mpr
    (History.here (.pi01 (fun reject => reject tests)))⟩

-- This sharpening explains what actually grows. The arithmetic part of
-- this particular calculus is available immediately. Reflection is strict.
theorem staticArithmetic (h : Checked v) (s t : Nat) (a : Atom) :
    v.admit s (.arithmetic a) ↔ v.admit t (.arithmetic a) := by
  have now (k : Nat) : History k a ↔ Evidence a := by
    constructor
    · intro p
      induction p with
      | here e => exact e
      | inheritAt _ ih => exact ih
    · exact History.here
  exact (admission h s _).trans ((now s).trans ((now t).symm.trans (admission h t (.arithmetic a)).symm))

-- Exactly the new certificates in the interval [s,t) distinguish the two
-- stages. This also covers reversed and equal endpoints (empty intervals).
theorem newTickets (h : Checked v) (s t : Nat) (c : Claim) :
    (v.admit t c ∧ ¬ v.admit s c) ↔ ∃ r, c = v.reflect r ∧ s ≤ r ∧ r < t := by
  constructor
  · intro p
    cases c with
    | arithmetic a => exact (p.2 ((staticArithmetic h t s a).mp p.1)).elim
    | consistent r =>
      have a : v.admit t (v.reflect r) := (h.source r).symm ▸ p.1
      have b : ¬ v.admit s (v.reflect r) := (h.source r).symm ▸ p.2
      exact ⟨r, (h.source r).symm, Nat.le_of_not_lt (fun lt => b ((allLater h r s).mpr lt)),
        (allLater h r t).mp a⟩
  · rintro ⟨r, rfl, lo, hi⟩
    exact ⟨(allLater h r t).mpr hi, fun p => Nat.not_lt_of_ge lo ((allLater h r s).mp p)⟩

theorem strictDifference (h : Checked v) (s t : Nat) :
    v.admit t (v.reflect s) ↔ ∃ c, v.admit t c ∧ ¬ v.admit s c := by
  constructor
  · exact fun p => ⟨v.reflect s, p, fun q => Nat.lt_irrefl s ((allLater h s s).mp q)⟩
  · rintro ⟨c, fresh⟩
    obtain ⟨_, _, lo, hi⟩ := (newTickets h s t c).mp fresh
    exact (allLater h s t).mpr (Nat.lt_of_le_of_lt lo hi)

structure Consequences (v : Candidate) : Prop where
  proofs : ∀ t c, v.proof t c ↔ Derives t c
  tickets : ∀ t c, v.admit t c ↔ Derives t c
  valid : ∀ t c, v.proof t c → Truth v.proof c
  internalSafe : ∀ s, Safe v.proof s
  publicSafe : ∀ s, Safe v.admit s
  guard : ∀ s t, v.admit t (v.reflect s) ↔ s < t
  noEarly : ∀ s t, t ≤ s → ¬ v.proof t (v.reflect s)
  next : ∀ s, v.advance s (s+1) = true ∧ v.proof (s+1) (v.reflect s)
  inherited : ∀ s t, s ≤ t → ∀ c, v.proof s c → v.proof t c
  stable : ∀ s t a, v.admit s (.arithmetic a) ↔ v.admit t (.arithmetic a)
  growth : ∀ s t c, (v.admit t c ∧ ¬ v.admit s c) ↔ ∃ r, c = v.reflect r ∧ s ≤ r ∧ r < t
  difference : ∀ s t, v.admit t (v.reflect s) ↔ ∃ c, v.admit t c ∧ ¬ v.admit s c
  verified : ∀ s check, v.admit s (.arithmetic (.pi01 check)) ↔ ∀ n, check n = true
  frontier : ∀ s f, ¬ v.admit s (.arithmetic (.diagonal f))
  finite : ∀ s n, ¬ v.admit s (.arithmetic (.finiteHotel n))
  infinite : ∀ s, v.admit s (.arithmetic .infiniteHotel)

theorem consequences (h : Checked v) : Consequences v where
  proofs := agreement h
  tickets := admission h
  valid := sound h
  internalSafe := safe h
  publicSafe := publicSafe h
  guard := allLater h
  noEarly := fun s t le p => Nat.not_lt_of_ge le
    ((allLater h s t).mp ((h.publicProof t _).mpr p))
  next := fun s => ⟨(h.clock s _).mpr (Nat.lt_succ_self s),
    (h.publicProof _ _).mp ((allLater h s _).mpr (Nat.lt_succ_self s))⟩
  inherited := inheritProof h
  stable := staticArithmetic h
  growth := newTickets h
  difference := strictDifference h
  verified := pi01 h
  frontier := fun s f p => escape f (admitted h s _ p)
  finite := fun s n p => (show Nonempty _ from admitted h s _ p).elim (finite_no_hotel n)
  infinite := fun s => (admission h s _).mpr (History.here (.infinite hotel))

theorem synthesis : ∃ v : Candidate, Checked v ∧ Consequences v :=
  ⟨reference, reference_checked, consequences reference_checked⟩

-- A control case. Erasing the gap preserves truth and admits self-certification.
-- Thus soundness alone cannot establish the stage discipline.
def early (t : Nat) : Claim → Prop
  | .arithmetic a => History t a
  | .consistent s => Safe Derives s
def unguarded : Candidate := { reference with proof := early, admit := early }

theorem earlySound (t : Nat) (c : Claim) : early t c → Truth early c := by
  cases c with
  | arithmetic _ => exact readHistory
  | consistent s => exact fun _ => safeAt s

theorem earlySelf (s : Nat) : unguarded.admit s (unguarded.reflect s) := safeAt s

theorem rejectUnguarded : ¬ Checked unguarded :=
  fun h => Nat.lt_irrefl 0 ((allLater h 0 0).mp (earlySelf 0))

theorem rejectUnsound (v : Candidate) (s : Nat) (p : v.proof s (.arithmetic .absurd)) :
    ¬ Checked v := fun h => (safe h s).1 p

theorem rejectUnchecked (v : Candidate) (s : Nat) (p : v.admit s (.arithmetic .absurd)) :
    ¬ Checked v := fun h => (publicSafe h s).1 p

end FTN.Stages

/-! ## Which requirements determine the staged judgments?

A candidate here is any relation on stages and the existing claims.
We fix the meanings of the claims. We do not assume the verifier rules,
the clock test, an implementation, or even a procedure for finding proofs.
The semantic completeness below means eventual admission of each true
claim in this fragment. It does not require a stage containing every truth.

The six requirements characterize one relation (`exactCharacterization`).
The six counterexamples show independence for this choice of properties.
`maximalIff` gives another characterization of the same relation.
-/
namespace FTN.Stages.Checklist

def Sound (D : Judgment) := ∀ t c, D t c → Truth D c

def Complete (D : Judgment) := ∀ c, Truth D c → ∃ t, D t c

def Persistent (D : Judgment) := ∀ s t, s ≤ t → ∀ c, D s c → D t c

def NoSelf (D : Judgment) := ∀ s, ¬ D s (.consistent s)

-- Strict growth at each successor is stronger than unbounded growth.
def Grows (D : Judgment) := ∀ s, ∃ c, D (s+1) c ∧ ¬ D s c

-- The arithmetic fragment is available at every stage on equal terms.
def Stable (D : Judgment) := ∀ s t a, D s (.arithmetic a) → D t (.arithmetic a)

-- These next two properties are consequences to test.
def Later (D : Judgment) := ∀ s, ∃ t, s < t ∧ D t (.consistent s)

def Extensible (D : Judgment) := ∀ s, ∃ t, s < t ∧ ∃ c, D t c ∧ ¬ D s c

def Same (D E : Judgment) := ∀ t c, D t c ↔ E t c

def EventuallySame (D E : Judgment) := ∀ c, (∃ t, D t c) ↔ ∃ t, E t c

structure Requirements (D : Judgment) : Prop where
  sound : Sound D
  complete : Complete D
  persistent : Persistent D
  noSelf : NoSelf D
  grows : Grows D
  stable : Stable D

theorem Sound.safe {D} (h : Sound D) (s : Nat) : Safe D s :=
  ⟨h s (.arithmetic .absurd), fun p =>
    Bool.false_ne_true (Eq.symm (h s (.arithmetic (.equation true false)) p))⟩

variable {D E : Judgment}

/-- The semantic premise already supplies the evidence needed by the six
    atomic rules. In particular a universal test needs a proof for every n. -/
theorem evidenceOfTruth (a : Atom) : Holds a → Evidence a := by
  cases a with
  | absurd => exact False.elim
  | equation x y =>
    intro e
    exact (show x = y from e) ▸ Evidence.refl x
  | pi01 f => exact fun p => .pi01 (fun h => h p)
  | diagonal f => exact Evidence.diagonal
  | finiteHotel n => exact fun h => Nonempty.elim h Evidence.finite
  | infiniteHotel => exact fun h => Nonempty.elim h Evidence.infinite

theorem arithmeticAt (t : Nat) (a : Atom) : Derives t (.arithmetic a) ↔ Holds a :=
  ⟨fun h => readHistory h, fun p => History.here (evidenceOfTruth a p)⟩

theorem certificateAt (t s : Nat) : Derives t (.consistent s) ↔ s < t :=
  ⟨fun p => p.1, fun lt => ⟨lt, safeAt s⟩⟩

-- A stage is nontrivial if at least one claim is missing. This says
-- nothing about a rule allowing arbitrary conclusions under a hypothesis.
theorem Sound.nontrivial (h : Sound D) (s : Nat) : ∃ c, ¬ D s c :=
  ⟨.arithmetic (.equation true false), (h.safe s).2⟩

theorem Persistent.noEarly (p : Persistent D) (n : NoSelf D) {s t : Nat}
    (h : D t (.consistent s)) : s < t :=
  Nat.lt_of_not_ge (fun le => n s (p t s le _ h))

-- Eventual completeness supplies a certificate. Persistence lets us
-- exhibit it strictly later even when it was already available earlier.
theorem later (a : Sound D) (b : Complete D) (p : Persistent D) : Later D := by
  intro s
  obtain ⟨t,h⟩ := b (.consistent s) (a.safe s)
  exact ⟨s+t+1, Nat.lt_succ_of_le (Nat.le_add_right _ _),
    p t _ (Nat.le_succ_of_le (Nat.le_add_left _ _)) _ h⟩

theorem extensible (h : Later D) (n : NoSelf D) : Extensible D := by
  intro s
  obtain ⟨t,lt,c⟩ := h s
  exact ⟨t,lt,.consistent s,c,n s⟩

theorem openAtEveryStage (a : Sound D) (n : NoSelf D) (s : Nat) :
    ∃ c, Truth D c ∧ ¬ D s c :=
  ⟨.consistent s, a.safe s, n s⟩

-- With soundness the safety claims all have the same meaning across
-- histories. The truth of an arithmetic claim never depended on D.
theorem truthAgreement (a : Sound D) (b : Sound E) (c : Claim) :
    Truth D c ↔ Truth E c := by
  cases c with
  | arithmetic _ => exact Iff.rfl
  | consistent s => exact ⟨fun _ => b.safe s, fun _ => a.safe s⟩

theorem sameEventually (a : Sound D) (b : Complete D) (u : Sound E) (v : Complete E) :
    EventuallySame D E := by
  intro c
  constructor
  · rintro ⟨t,p⟩
    exact v c ((truthAgreement a u c).mp (a t c p))
  · rintro ⟨t,p⟩
    exact b c ((truthAgreement a u c).mpr (u t c p))

-- The order on stages can itself be read from strict changes in admission.
theorem recoverOrder (p : Persistent D) (g : Grows D) (s t : Nat) :
    s < t ↔ ∃ c, D t c ∧ ¬ D s c := by
  constructor
  · intro lt
    obtain ⟨c,h,fresh⟩ := g s
    exact ⟨c,p (s+1) t lt c h,fresh⟩
  · rintro ⟨c,h,fresh⟩
    exact Nat.lt_of_not_ge (fun le => fresh (p t s le c h))

/-- Any new claim at step s+1 must be a certificate. It cannot concern
    stage s+1 or any later stage. Inductively every earlier certificate
    was already available at s. Only the certificate for s remains. -/
theorem nextCertificate (p : Persistent D) (n : NoSelf D) (g : Grows D)
    (b : Stable D) (s : Nat) : D (s+1) (.consistent s) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    obtain ⟨c,now,fresh⟩ := g s
    cases c with
    | arithmetic a => exact False.elim (fresh (b (s+1) s a now))
    | consistent r =>
      have rs : r ≤ s := Nat.le_of_lt_succ (p.noEarly n now)
      have sr : s ≤ r := Nat.le_of_not_lt (fun lt => fresh (p (r+1) s lt _ (ih r lt)))
      exact Nat.le_antisymm rs sr ▸ now

theorem clock (p : Persistent D) (n : NoSelf D) (g : Grows D)
    (b : Stable D) (s t : Nat) : D t (.consistent s) ↔ s < t :=
  ⟨p.noEarly n, fun lt => p (s+1) t lt _ (nextCertificate p n g b s)⟩

/-- No clock, arithmetic rules or reference implementation enter the
    hypotheses. The fixed claim vocabulary and its truth conditions do. -/
theorem characterize (h : Requirements D) : Same D Derives := by
  intro t c
  cases c with
  | arithmetic a =>
    refine Iff.trans ?_ (arithmeticAt t a).symm
    constructor
    · exact h.sound t (.arithmetic a)
    · intro ha
      obtain ⟨s,p⟩ := h.complete (.arithmetic a) ha
      exact h.stable s t a p
  | consistent s =>
    exact (clock h.persistent h.noSelf h.grows h.stable s t).trans (certificateAt t s).symm

theorem meets (e : Same D Derives) : Requirements D where
  sound := by
    intro t c p
    cases c with
    | arithmetic a => exact (arithmeticAt t a).mp ((e t _).mp p)
    | consistent s =>
      exact ⟨fun h => (safeAt s).1 ((e s _).mp h),fun h => (safeAt s).2 ((e s _).mp h)⟩
  complete := by
    intro c q
    cases c with
    | arithmetic a => exact ⟨0,(e 0 _).mpr ((arithmeticAt 0 a).mpr q)⟩
    | consistent s => exact ⟨s+1,(e _ _).mpr ((certificateAt _ s).mpr (Nat.lt_succ_self s))⟩
  persistent := by
    intro s t le c p
    apply (e t c).mpr
    have q := (e s c).mp p
    cases c with
    | arithmetic a => exact (arithmeticAt t a).mpr ((arithmeticAt s a).mp q)
    | consistent r => exact (certificateAt t r).mpr (Nat.lt_of_lt_of_le ((certificateAt s r).mp q) le)
  noSelf s p := Nat.lt_irrefl s ((certificateAt s s).mp ((e s _).mp p))
  grows s := ⟨.consistent s,(e _ _).mpr ((certificateAt _ s).mpr (Nat.lt_succ_self s)),
    fun p => Nat.lt_irrefl s ((certificateAt s s).mp ((e s _).mp p))⟩
  stable s t a p := (e t _).mpr ((arithmeticAt t a).mpr ((arithmeticAt s a).mp ((e s _).mp p)))

theorem exactCharacterization : Requirements D ↔ Same D Derives :=
  ⟨characterize, meets⟩

theorem realized : Requirements Derives := meets (fun _ _ => Iff.rfl)

theorem checked {v : Candidate} (h : Checked v) :
    Requirements v.proof ∧ Requirements v.admit :=
  ⟨meets (agreement h),meets (admission h)⟩

/-! ### A second way to identify the same judgment

What is the largest set of admissions consistent with soundness,
persistence and exclusion of self-certification? Inclusion compares
the same claim at the same stage. This is a question about relations.
A greatest relation need not have an effective decision procedure.
-/

def Admissible (D : Judgment) := Sound D ∧ Persistent D ∧ NoSelf D

def Included (D E : Judgment) := ∀ t c, D t c → E t c

def Maximal (D : Judgment) :=
  Admissible D ∧ ∀ E, Admissible E → Included D E → Included E D

theorem upperBound (h : Admissible D) : Included D Derives := by
  intro t c p
  cases c with
  | arithmetic a => exact (arithmeticAt t a).mpr (h.1 t _ p)
  | consistent s => exact (certificateAt t s).mpr (h.2.1.noEarly h.2.2 p)

theorem maximalIff : Maximal D ↔ Requirements D := by
  constructor
  · rintro ⟨h,m⟩
    have lo := upperBound h
    have hi := m Derives ⟨realized.sound,realized.persistent,realized.noSelf⟩ lo
    exact meets (fun t c => ⟨lo t c,hi t c⟩)
  · intro h
    exact ⟨⟨h.sound,h.persistent,h.noSelf⟩,
      fun _ a _ t c p => (characterize h t c).mpr (upperBound a t c p)⟩

/-! ### How can a finite checklist be exhaustive?

Choose the universe of candidates and the equivalence independently of
the checklist. Fix a candidate that passes, ruling out vacuous uniqueness.
Every property of this candidate that respects the equivalence follows
for all passing candidates exactly when they are unique up to equivalence.
For the converse it suffices to test one invariant, membership in the
equivalence class of the witness. This is a semantic characterization.
It supplies no enumeration of properties or decision procedure.
-/

section
variable {X : Type u} {R : X → X → Prop} {P : X → Prop} {x : X}

def Invariant (R : X → X → Prop) (Q : X → Prop) :=
  ∀ a b, R a b → Q a → Q b

def Unique (R : X → X → Prop) (P : X → Prop) :=
  ∀ a b, P a → P b → R a b

def Exhaustive (R : X → X → Prop) (P : X → Prop) (x : X) :=
  ∀ Q, Invariant R Q → Q x → ∀ y, P y → Q y

theorem uniqueIffExhaustive (r : Equivalence R) (witness : P x) :
    Unique R P ↔ Exhaustive R P x := by
  constructor
  · exact fun u _ inv q y h => inv x y (u x y witness h) q
  · intro e a b ha hb
    have inv : Invariant R (R x) := fun _ _ ab xa => r.trans xa ab
    have all := e (R x) inv (r.refl x)
    exact r.trans (r.symm (all a ha)) (all b hb)

end

theorem sameEquivalence : Equivalence Same :=
  ⟨fun _ _ _ => Iff.rfl, fun e t c => (e t c).symm,
   fun e f t c => (e t c).trans (f t c)⟩

theorem unique : Unique Same Requirements :=
  fun _ _ d e t c => (characterize d t c).trans (characterize e t c).symm

theorem exhaustive : Exhaustive Same Requirements Derives :=
  (uniqueIffExhaustive sameEquivalence realized).mp unique

/-! ### Independence

Each witness below satisfies the other five clauses. The delayed model
also has arbitrarily late growth. Its first two stages agree. Without
stable arithmetic, an arithmetic discovery can occupy that first step.
These tests range over all judgments, before imposing `Checked`.
-/
namespace Examples

def system (A : Nat → Atom → Prop) (B : Nat → Nat → Prop) (t : Nat) : Claim → Prop
  | .arithmetic a => A t a
  | .consistent s => B s t

variable {A : Nat → Atom → Prop} {B : Nat → Nat → Prop}

theorem sound (read : ∀ t a, A t a → Holds a) : Sound (system A B)
  | t, .arithmetic a => read t a
  | _, .consistent s => fun _ =>
    ⟨read s .absurd, fun p => Bool.false_ne_true (Eq.symm (read s _ p))⟩

theorem complete (atom : ∀ a, Holds a → ∃ t, A t a) (cert : ∀ s, ∃ t, B s t) :
    Complete (system A B)
  | .arithmetic a => atom a
  | .consistent s => fun _ => cert s

theorem persistent (atom : ∀ s t, s ≤ t → ∀ a, A s a → A t a)
    (cert : ∀ s t, s ≤ t → ∀ r, B r s → B r t) : Persistent (system A B)
  | s, t, h, .arithmetic a => atom s t h a
  | s, t, h, .consistent r => cert s t h r

theorem grows : Grows (system A (· < ·)) :=
  fun s => ⟨.consistent s, Nat.lt_succ_self s, Nat.lt_irrefl s⟩

def delayed (s t : Nat) := s + 1 < t

theorem eventually (s : Nat) : ∃ t, delayed s t := ⟨s + 2, Nat.lt_succ_self _⟩

theorem irreflexive : NoSelf (system A delayed) :=
  fun s => Nat.not_lt_of_ge (Nat.le_succ s)

end Examples

section
open Examples

theorem withoutSound : ∃ D, ¬ Sound D ∧ Complete D ∧ Persistent D ∧ NoSelf D ∧
    Grows D ∧ Stable D :=
  ⟨system (fun _ _ => True) (· < ·), fun h => h 0 (.arithmetic .absurd) trivial,
    complete (fun _ _ => ⟨0, trivial⟩) (fun s => ⟨s + 1, Nat.lt_succ_self s⟩),
    persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.lt_of_lt_of_le h le),
    Nat.lt_irrefl, grows, fun _ _ _ => id⟩

theorem withoutComplete : ∃ D, Sound D ∧ ¬ Complete D ∧ Persistent D ∧ NoSelf D ∧
    Grows D ∧ Stable D :=
  ⟨system (fun _ _ => False) (· < ·), Examples.sound (fun _ _ => False.elim),
    fun h => (h (.arithmetic (.equation true true)) rfl).elim fun _ p => p,
    persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.lt_of_lt_of_le h le),
    Nat.lt_irrefl, grows, fun _ _ _ => id⟩

theorem withoutPersistent : ∃ D, Sound D ∧ Complete D ∧ ¬ Persistent D ∧ NoSelf D ∧
    Grows D ∧ Stable D :=
  ⟨system (fun _ => Holds) (· ≠ ·), Examples.sound (fun _ _ => id),
    complete (fun _ h => ⟨0, h⟩) (fun s => ⟨s + 1, Nat.ne_of_lt (Nat.lt_succ_self s)⟩),
    fun h => h 0 1 (Nat.zero_le _) (.consistent 1) (fun e => nomatch e) rfl,
    fun _ h => h rfl, fun s => ⟨.consistent s, Nat.ne_of_lt (Nat.lt_succ_self s),
      fun h => h rfl⟩, fun _ _ _ => id⟩

theorem withoutNoSelf : ∃ D, Sound D ∧ Complete D ∧ Persistent D ∧ ¬ NoSelf D ∧
    Grows D ∧ Stable D :=
  ⟨system (fun _ => Holds) (· ≤ ·), Examples.sound (fun _ _ => id),
    complete (fun _ h => ⟨0, h⟩) (fun s => ⟨s, Nat.le_refl s⟩),
    persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.le_trans h le),
    fun h => h 0 (Nat.le_refl 0),
    fun s => ⟨.consistent (s + 1), Nat.le_refl _, Nat.not_succ_le_self s⟩,
    fun _ _ _ => id⟩

theorem withoutGrows : ∃ D, Sound D ∧ Complete D ∧ Persistent D ∧ NoSelf D ∧
    ¬ Grows D ∧ Stable D ∧ Extensible D := by
  refine ⟨system (fun _ => Holds) delayed, Examples.sound (fun _ _ => id),
    complete (fun _ h => ⟨0, h⟩) eventually,
    persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.lt_of_lt_of_le h le),
    irreflexive, ?_, fun _ _ _ => id,
    fun s => ⟨s + 2, Nat.lt_succ_of_lt (Nat.lt_succ_self _), .consistent s,
      Nat.lt_succ_self _, irreflexive (A := fun _ => Holds) s⟩⟩
  intro h
  obtain ⟨c, p, q⟩ := h 0
  cases c with
  | arithmetic _ => exact q p
  | consistent s => exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le s)) p

theorem withoutStable : ∃ D, Sound D ∧ Complete D ∧ Persistent D ∧ NoSelf D ∧
    Grows D ∧ ¬ Stable D := by
  refine ⟨system (fun t a => 0 < t ∧ Holds a) delayed, Examples.sound (fun _ _ h => h.2),
    complete (fun _ h => ⟨1, Nat.lt_succ_self 0, h⟩) eventually,
    persistent (fun _ _ le _ h => ⟨Nat.lt_of_lt_of_le h.1 le, h.2⟩)
      (fun _ _ le _ h => Nat.lt_of_lt_of_le h le), irreflexive, ?_,
    fun h => Nat.lt_irrefl 0 (h 1 0 (.equation true true) ⟨Nat.lt_succ_self 0, rfl⟩).1⟩
  intro s
  cases s with
  | zero => exact ⟨.arithmetic (.equation true true), ⟨Nat.lt_succ_self 0, rfl⟩,
      fun h => Nat.lt_irrefl 0 h.1⟩
  | succ s => exact ⟨.consistent s, Nat.lt_succ_self _, Nat.lt_irrefl _⟩

end

-- Even including later certification and unbounded growth leaves the
-- stage of first admission undetermined. Both histories below still
-- agree on everything that eventually appears.
theorem timingUnderdetermined :
    ∃ D, Sound D ∧ Complete D ∧ Persistent D ∧ NoSelf D ∧ Stable D ∧
      Later D ∧ Extensible D ∧ EventuallySame D Derives ∧ ¬ Same D Derives := by
  obtain ⟨D,a,b,p,n,g,k,x⟩ := withoutGrows
  exact ⟨D,a,b,p,n,k,later a b p,x,sameEventually a b realized.sound realized.complete,
    fun e => g (meets e).grows⟩

end FTN.Stages.Checklist

/-! ### Minimal checklists for the fixed claim language

In addition to the six original requirements, allow later certification,
unbounded growth and the saturation clause of maximality. Saturation
ranges over rivals. It makes no claim that D itself is admissible.
-/
namespace FTN.Stages.Checklist

def Saturated (D : Judgment) := ∀ E, Admissible E → Included E D

theorem saturatedIff {D} : Saturated D ↔ Included Derives D :=
  ⟨fun h => h _ ⟨realized.sound,realized.persistent,realized.noSelf⟩,
   fun h _ a t c p => h t c (upperBound a t c p)⟩

namespace Menu

structure Pick where
  sound : Bool
  complete : Bool
  persistent : Bool
  noSelf : Bool
  grows : Bool
  stable : Bool
  later : Bool
  extensible : Bool
  saturated : Bool
  deriving DecidableEq

def Pass (m : Pick) (D : Judgment) :=
  (m.sound → Sound D) ∧ (m.complete → Complete D) ∧
  (m.persistent → Persistent D) ∧ (m.noSelf → NoSelf D) ∧
  (m.grows → Grows D) ∧ (m.stable → Stable D) ∧
  (m.later → Later D) ∧ (m.extensible → Extensible D) ∧
  (m.saturated → Saturated D)

def Determines (m : Pick) := ∀ D, Pass m D → Same D Derives

abbrev Basis (m : Pick) : Prop :=
  m.sound ∧ m.persistent ∧ m.noSelf ∧
  (m.saturated ∨ (m.complete ∧ m.grows ∧ m.stable))

variable {D : Judgment} {m : Pick}

theorem passes (m : Pick) (e : Same D Derives) : Pass m D := by
  have h := meets e
  have l := later h.sound h.complete h.persistent
  exact ⟨fun _ => h.sound, fun _ => h.complete, fun _ => h.persistent,
    fun _ => h.noSelf, fun _ => h.grows, fun _ => h.stable, fun _ => l,
    fun _ => extensible l h.noSelf, fun _ => saturatedIff.mpr (fun t c => (e t c).mpr)⟩

theorem sufficient (h : Basis m) : Determines m := by
  rintro D ⟨a,b,p,n,g,k,_,_,sat⟩
  obtain ⟨s,r,u,t|⟨c,i,j⟩⟩ := h
  · exact fun x y => ⟨upperBound ⟨a s,p r,n u⟩ x y, saturatedIff.mp (sat t) x y⟩
  · exact characterize ⟨a s,b c,p r,n u,g i,k j⟩

open Examples

theorem extend (g : Grows D) : Extensible D := fun s => ⟨s+1,Nat.lt_succ_self _,g s⟩

theorem cover {A B} (atom : ∀ t a, Holds a → A t a) (cert : ∀ s t, s < t → B s t) :
    Saturated (system A B) := by
  refine saturatedIff.mpr ?_
  intro t c h
  cases c with
  | arithmetic a => exact atom t a ((arithmeticAt t a).mp h)
  | consistent s => exact cert s t ((certificateAt t s).mp h)

theorem necessary (d : Determines m) : Basis m := by
  have req : ∀ D, Pass m D → Requirements D := fun D p => meets (d D p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Decidable.byContradiction
    intro off
    have h := req (system (fun _ _ => True) (· < ·))
      ⟨fun on => (off on).elim, fun _ => complete (fun _ _ => ⟨0,trivial⟩)
        (fun s => ⟨s+1,Nat.lt_succ_self _⟩),
       fun _ => persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.lt_of_lt_of_le h le),
       fun _ => Nat.lt_irrefl, fun _ => grows, fun _ _ _ _ => id,
       fun _ s => ⟨s+1,Nat.lt_succ_self _,Nat.lt_succ_self _⟩,
       fun _ => extend grows, fun _ => cover (fun _ _ _ => trivial) (fun _ _ => id)⟩
    exact h.sound 0 (.arithmetic .absurd) trivial
  · apply Decidable.byContradiction
    intro off
    have g : Grows (system (fun _ => Holds) (· ≠ ·)) :=
      fun s => ⟨.consistent s, Nat.ne_of_lt (Nat.lt_succ_self s),fun h => h rfl⟩
    have h := req (system (fun _ => Holds) (· ≠ ·))
      ⟨fun _ => Examples.sound (fun _ _ => id), fun _ => complete (fun _ h => ⟨0,h⟩)
        (fun s => ⟨s+1,Nat.ne_of_lt (Nat.lt_succ_self s)⟩),
       fun on => (off on).elim, fun _ _ h => h rfl, fun _ => g,fun _ _ _ _ => id,
       fun _ s => ⟨s+1,Nat.lt_succ_self _,Nat.ne_of_lt (Nat.lt_succ_self s)⟩,
       fun _ => extend g, fun _ => cover (fun _ _ => id) (fun _ _ => Nat.ne_of_lt)⟩
    exact h.persistent 0 1 (Nat.zero_le _) (.consistent 1) (fun e => nomatch e) rfl
  · apply Decidable.byContradiction
    intro off
    have g : Grows (system (fun _ => Holds) (· ≤ ·)) :=
      fun s => ⟨.consistent (s+1), Nat.le_refl _,Nat.not_le_of_lt (Nat.lt_succ_self s)⟩
    have h := req (system (fun _ => Holds) (· ≤ ·))
      ⟨fun _ => Examples.sound (fun _ _ => id), fun _ => complete (fun _ h => ⟨0,h⟩)
        (fun s => ⟨s,Nat.le_refl s⟩),
       fun _ => persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.le_trans h le),
       fun on => (off on).elim, fun _ => g,fun _ _ _ _ => id,
       fun _ s => ⟨s+1,Nat.lt_succ_self _,Nat.le_succ _⟩,
       fun _ => extend g, fun _ => cover (fun _ _ => id) (fun _ _ => Nat.le_of_lt)⟩
    exact h.noSelf 0 (Nat.le_refl _)
  · by_cases sat : m.saturated = true
    · exact .inl sat
    refine .inr ⟨?_,?_,?_⟩ <;> apply Decidable.byContradiction <;> intro off
    · have h := req (system (fun _ _ => False) (· < ·))
        ⟨fun _ => Examples.sound (fun _ _ => False.elim), fun on => (off on).elim,
         fun _ => persistent (fun _ _ _ _ => id) (fun _ _ le _ h => Nat.lt_of_lt_of_le h le),
         fun _ => Nat.lt_irrefl, fun _ => grows, fun _ _ _ _ => id,
         fun _ s => ⟨s+1,Nat.lt_succ_self _,Nat.lt_succ_self _⟩,
         fun _ => extend grows, fun on => (sat on).elim⟩
      exact (h.complete (.arithmetic (.equation true true)) rfl).elim fun _ p => p
    · obtain ⟨D,a,b,p,n,g,k,e⟩ := withoutGrows
      exact g (req D ⟨fun _ => a,fun _ => b,fun _ => p,fun _ => n,fun on => (off on).elim,
        fun _ => k,fun _ => later a b p,fun _ => e,fun on => (sat on).elim⟩).grows
    · obtain ⟨D,a,b,p,n,g,k⟩ := withoutStable
      exact k (req D ⟨fun _ => a,fun _ => b,fun _ => p,fun _ => n,fun _ => g,
        fun on => (off on).elim,fun _ => later a b p,fun _ => extend g,
        fun on => (sat on).elim⟩).stable

theorem exactIff : Determines m ↔ Basis m := ⟨necessary,sufficient⟩

def all : List Pick :=
  let bits := [false,true]
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun p =>
  bits.flatMap fun n => bits.flatMap fun g => bits.flatMap fun k =>
  bits.flatMap fun l => bits.flatMap fun e => bits.map fun s => ⟨a,b,p,n,g,k,l,e,s⟩

def size (m : Pick) : Nat :=
  [m.sound,m.complete,m.persistent,m.noSelf,m.grows,m.stable,
   m.later,m.extensible,m.saturated].countP id

def shortest : Pick := ⟨true,false,true,true,false,false,false,false,true⟩

theorem minimum (d : Determines m) : 4 ≤ size m ∧ (size m = 4 ↔ m = shortest) := by
  obtain ⟨a,b,p,n,g,k,l,e,s⟩ := m
  obtain ⟨rfl,rfl,rfl,h⟩ := necessary d
  rcases h with rfl|⟨rfl,rfl,rfl⟩
  · cases b <;> cases g <;> cases k <;> cases l <;> cases e <;> decide
  · cases l <;> cases e <;> cases s <;> decide

def qualified := all.filter (fun m => decide (Basis m))

set_option maxRecDepth 8192 in
theorem counts : all.length = 512 ∧ qualified.length = 36 ∧
    (qualified.filter (fun m => size m ≤ 4)).length = 1 :=
  ⟨rfl,rfl,rfl⟩

end Menu
end FTN.Stages.Checklist

/-! ## Maximality before choosing a clock

Start with arbitrary objects X and a notion of transport R. No order,
numbered stages, syntax, or certificates are supplied. An observation
is any predicate on X. A guarantee of P must imply P here and survive
transport. Which guarantees can we give simultaneously?

The answer recovers the reflexive transitive closure of R. The comparison
uses *all* predicates. A restricted observer might distinguish less.
-/
namespace FTN.Transport

universe u
variable {X : Type u} {R : X → X → Prop} {x y z : X}

inductive Reach (R : X → X → Prop) (x : X) : X → Prop where
  | here : Reach R x x
  | step {y z : X} : Reach R x y → R y z → Reach R x z

theorem Reach.trans (h : Reach R x y) (g : Reach R y z) : Reach R x z := by
  induction g with
  | here => exact h
  | step _ r ih => exact ih.step r

abbrev Observer (X : Type u) := (X → Prop) → X → Prop

def Sound (D : Observer X) := ∀ P x, D P x → P x
def Persistent (R : X → X → Prop) (D : Observer X) :=
  ∀ P x y, R x y → D P x → D P y
def Includes (D E : Observer X) := ∀ P x, E P x → D P x

def Maximal (R : X → X → Prop) (D : Observer X) :=
  Sound D ∧ Persistent R D ∧
  ∀ E, Sound E → Persistent R E → Includes E D → Includes D E

def guarantee (R : X → X → Prop) : Observer X :=
  fun P x => ∀ y, Reach R x y → P y

variable {D : Observer X}

theorem sound (R : X → X → Prop) : Sound (guarantee R) :=
  fun _ x h => h x .here

theorem persistent (R : X → X → Prop) : Persistent R (guarantee R) :=
  fun _ _ _ r h z g => h z ((Reach.here.step r).trans g)

theorem greatest (a : Sound D) (p : Persistent R D) : Includes (guarantee R) D := by
  intro P x d y h
  apply a P y
  induction h with
  | here => exact d
  | step _ r ih => exact p P _ _ r ih

theorem existsMax (R : X → X → Prop) : Maximal R (guarantee R) :=
  ⟨sound R, persistent R, fun _ a p _ => greatest a p⟩

theorem maximalIff : Maximal R D ↔ ∀ P x, D P x ↔ guarantee R P x := by
  constructor
  · rintro ⟨a,p,m⟩
    have g := greatest a p
    exact fun P x => ⟨g P x,m _ (sound R) (persistent R) g P x⟩
  · intro h
    have a : Sound D := fun P x d => sound R P x ((h P x).mp d)
    have p : Persistent R D := fun P x y r d =>
      (h P y).mpr (persistent R P x y r ((h P x).mp d))
    exact ⟨a,p,fun _ b q _ P x d => (h P x).mpr (greatest b q P x d)⟩

-- Once guarantees are known, compare objects by preservation alone.
def Below (D : Observer X) (x y : X) := ∀ P, D P x → D P y

theorem recover (h : Maximal R D) (x y : X) : Below D x y ↔ Reach R x y := by
  have e := maximalIff.mp h
  constructor
  · intro le
    exact h.1 _ y (le (Reach R x) ((e _ x).mpr (fun _ r => r)))
  · intro r P px
    exact (e P y).mpr (fun z g => (e P x).mp px z (r.trans g))

/-- Two choices of transport give the same maximal guarantees exactly
    when they have the same reachability. Even all observations together
    cannot tell a direct step from a path with the same endpoints. -/
theorem sameGuarantees {S : X → X → Prop} {E : Observer X}
    (d : Maximal R D) (e : Maximal S E) :
    (∀ P x, D P x ↔ E P x) ↔ ∀ x y, Reach R x y ↔ Reach S x y := by
  constructor
  · intro same x y
    refine (recover d x y).symm.trans (Iff.trans ?_ (recover e x y))
    exact ⟨fun h P px => (same P y).mp (h P ((same P x).mpr px)),
           fun h P px => (same P y).mpr (h P ((same P x).mp px))⟩
  · intro path P x
    refine (maximalIff.mp d P x).trans (Iff.trans ?_ (maximalIff.mp e P x).symm)
    exact ⟨fun h y r => h y ((path x y).mpr r),fun h y r => h y ((path x y).mp r)⟩

-- The strongest persistent version of "different from x" is "cannot
-- get back to x". This predicate makes sense for any object.
theorem escape (h : Maximal R D) (x y : X) :
    D (fun z => z ≠ x) y ↔ ¬ Reach R y x := by
  refine (maximalIff.mp h _ _).trans ?_
  exact ⟨fun d r => d x r rfl, fun n z r e => n (e ▸ r)⟩

theorem fresh (h : Maximal R D) (x y : X) :
    (∃ P, D P y ∧ ¬ D P x) ↔ ¬ Reach R y x := by
  constructor
  · rintro ⟨P,d,n⟩ r
    exact n ((recover h y x).mpr r P d)
  · intro n
    exact ⟨_,(escape h x y).mpr n,fun d => (escape h x x).mp d .here⟩

-- Soundness alone permits all local truths. With no transport between
-- objects, preservation of all guarantees recovers only equality.
theorem noTransport (h : Maximal (fun _ _ => False) D) (x y : X) :
    Below D x y ↔ x = y := by
  refine (recover h x y).trans ?_
  constructor
  · intro p
    cases p with
    | here => rfl
    | step _ r => exact r.elim
  · rintro rfl
    exact .here

end FTN.Transport

/-! ## What a universe lift adds

We now choose a transport independently of the observations. B can carry
A if there is a partial decoder on B whose outputs include every a in A.
The decoder may ignore extra data. No choice of an encoder is required.
This definition proposes what it means to retain a representation.
Maximality alone cannot choose a transport.

In 2a693e0:PAPER_v2.md §5.1, reflection and universe formation had separate
rules. Section 7.6 tags a witness with a small type. Here the question is
whether the tag gives strictly more capacity, using only this decoder test.
-/
namespace FTN.Capacity
open Transport

universe u v w

def Carries (A : Type u) (B : Type v) :=
  ∃ read : B → Option A, ∀ a, ∃ b, read b = some a

variable {A : Type u} {B : Type v} {C : Type w}

theorem identity (A : Type u) : Carries A A := ⟨some, fun a => ⟨a,rfl⟩⟩

theorem compose (h : Carries A B) (k : Carries B C) : Carries A C := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨fun c => (g c).bind f, ?_⟩
  intro a
  obtain ⟨b,hb⟩ := hf a
  obtain ⟨c,hc⟩ := hg b
  exact ⟨c, (congrArg (fun b => b.bind f) hc).trans hb⟩

-- There is no preferred decoder. Preserving every representable data
-- type is equivalent to the existence of one decoder for A itself.
theorem allData (A B : Type u) :
    Carries A B ↔ ∀ T : Type u, Carries T A → Carries T B :=
  ⟨fun h _ g => compose g h, fun h => h A (identity A)⟩

theorem reach (A B : Type u) : Reach Carries A B ↔ Carries A B := by
  constructor
  · intro h
    induction h with
    | here => exact identity _
    | step _ k ih => exact compose ih k
  · exact fun h => .step .here h

theorem observable {D : Observer (Type u)} (m : Maximal Carries D) (A B : Type u) :
    Below D A B ↔ Carries A B :=
  (recover m A B).trans (reach A B)

/-- The diagonal predicate cannot appear in its own table. -/
theorem diagonal (X : Type u) : ¬ Carries (X → Prop) X := by
  rintro ⟨read,full⟩
  let p := fun x => ¬ (read x).getD (fun _ => False) x
  obtain ⟨x,h⟩ := full p
  have opposite : p x ↔ ¬ p x := by
    change (¬ (read x).getD (fun _ => False) x) ↔ _
    rw [h]
    exact Iff.rfl
  have n : ¬ p x := fun a => opposite.mp a a
  exact n (opposite.mpr n)

/-- No family of small types indexed by a small type can list all small
    types. The counterexample is the predicate type of the entire family.
    Each fiber injects into the disjoint union. We need no decision
    procedure for equality between indices. -/
theorem noSmallFamily (A : Type u) (F : A → Type u) :
    ∃ X : Type u, ∀ a, ¬ ∃ i : X → F a, ∀ x y, i x = i y → x = y := by
  let S := Sigma F
  refine ⟨S → Prop, ?_⟩
  rintro a ⟨i,inj⟩
  let code : (S → Prop) → S := fun p => ⟨a,i p⟩
  have faithful : ∀ p q, code p = code q → p = q :=
    fun p q e => inj p q (eq_of_heq (Sigma.mk.inj e).2)
  let d : S → Prop := fun s => ∃ p, code p = s ∧ ¬ p s
  have n : ¬ d (code d) := by
    rintro ⟨p,hp,x⟩
    have e := congrArg (fun f : S → Prop => f (code d)) (faithful p d hp)
    exact x (Eq.mpr e ⟨p,hp,x⟩)
  exact n ⟨d,rfl,n⟩

theorem noSmallUniverse (A : Type u) : ¬ Carries (Type u) A := by
  rintro ⟨read,full⟩
  let F := fun a => (read a).getD PUnit
  obtain ⟨X,miss⟩ := noSmallFamily A F
  obtain ⟨a,h⟩ := full X
  have e : F a = X := congrArg (fun t : Option (Type u) => t.getD PUnit) h
  have bad := miss a
  rw [e] at bad
  exact bad ⟨id,fun _ _ p => p⟩

-- The ordinary Lean wrapper changes the universe level but preserves
-- every guarantee. This is a control for the tagged lift below.
theorem wrapper (A : Type u) :
    Carries A (ULift.{v} A) ∧ Carries (ULift.{v} A) A :=
  ⟨⟨fun x => some x.down,fun a => ⟨⟨a⟩,rfl⟩⟩,
   ⟨fun a => some ⟨a⟩,fun ⟨a⟩ => ⟨a,rfl⟩⟩⟩

theorem tag (A : Type u) : Carries A (Type u × A) :=
  ⟨fun p => some p.2, fun a => ⟨(A,a),rfl⟩⟩

theorem readTypes (A : Type u) : Carries (Type u) (Type u × A) ↔ Nonempty A := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨p,_⟩ := h A
    exact ⟨p.2⟩
  · rintro ⟨a⟩
    exact ⟨fun p => some p.1,fun X => ⟨(X,a),rfl⟩⟩

theorem tagReversible (A : Type u) : Carries (Type u × A) A ↔ ¬ Nonempty A := by
  constructor
  · exact fun back a => noSmallUniverse A (compose ((readTypes A).mpr a) back)
  · exact fun n => ⟨fun _ => none,fun p => (n ⟨p.2⟩).elim⟩

end FTN.Capacity

/-! ## Recovering strict advance

The single test "can this object carry T?" is already persistent.
Varying T recovers the entire comparison. Every object has a strictly
larger one in its own universe. The Chu lift admits a different, uniform
test, whether every type in the old universe can itself be carried.
-/
namespace FTN.Capacity
open Transport

universe u v
variable {D : Observer (Type u)}

theorem test (h : Maximal Carries D) (T : Type v) (A : Type u) :
    D (Carries T) A ↔ Carries T A := by
  refine ⟨h.1 _ _,fun p => (maximalIff.mp h _ _).mpr ?_⟩
  exact fun B r => compose p ((reach A B).mp r)

theorem testsSuffice (h : Maximal Carries D) (A B : Type u) :
    Below D A B ↔ ∀ T : Type u, D (Carries T) A → D (Carries T) B := by
  constructor
  · exact fun le T => le (Carries T)
  · intro f
    exact (observable h A B).mpr ((allData A B).mpr fun T g =>
      (test h T B).mp (f T ((test h T A).mpr g)))

-- A strict increase is precisely lossless transport with no return
-- decoder. This is a comparison between two objects, with no stage index.
theorem strict (h : Maximal Carries D) (A B : Type u) :
    (Below D A B ∧ ∃ P, D P B ∧ ¬ D P A) ↔ (Carries A B ∧ ¬ Carries B A) :=
  and_congr (observable h A B) ((fresh h A B).trans (not_congr (reach B A)))

-- Including the old carrier explicitly makes its decoder available even
-- for an empty A. No selection of representatives of singleton predicates.
def extend (A : Type u) := A ⊕ (A → Prop)

theorem extension (A : Type u) :
    Carries A (extend A) ∧ Carries (A → Prop) (extend A) :=
  ⟨⟨(fun | .inl a => some a | .inr _ => none),fun a => ⟨.inl a,rfl⟩⟩,
   ⟨(fun | .inl _ => none | .inr p => some p),fun p => ⟨.inr p,rfl⟩⟩⟩

theorem noLast (h : Maximal Carries D) (A : Type u) :
    ∃ B, Below D A B ∧ ¬ Below D B A ∧
      D (Carries (A → Prop)) B ∧ ¬ D (Carries (A → Prop)) A := by
  obtain ⟨old,new⟩ := extension A
  have yes := (test h _ _).mpr new
  have no := fun p => diagonal A ((test h _ _).mp p)
  exact ⟨extend A,(observable h _ _).mpr old,fun back => no (back _ yes),yes,no⟩

-- Distinguish representing the whole universe from representing one of
-- its inhabitants. ULift aligns the Lean types for the comparison.
def LiftLaw (E : Observer (Type (u+1))) (A : Type u) (B : Type (u+1)) :=
  Below E (ULift.{u+1} A) B ∧
  (Below E B (ULift.{u+1} A) ↔ ¬ Nonempty A) ∧
  (E (Carries (Type u)) B ↔ Nonempty A) ∧
  ¬ E (Carries (Type u)) (ULift.{u+1} A)

theorem tagged {E : Observer (Type (u+1))} (h : Maximal Carries E) (A : Type u) :
    LiftLaw E A (Type u × A) := by
  obtain ⟨up,down⟩ := wrapper.{u,u+1} A
  refine ⟨(observable h _ _).mpr (compose down (tag A)), ?_,
    (test h _ _).trans (readTypes A),fun p => noSmallUniverse A (compose ((test h _ _).mp p) down)⟩
  refine (observable h _ _).trans (Iff.trans ?_ (tagReversible A))
  exact ⟨fun back => compose back down, fun back => compose back up⟩

theorem chuLift {E : Observer (Type (u+1))} (h : Maximal Carries E) (X : Chu.Object.{u}) :
    LiftLaw E X.Pos (Chu.lift X).Pos ∧ LiftLaw E X.Neg (Chu.lift X).Neg :=
  ⟨tagged h X.Pos,tagged h X.Neg⟩

end FTN.Capacity

/-! ## Counting changes after deriving strictness

Only here do we number a particular sequence of objects. Any sequence
which preserves all guarantees and adds an observation at each step
gives exactly the old timing rule. The objects need no timestamps.
-/
namespace FTN.Transport

universe u
variable {X : Type u} {R : X → X → Prop} {D : Observer X}

structure Chain (D : Observer X) (f : Nat → X) : Prop where
  keep : ∀ n, Below D (f n) (f (n+1))
  gain : ∀ n, ∃ P, D P (f (n+1)) ∧ ¬ D P (f n)

variable {f : Nat → X}

theorem Chain.compare (h : Chain D f) (s t : Nat) :
    Below D (f s) (f t) ↔ s ≤ t := by
  have keep (i j : Nat) (le : i ≤ j) : Below D (f i) (f j) := by
    induction le with
    | refl => exact fun _ p => p
    | step _ ih => exact fun P p => h.keep _ P (ih P p)
  refine ⟨fun back => Nat.le_of_not_lt ?_,keep s t⟩
  intro lt
  obtain ⟨P,yes,no⟩ := h.gain t
  exact no (back P (keep (t+1) s lt P yes))

theorem Chain.clock (m : Maximal R D) (h : Chain D f) (s t : Nat) :
    D (fun x => x ≠ f s) (f t) ↔ s < t := by
  have e := (recover m (f t) (f s)).symm.trans (h.compare t s)
  exact (escape m _ _).trans ((not_congr e).trans Nat.not_le)

end FTN.Transport

namespace FTN.Capacity
open Transport
universe u

def iterate (A : Type u) : Nat → Type u
  | 0 => A
  | n+1 => extend (iterate A n)

variable {D : Observer (Type u)}

theorem iterates (h : Maximal Carries D) (A : Type u) : Chain D (iterate A) where
  keep n := (observable h _ _).mpr (extension (iterate A n)).1
  gain n := ⟨Carries (iterate A n → Prop),
    (test h _ _).mpr (extension (iterate A n)).2,fun p => diagonal _ ((test h _ _).mp p)⟩

theorem predicateClock (h : Maximal Carries D) (A : Type u) (s t : Nat) :
    D (Carries (iterate A s → Prop)) (iterate A t) ↔ s < t := by
  have path := iterates h A
  have no := fun p => diagonal (iterate A s) ((test h _ _).mp p)
  constructor
  · intro p
    exact Nat.lt_of_not_ge (fun le => no ((path.compare t s).mpr le _ p))
  · intro lt
    exact (path.compare (s+1) t).mpr lt _ ((test h _ _).mpr (extension _).2)

-- Agreement concerns exactly the time of first admission. A larger
-- carrier by itself supplies no proof of the consistency of a calculus.
theorem timing (h : Maximal Carries D) (A : Type u) (s t : Nat) :
    (D (fun X => X ≠ iterate A s) (iterate A t) ↔
      D (Carries (iterate A s → Prop)) (iterate A t)) ∧
    (D (Carries (iterate A s → Prop)) (iterate A t) ↔
      Stages.Derives t (.consistent s)) := by
  have c := predicateClock h A s t
  exact ⟨((iterates h A).clock h s t).trans c.symm,
    c.trans (Stages.Checklist.certificateAt t s).symm⟩

end FTN.Capacity

/-! ## Which conditions are independent of one another?

Fix transport. Separate the demand to include every admissible guarantee
from the demands that our own guarantees be sound and persistent. These
three clauses give exactly maximality. For the very same transport, a
single irreversible step makes all three independent.
-/
namespace FTN.Transport
universe u
variable {X : Type u} {R : X → X → Prop} {D : Observer X}

def Saturated (R : X → X → Prop) (D : Observer X) :=
  ∀ E, Sound E → Persistent R E → Includes D E

theorem three : Maximal R D ↔ Sound D ∧ Persistent R D ∧ Saturated R D := by
  constructor
  · rintro ⟨a,p,m⟩
    have all := m _ (sound R) (persistent R) (greatest a p)
    exact ⟨a,p,fun _ b q P x h => all P x (greatest b q P x h)⟩
  · exact fun ⟨a,p,k⟩ => ⟨a,p,fun E b q _ => k E b q⟩

-- Truth independent of the object is available everywhere. This recovers
-- the old arithmetic stability for any fixed interpretation of arithmetic.
theorem constant (h : Maximal R D) (Q : Prop) (x : X) :
    D (fun _ => Q) x ↔ Q :=
  ⟨h.1 _ _, fun q => (maximalIff.mp h _ _).mpr (fun _ _ => q)⟩

theorem independent {x y : X} (step : R x y) (back : ¬ Reach R y x) :
    (∃ E, ¬ Sound E ∧ Persistent R E ∧ Saturated R E) ∧
    (∃ E, Sound E ∧ ¬ Persistent R E ∧ Saturated R E) ∧
    (∃ E, Sound E ∧ Persistent R E ∧ ¬ Saturated R E) := by
  -- Promise everything, promise all local truths, or promise nothing.
  refine ⟨⟨fun _ _ => True,fun h => h (fun _ => False) x trivial,
            fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩,
          ⟨fun P a => P a,fun _ _ => id,?_,fun _ s _ => s⟩,
          ⟨fun _ _ => False,fun _ _ => False.elim,fun _ _ _ _ => id,?_⟩⟩
  · intro p
    exact p (fun a => ¬ Reach R y a) x y step back .here
  · intro k
    exact k _ (sound R) (persistent R) (fun _ => True) x (fun _ _ => trivial)

end FTN.Transport

namespace FTN.Capacity
open Transport
universe u

-- The three failures occur even within one fixed universe.
theorem independentAt (A : Type u) :
    (∃ E : Observer (Type u), ¬ Sound E ∧ Persistent Carries E ∧ Saturated Carries E) ∧
    (∃ E : Observer (Type u), Sound E ∧ ¬ Persistent Carries E ∧ Saturated Carries E) ∧
    (∃ E : Observer (Type u), Sound E ∧ Persistent Carries E ∧ ¬ Saturated Carries E) :=
  independent (extension A).1 (fun back =>
    diagonal A (compose (extension A).2 ((reach _ _).mp back)))

end FTN.Capacity

/-! ## When does a checklist determine every observable property?

Allow the proposed rules of transport to vary. Two observers agree when
they grant exactly the same guarantees. A property of observers counts
here if it is unchanged by such agreement. We use only the generic
uniqueness lemma from the earlier checklist, with no stages or claims.
-/
namespace FTN.Transport
universe u
variable {X : Type u}

def Agree (D E : Observer X) := ∀ P x, D P x ↔ E P x

def Passes (allows : (X → X → Prop) → Prop) (D : Observer X) :=
  ∃ R, allows R ∧ Maximal R D

-- A permitted rule witnesses that the checklist can actually be met.
-- Direct steps may differ. The reachable pairs must coincide.
theorem exhaustiveIffReachability {allows : (X → X → Prop) → Prop}
    {R : X → X → Prop} (ok : allows R) :
    Stages.Checklist.Exhaustive Agree (Passes allows) (guarantee R) ↔
      ∀ S T, allows S → allows T → ∀ x y, Reach S x y ↔ Reach T x y := by
  have eqv : Equivalence (@Agree X) :=
    ⟨fun _ _ _ => Iff.rfl, fun e P x => (e P x).symm,
      fun e f P x => (e P x).trans (f P x)⟩
  have witness : Passes allows (guarantee R) := ⟨R, ok, existsMax R⟩
  refine (Stages.Checklist.uniqueIffExhaustive eqv witness).symm.trans ?_
  constructor
  · intro unique S T s t
    exact (sameGuarantees (existsMax S) (existsMax T)).mp
      (unique _ _ ⟨S, s, existsMax S⟩ ⟨T, t, existsMax T⟩)
  · rintro paths D E ⟨S,s,d⟩ ⟨T,t,e⟩
    exact (sameGuarantees d e).mpr (paths S T s t)

-- The three requirements alone leave transport free. On two distinct
-- objects, staying put and allowing every move give different answers.
theorem unrestrictedIncomplete {x y : X} (ne : x ≠ y) (R : X → X → Prop) :
    ¬ Stages.Checklist.Exhaustive Agree (Passes (fun _ => True)) (guarantee R) := by
  intro h
  have paths := (exhaustiveIffReachability (allows := fun _ => True)
    (R := R) trivial).mp h
  have path := (paths (fun _ _ => True) (fun _ _ => False) trivial trivial x y).mp
    (.step .here trivial)
  have m := existsMax (X := X) (fun _ _ => False)
  exact ne ((noTransport m x y).mp ((recover m x y).mpr path))

end FTN.Transport

/-! ## Which of the three requirements can be dropped?

Use switches for the original clauses, so that bundling clauses into a
single name cannot change the count. This also covers an empty space.
-/
namespace FTN.Transport
universe u
variable {X : Type u} {R : X → X → Prop}

def Enough (R : X → X → Prop) (soundness persistence saturation : Bool) :=
  ∀ D : Observer X, (soundness = true → Sound D) →
    (persistence = true → Persistent R D) → (saturation = true → Saturated R D) →
    Maximal R D

-- The local observer grants every present truth. It always satisfies
-- soundness and saturation. Persistence fails even for reversible changes
-- if they move between two distinguishable states.
theorem enoughIff (s p k : Bool) :
    Enough R s p k ↔
      (∀ _ : X, s = true ∧ k = true) ∧ (∀ x y, R x y → p = true ∨ x = y) := by
  constructor
  · intro enough
    constructor
    · intro x
      constructor
      · cases s with
        | true => rfl
        | false =>
          have m := enough (fun _ _ => True) (fun e => nomatch e)
            (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
          exact (m.1 (fun _ => False) x trivial).elim
      · cases k with
        | true => rfl
        | false =>
          have m := enough (fun _ _ => False) (fun _ _ _ => False.elim)
            (fun _ _ _ _ _ => False.elim) (fun e => nomatch e)
          exact ((maximalIff.mp m (fun _ => True) x).mpr (fun _ _ => trivial)).elim
    · intro x y edge
      cases p with
      | true => exact .inl rfl
      | false =>
        have m := enough (fun P a => P a) (fun _ _ _ => id)
          (fun e => nomatch e) (fun _ _ valid _ => valid)
        exact .inr (m.2.1 (fun z => x = z) x y edge rfl)
  · rintro ⟨point,move⟩ D h g a
    apply three.mpr
    refine ⟨fun P x => h (point x).1 P x, ?_, fun E v w P x => a (point x).2 E v w P x⟩
    intro P x y step d
    exact (move x y step).elim (fun hp => g hp P x y step d) (fun e => e ▸ d)

end FTN.Transport

/-! ## Which individual moves are forced?

Fix the guarantees, hence reachability. A presentation lists direct moves.
A least presentation is contained in every presentation of the same
reachability. A minimal one only rules out deleting some of its own moves.
All comparisons below are pointwise, on a fixed set of states.
-/
namespace FTN.Transport
universe u
variable {X : Type u} {R S T : X → X → Prop} {x y z : X}

def Presents (R S : X → X → Prop) := ∀ x y, Reach R x y ↔ Reach S x y

def Least (R S : X → X → Prop) :=
  Presents R S ∧ ∀ T, Presents R T → ∀ x y, S x y → T x y

def Minimal (R : X → X → Prop) :=
  ∀ S, Presents R S → (∀ x y, S x y → R x y) → ∀ x y, R x y → S x y

-- No third state lies between the two endpoints, even up to a cycle.
def Cover (R : X → X → Prop) (x y : X) :=
  Reach R x y ∧ x ≠ y ∧ ∀ z, Reach R x z → Reach R z y → z = x ∨ z = y

theorem Reach.replace (edges : ∀ a b, R a b → Reach S a b) (path : Reach R x y) :
    Reach S x y := by
  induction path with
  | here => exact .here
  | step _ e ih => exact ih.trans (edges _ _ e)

-- Walk backwards over the self-loops at the end of a path.
theorem Cover.forced (c : Cover R x y) (same : Presents R S) : S x y := by
  have peel (z : X) (p : Reach S x z) : z = y → S x y := by
    induction p with
    | here => exact fun e => (c.2.1 e).elim
    | @step a b path e ih =>
      rintro rfl
      rcases c.2.2 a ((same _ _).mpr path) ((same _ _).mpr (.step .here e)) with rfl | h
      · exact e
      · exact ih h
  exact peel y ((same _ _).mp c.1) rfl

theorem coversLeast (h : Presents R (Cover R)) : Least R (Cover R) :=
  ⟨h, fun _ same _ _ edge => edge.forced same⟩

section
variable [DecidableEq X]

-- An edge which can be replaced by a path is dispensable. Decidable
-- equality is used only to recognize the particular edge being removed.
def OmitEdge (R : X → X → Prop) (x y a b : X) := R a b ∧ ¬ (a = x ∧ b = y)

theorem dropEdge (r : Reach (OmitEdge R x y) x y) : Presents R (OmitEdge R x y) := by
  intro a b
  refine ⟨Reach.replace ?_, Reach.replace (fun _ _ e => .step .here e.1)⟩
  intro a b e
  by_cases h : a = x ∧ b = y
  · obtain ⟨rfl,rfl⟩ := h
    exact r
  · exact .step .here ⟨e,h⟩

-- An edge forced in all presentations must survive deletion even from
-- the full reachability relation, in which both halves of any detour exist.
theorem forcedIff : (∀ S, Presents R S → S x y) ↔ Cover R x y := by
  refine ⟨fun force => ?_,fun c _ same => c.forced same⟩
  have direct := force R (fun _ _ => Iff.rfl)
  have blocked : ¬ Reach (OmitEdge (Reach R) x y) x y := by
    intro alt
    have all : Presents R (Reach R) := fun a b =>
      ⟨fun h => .step .here h, Reach.replace (fun _ _ h => h)⟩
    exact (force _ (fun a b => (all a b).trans (dropEdge alt a b))).2 ⟨rfl,rfl⟩
  refine ⟨.step .here direct, fun e => blocked (e ▸ Reach.here), ?_⟩
  intro z left right
  by_cases a : z = x
  · exact .inl a
  by_cases b : z = y
  · exact .inr b
  exact (blocked (.step (.step .here ⟨left, fun h => b h.2⟩)
    ⟨right, fun h => a h.1⟩)).elim

theorem leastIff : (∃ S, Least R S) ↔ Presents R (Cover R) := by
  refine ⟨?_,fun h => ⟨_, coversLeast h⟩⟩
  rintro ⟨S,same,small⟩ x y
  refine ⟨fun h => Reach.replace ?_ ((same _ _).mp h),Reach.replace (fun _ _ c => c.1)⟩
  exact fun a b e => .step .here (forcedIff.mp fun _ t => small _ t a b e)

-- No path from a to b can use x → y if that would force a →* x
-- and y →* b simultaneously.
omit [DecidableEq X] in
theorem avoids {a b : X} (path : Reach R a b)
    (blocked : Reach R a x → Reach R y b → False) :
    Reach (OmitEdge R x y) a b := by
  induction path with
  | here => exact .here
  | step p e ih =>
    refine .step (ih (fun l r => blocked l (.step r e))) ⟨e, ?_⟩
    rintro ⟨rfl,rfl⟩
    exact blocked p .here

-- For antisymmetric reachability there is no gap between deletion
-- minimality and leastness. Any detour avoids the edge it replaces.
theorem minimalIff (anti : ∀ a b, Reach R a b → Reach R b a → a = b) :
    Minimal R ↔ ∀ x y, R x y → Cover R x y := by
  constructor
  · intro h x y e
    have blocked : ¬ Reach (OmitEdge R x y) x y := fun path =>
      (h _ (dropEdge path) (fun _ _ g => g.1) x y e).2 ⟨rfl,rfl⟩
    refine ⟨.step .here e, fun a => blocked (a ▸ Reach.here), ?_⟩
    intro z l r
    by_cases a : z = x
    · exact .inl a
    by_cases b : z = y
    · exact .inr b
    exact (blocked ((avoids l (fun _ yz => b (anti _ _ r yz))).trans
      (avoids r (fun zx _ => a (anti _ _ zx l))))).elim
  · exact fun h _ same _ _ _ e => (h _ _ e).forced same

theorem minimalIsLeast (anti : ∀ a b, Reach R a b → Reach R b a → a = b)
    (h : Minimal R) : Least R R :=
  ⟨fun _ _ => Iff.rfl, fun _ same x y e => (minimalIff anti |>.mp h x y e).forced same⟩

end

-- Restrict attention to the states of any strict chain. Allow arbitrary
-- shortcuts. The only minimal way to generate the observed order is
-- precisely the successor relation on the indices.
theorem Chain.minimalSteps {D : Observer X} {f : Nat → X} (h : Chain D f)
    {S : Nat → Nat → Prop}
    (order : ∀ i j, Reach S i j ↔ Below D (f i) (f j)) :
    Minimal S ↔ ∀ i j, S i j ↔ i+1 = j := by
  have ord (i j) := (order i j).trans (h.compare i j)
  have anti := fun i j (p : Reach S i j) (q : Reach S j i) =>
    Nat.le_antisymm ((ord i j).mp p) ((ord j i).mp q)
  have pairs (i j) : Cover S i j ↔ i+1 = j := by
    constructor
    · rintro ⟨path,n,only⟩
      have step := Nat.lt_of_le_of_ne ((ord _ _).mp path) n
      exact (only (i+1) ((ord _ _).mpr (Nat.le_succ _))
        ((ord _ _).mpr step)).resolve_left (Nat.succ_ne_self _)
    · rintro rfl
      refine ⟨(ord _ _).mpr (Nat.le_succ _), Nat.ne_of_lt (Nat.lt_succ_self _), ?_⟩
      intro z l r
      have p := (ord _ _).mp l
      have q := (ord _ _).mp r
      exact (Nat.eq_or_lt_of_le p).elim (fun e => .inl e.symm)
        (fun e => .inr (Nat.le_antisymm q e))
  exact ⟨fun m i j => ⟨fun e => (pairs i j).mp ((minimalIff anti).mp m i j e),
    fun e => ((pairs i j).mpr e).forced (fun _ _ => Iff.rfl)⟩,
    fun s => (minimalIff anti).mpr fun i j e => (pairs i j).mpr ((s i j).mp e)⟩

end FTN.Transport

/-! ## Minimal transport in N

Allow all definable unary maps preserving both kinds of branch. Even if
we only retain their maximal guarantees, every presentation has to include
the move x → τ x at every x. These moves alone suffice.
-/
namespace N
open FTN.Transport Category

def ForwardMove (x y : Category) := ∃ g, Forward g ∧ g x = y

def Evolves (x y : Category) := τ x = y

theorem forwardPresents : Presents ForwardMove Evolves := by
  have many (x : Category) (n : Nat) : Reach Evolves x (advance n x) := by
    induction n with
    | zero => exact .here
    | succ _ ih => exact .step ih rfl
  intro x y
  refine ⟨Reach.replace ?_,Reach.replace (fun _ _ h => .step .here ⟨advance 1,forwardAdvance 1,h⟩)⟩
  rintro a b ⟨g,h,rfl⟩
  obtain ⟨n,e⟩ := (forwardPowers h.1).mp h.2
  rw [e]
  exact many _ _

-- If every move strictly increases a natural rank, no path can place a
-- third state inside a jump of one. The rank is only a proof device.
theorem coverOfRank {R : Category → Category → Prop}
    (rank : Category → Nat) (grows : ∀ a b, R a b → rank a < rank b)
    {x y : Category} (e : R x y) (one : rank y = (rank x).succ) : Cover R x y := by
  have inc {a b} (p : Reach R a b) : a = b ∨ rank a < rank b := by
    induction p with
    | here => exact .inl rfl
    | step _ edge ih =>
      obtain rfl | lt := ih
      · exact .inr (grows _ _ edge)
      · exact .inr (Nat.lt_trans lt (grows _ _ edge))
  refine ⟨.step .here e, fun a => Nat.ne_of_lt (grows _ _ e) (congrArg rank a), ?_⟩
  intro z l r
  rcases inc l with h|p
  · exact .inl h.symm
  rcases inc r with h|q
  · exact .inr h
  rw [one] at q
  exact (Nat.not_lt_of_ge p q).elim

theorem leastEvolution : Least ForwardMove Evolves := by
  refine ⟨forwardPresents, fun S same x y e => ?_⟩
  have c := coverOfRank height (R := Evolves)
    (fun a b h => h ▸ (show height a < height (τ a) by rw [progress]; exact Nat.lt_succ_self _))
    e ((congrArg height e.symm).trans (progress x))
  exact c.forced (fun a b => (forwardPresents a b).symm.trans (same a b))

-- Every edge is individually unavoidable, and the converse holds
-- even for presentations that may use different operations per state.
theorem forcedEvolution (x y : Category) :
    (∀ S, Agree (guarantee ForwardMove) (guarantee S) → S x y) ↔ τ x = y := by
  have eqv (S) := sameGuarantees (existsMax ForwardMove) (existsMax S)
  exact ⟨fun h => h Evolves ((eqv _).mpr forwardPresents),
    fun e S h => leastEvolution.2 S ((eqv S).mp h) x y e⟩

-- Relax the branch law to all Grows moves. The leftmost branch gains
-- at least one tick on each such move. Both root and leaf insertions
-- advance this rank by exactly one, but they can be different moves.
def leftTicks : Category → Nat
  | construct | refute => 0
  | tick x => (leftTicks x).succ
  | pile x | parallel x _ | sequence x _ => leftTicks x

theorem twoCovers (x : Category) :
    Cover Grows x (tick x) ∧ Cover Grows x (τ x) ∧ tick (pile x) ≠ τ (pile x) := by
  have inc (a b : Category) (p : Grows a b) : leftTicks a < leftTicks b := by
    induction p with
    | step _ => exact Nat.lt_succ_self _
    | underPile _ ih | both _ _ ih _ | chain _ _ ih _ => exact ih
    | underTick _ ih => exact Nat.succ_lt_succ ih
    | trans _ _ h k => exact Nat.lt_trans h k
  have one : leftTicks (τ x) = (leftTicks x).succ := by
    induction x with
    | construct | refute => rfl
    | pile _ ih | parallel _ _ ih _ | sequence _ _ ih _ => exact ih
    | tick _ ih => exact congrArg Nat.succ ih
  exact ⟨coverOfRank _ inc (.step x) rfl, coverOfRank _ inc (grows x) one, fun h => nomatch h⟩

end N

/-! ## Hamilton coordinates, conjugation and energy -/
namespace FTN.Hamilton

/-- Laws needed by the signed basis. No division or ordering is required. -/
class Scalar (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] : Prop where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  one_ne_zero : (1 : R) ≠ 0
  neg_one_ne_one : -(1 : R) ≠ 1

structure Q (R : Type) where
  w : R
  x : R
  y : R
  z : R

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R]

def mul (a b : Q R) : Q R :=
  ⟨(a.w*b.w + -(a.x*b.x)) + (-(a.y*b.y) + -(a.z*b.z)),
   (a.w*b.x + a.x*b.w) + (a.y*b.z + -(a.z*b.y)),
   (a.w*b.y + -(a.x*b.z)) + (a.y*b.w + a.z*b.x),
   (a.w*b.z + a.x*b.y) + (-(a.y*b.x) + a.z*b.w)⟩

def conj (a : Q R) : Q R := ⟨a.w, -a.x, -a.y, -a.z⟩
def neg (a : Q R) : Q R := ⟨-a.w, -a.x, -a.y, -a.z⟩
def add (a b : Q R) : Q R := ⟨a.w+b.w, a.x+b.x, a.y+b.y, a.z+b.z⟩
def scale (r : R) (a : Q R) : Q R := ⟨r*a.w, r*a.x, r*a.y, r*a.z⟩
def scalar (r : R) : Q R := ⟨r, 0, 0, 0⟩
def dot (a b : Q R) : R := (a.w*b.w + a.x*b.x) + (a.y*b.y + a.z*b.z)
def norm (a : Q R) : R := dot a a

variable [Scalar R]

open Scalar

theorem add_zero (a : R) : a + 0 = a := (add_comm _ _).trans (zero_add _)
theorem neg_add_self (a : R) : -a + a = 0 := (add_comm _ _).trans (add_neg _)
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) :=
  (add_assoc _ _ _).symm.trans ((congrArg (· + c) (add_comm _ _)).trans (add_assoc _ _ _))
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) :=
  (mul_assoc _ _ _).symm.trans ((congrArg (· * c) (mul_comm _ _)).trans (mul_assoc _ _ _))
theorem add_mul (a b c : R) : (a+b)*c = a*c + b*c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h' := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_self, zero_add, zero_add] at h'
  exact h'

theorem neg_unique {a b : R} (h : a+b = 0) : b = -a := cancel (h.trans (add_neg a).symm)
theorem neg_zero : -(0:R) = 0 := (neg_unique (zero_add (0:R))).symm
theorem neg_neg (a : R) : - -a = a := (neg_unique (neg_add_self a)).symm
theorem neg_add (a b : R) : -(a+b) = -a + -b := by
  symm
  apply neg_unique
  rw [add_assoc, add_left_comm b, add_neg, add_zero, add_neg]
theorem mul_zero (a : R) : a*0 = 0 := by
  apply cancel (a := a*0)
  rw [← mul_add, zero_add, add_zero]
theorem zero_mul (a : R) : 0*a = 0 := (mul_comm _ _).trans (mul_zero _)
theorem mul_one (a : R) : a*1 = a := (mul_comm _ _).trans (one_mul _)
theorem mul_neg (a b : R) : a * -b = -(a*b) := by
  apply neg_unique
  rw [← mul_add, add_neg, mul_zero]
theorem neg_mul (a b : R) : -a*b = -(a*b) := by
  rw [mul_comm, mul_neg, mul_comm]

/-- Positive cone on the scalars, expressed without a comparison oracle. -/
class OrderedScalar (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] where
  nonneg : R → Prop
  sq_nonneg : ∀ a, nonneg (a*a)
  sum : ∀ {a b}, nonneg a → nonneg b → nonneg (a+b)
  product : ∀ {a b}, nonneg a → nonneg b → nonneg (a*b)
  pointed : ∀ {a b}, nonneg a → nonneg b → a+b = 0 → a = 0
  domain : ∀ {a b : R}, a*b = 0 → a = 0 ∨ b = 0

end FTN.Hamilton
namespace FTN.Hamilton
open Scalar

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

omit [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] in
theorem Q.eq {a b : Q R} (hw : a.w = b.w) (hx : a.x = b.x)
    (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b
  exact congr (congr (congr (congrArg Q.mk hw) hx) hy) hz

theorem interchange (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [add_assoc, add_left_comm b, ← add_assoc]

theorem transpose (a b c d e f g h : R) :
    ((a+b)+(c+d))+((e+f)+(g+h)) = ((a+c)+(e+g))+((b+d)+(f+h)) := by
  rw [interchange a b, interchange e f, interchange (a+c)]

theorem linear (a b c : Q R) : mul (add a b) c = add (mul a c) (mul b c) := by
  apply Q.eq
  all_goals
    simp only [mul, add, add_mul, neg_add]
    exact transpose _ _ _ _ _ _ _ _

theorem homogeneous (r : R) (a b : Q R) : mul (scale r a) b = scale r (mul a b) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [mul, scale, mul_assoc]
    conv => rhs; simp only [mul, scale, mul_add, mul_neg]

def iLeft (b : Q R) : Q R := ⟨-b.x, b.w, -b.z, b.y⟩
def jLeft (b : Q R) : Q R := ⟨-b.y, b.z, b.w, -b.x⟩
def kLeft (b : Q R) : Q R := ⟨-b.z, -b.y, b.x, b.w⟩

theorem expand (a b : Q R) : mul a b =
    add (add (scale a.w b) (scale a.x (iLeft b)))
        (add (scale a.y (jLeft b)) (scale a.z (kLeft b))) := by
  apply Q.eq
  all_goals
    conv => rhs; simp only [add, scale, iLeft, jLeft, kLeft, mul_neg]
    rfl

theorem iLeft_mul (b c : Q R) : mul (iLeft b) c = iLeft (mul b c) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [iLeft, mul, neg_mul, neg_neg, add_assoc, add_left_comm, add_comm]
    conv => rhs; simp only [iLeft, mul, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]

theorem jLeft_mul (b c : Q R) : mul (jLeft b) c = jLeft (mul b c) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [jLeft, mul, neg_mul, neg_neg, add_assoc, add_left_comm, add_comm]
    conv => rhs; simp only [jLeft, mul, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]

theorem kLeft_mul (b c : Q R) : mul (kLeft b) c = kLeft (mul b c) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [kLeft, mul, neg_mul, neg_neg, add_assoc, add_left_comm, add_comm]
    conv => rhs; simp only [kLeft, mul, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]

theorem associative (a b c : Q R) : mul (mul a b) c = mul a (mul b c) := by
  rw [expand a b, linear, linear, linear, homogeneous, homogeneous, homogeneous, homogeneous,
    iLeft_mul, jLeft_mul, kLeft_mul, ← expand]

theorem reverse (a b : Q R) : conj (mul a b) = mul (conj b) (conj a) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [mul, conj, mul_neg, neg_neg, neg_add, add_assoc, add_left_comm, add_comm, mul_comm]
    conv => rhs; simp only [mul, conj, mul_neg, neg_mul, neg_neg, neg_add, add_assoc, add_left_comm, add_comm, mul_comm]

theorem product_conj (a : Q R) : mul a (conj a) = scalar (norm a) := by
  apply Q.eq
  · conv => lhs; simp only [mul, conj, mul_neg, neg_neg]
    rfl
  · simp only [mul, conj, scalar, mul_neg, neg_neg]
    rw [mul_comm a.x a.w, mul_comm a.z a.y, neg_add_self, neg_add_self, zero_add]
  · simp only [mul, conj, scalar, mul_neg, neg_neg]
    rw [add_assoc, add_left_comm (a.x*a.z), mul_comm a.z a.x,
      mul_comm a.y a.w, add_neg, add_zero, neg_add_self]
  · simp only [mul, conj, scalar, mul_neg, neg_neg]
    rw [add_assoc, mul_comm a.y a.x, mul_comm a.z a.w, ← add_assoc (-(a.x * a.y)), neg_add_self, zero_add, neg_add_self]

theorem right_scalar (a : Q R) (r : R) : mul a (scalar r) = scale r a := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [mul, scalar, mul_zero, neg_zero, zero_add, add_zero]
    exact mul_comm _ _

theorem multiplicative (a b : Q R) : norm (mul a b) = norm a * norm b := by
  have h := (product_conj (mul a b)).symm
  rw [reverse, ← associative, associative a b, product_conj b, right_scalar,
    homogeneous, product_conj a] at h
  exact (congrArg Q.w h).trans (mul_comm _ _)

open OrderedScalar

/-- A scalar is positive exactly when it lies in the cone and is nonzero. -/
def Positive [OrderedScalar R] (r : R) := nonneg r ∧ r ≠ 0

section Positivity
variable [OrderedScalar R]

theorem norm_nonneg (a : Q R) : nonneg (norm a) :=
  sum (sum (sq_nonneg _) (sq_nonneg _)) (sum (sq_nonneg _) (sq_nonneg _))

theorem without_first {a b : R} (hb : nonneg b) : nonneg ((a+b) + -a) := by
  rw [add_comm a, add_assoc, add_neg, add_zero]
  exact hb

theorem bounds (a : Q R) :
    nonneg (norm a + -(a.w*a.w)) ∧ nonneg (norm a + -(a.x*a.x)) ∧
    nonneg (norm a + -(a.y*a.y)) ∧ nonneg (norm a + -(a.z*a.z)) := by
  unfold norm dot
  constructor
  · rw [add_assoc (a.w*a.w)]
    exact without_first (sum (sq_nonneg _) (sum (sq_nonneg _) (sq_nonneg _)))
  rw [add_comm (a.w*a.w)]
  constructor
  · rw [add_assoc (a.x*a.x)]
    exact without_first (sum (sq_nonneg _) (sum (sq_nonneg _) (sq_nonneg _)))
  rw [add_comm (a.x*a.x+a.w*a.w)]
  constructor
  · rw [add_assoc (a.y*a.y)]
    exact without_first (sum (sq_nonneg _) (sum (sq_nonneg _) (sq_nonneg _)))
  · rw [add_comm (a.y*a.y), add_assoc (a.z*a.z)]
    exact without_first (sum (sq_nonneg _) (sum (sq_nonneg _) (sq_nonneg _)))

theorem sum_zero {a b : R} (ha : nonneg a) (hb : nonneg b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := ⟨pointed ha hb h, pointed hb ha ((add_comm _ _).trans h)⟩

theorem pair_zero {a b : R} (h : a*a + b*b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨p, q⟩ := sum_zero (sq_nonneg a) (sq_nonneg b) h
  exact ⟨(domain p).elim id id, (domain q).elim id id⟩

theorem definite (a : Q R) : norm a = 0 ↔ a = scalar 0 := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := sum_zero (sum (sq_nonneg a.w) (sq_nonneg a.x))
      (sum (sq_nonneg a.y) (sq_nonneg a.z)) h
    obtain ⟨hw,hx⟩ := pair_zero p
    obtain ⟨hy,hz⟩ := pair_zero q
    exact Q.eq hw hx hy hz
  · intro h
    rw [h]
    conv => lhs; simp only [norm, dot, scalar, zero_mul, zero_add]

theorem norm_pos {a : Q R} (h : a ≠ scalar 0) : Positive (norm a) :=
  ⟨norm_nonneg a, fun hz => h ((definite a).mp hz)⟩

theorem noZeroDivisors (a b : Q R) (h : mul a b = scalar 0) :
    a = scalar 0 ∨ b = scalar 0 := by
  have hz := (definite _).mpr h
  rw [multiplicative] at hz
  exact (domain hz).imp (definite a).mp (definite b).mp

theorem positive_product {a b : R} (ha : Positive a) (hb : Positive b) :
    Positive (a*b) :=
  ⟨product ha.1 hb.1, fun h => (domain h).elim ha.2 hb.2⟩

end Positivity

def i : Q R := ⟨0,1,0,0⟩
def j : Q R := ⟨0,0,1,0⟩
def k : Q R := ⟨0,0,0,1⟩
def oneI : Q R := ⟨1,1,0,0⟩
def oneJ : Q R := ⟨1,0,1,0⟩
def oneIJK : Q R := ⟨1,1,1,1⟩
def two : R := 1 + 1
def three : R := two + 1
def four : R := two + two
def eight : R := four + four

theorem factorization :
    norm (oneI : Q R) = two ∧ norm (oneJ : Q R) = two ∧
    mul (oneI : Q R) oneJ = oneIJK ∧ mul (oneJ : Q R) oneI ≠ oneIJK ∧
    norm (oneIJK : Q R) = four := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · conv => lhs; simp only [norm, dot, oneI, one_mul, zero_mul, add_zero]
    rfl
  · conv => lhs; simp only [norm, dot, oneJ, one_mul, zero_mul, add_zero]
    rfl
  · conv => lhs; simp only [oneI, oneJ, mul, one_mul, zero_mul, neg_zero, add_zero, zero_add]
    rfl
  · intro h
    apply neg_one_ne_one (R:=R)
    have e := congrArg Q.z h
    simp only [oneI, oneJ, oneIJK, mul, one_mul, zero_mul, neg_zero, add_zero, zero_add] at e
    exact e
  · conv => lhs; simp only [norm, dot, oneIJK, one_mul]
    rfl

theorem noncommuting :
    mul (i : Q R) j = k ∧ mul (j : Q R) i = neg k ∧
    mul (i : Q R) j ≠ mul j i ∧ norm (add (mul (i : Q R) j) (neg (mul j i))) = four := by
  have h : mul (i : Q R) j = k := by
    conv => lhs; simp only [i, j, mul, one_mul, zero_mul, neg_zero, add_zero, zero_add]
    rfl
  have g : mul (j : Q R) i = neg k := by
    conv => lhs; simp only [i, j, mul, one_mul, zero_mul, neg_zero, add_zero, zero_add]
    conv => rhs; simp only [k, neg, neg_zero]
  refine ⟨h, g, ?_, ?_⟩
  · intro e
    exact neg_one_ne_one (R:=R) (congrArg Q.z (g.symm.trans (e.symm.trans h)))
  · rw [h, g]
    conv => lhs; simp only [k, neg, add, norm, dot, neg_neg, zero_add, zero_mul, mul_add, mul_one]
    rfl

theorem dot_conj (a b : Q R) : dot a b = (mul a (conj b)).w := by
  conv => rhs; simp only [mul, conj, mul_neg, neg_neg]
  rfl

-- The same reversal law that gives multiplicativity makes the pure part
-- of the angular velocity disappear from the radial derivative.
def velocity (γ : R) (ω q : Q R) : Q R := add (scale (-γ) q) (mul ω q)
def rate (γ : R) (ω q : Q R) : R := two * dot (velocity γ ω q) q

theorem radial (ω q : Q R) : dot (mul ω q) q = norm q * ω.w := by
  rw [dot_conj, associative, product_conj, right_scalar]
  rfl

theorem split (γ : R) (ω q : Q R) (pure : ω.w = 0) :
    rate γ ω q = -(two * γ * norm q) := by
  unfold rate velocity
  rw [dot_conj, linear, homogeneous, associative, product_conj, right_scalar]
  change two * (-γ * norm q + norm q * ω.w) = _
  rw [pure, mul_zero, add_zero, neg_mul, mul_neg, mul_assoc]

-- Clearing the denominator lets the 4/3 calculation work over integers too.
theorem forward (γ : R) (ω q : Q R) (pure : ω.w = 0) (speed : three * γ = four) :
    three * rate γ ω q = -(eight * norm q) := by
  rw [split γ ω q pure, mul_neg, ← mul_assoc, mul_left_comm three two γ, speed]
  unfold eight two
  rw [add_mul, one_mul]

section Decay
variable [OrderedScalar R]

theorem one_pos : Positive (1 : R) :=
  ⟨(one_mul (1 : R)) ▸ (sq_nonneg (1:R)), one_ne_zero⟩

theorem positive_sum {a b : R} (ha : Positive a) (hb : Positive b) : Positive (a+b) :=
  ⟨sum ha.1 hb.1, fun h => ha.2 (pointed ha.1 hb.1 h)⟩

theorem two_pos : Positive (two : R) := positive_sum one_pos one_pos
theorem four_pos : Positive (four : R) := positive_sum two_pos two_pos
theorem eight_pos : Positive (eight : R) := positive_sum four_pos four_pos

theorem contracts (γ : R) (ω q : Q R) (pure : ω.w = 0) (speed : Positive γ)
    (moving : q ≠ scalar 0) : Positive (-rate γ ω q) := by
  rw [split γ ω q pure, neg_neg]
  exact positive_product (positive_product two_pos speed) (norm_pos moving)

theorem strictForward (γ : R) (ω q : Q R) (pure : ω.w = 0) (speed : three * γ = four)
    (moving : q ≠ scalar 0) : Positive (-(three * rate γ ω q)) := by
  rw [forward γ ω q pure speed, neg_neg]
  exact positive_product eight_pos (norm_pos moving)

end Decay

-- A denominator-cleared vector field exists even when 4/3 is not a scalar.
def forwardRate (ω q : Q R) : R := rate four (scale three ω) q

theorem forwardExact (ω q : Q R) (pure : ω.w = 0) :
    forwardRate ω q = -(eight * norm q) := by
  have h : (scale three ω).w = 0 := by
    change three * ω.w = 0
    rw [pure, mul_zero]
  rw [forwardRate, split _ _ _ h]
  unfold eight two
  rw [add_mul, one_mul]

theorem forwardContracts [OrderedScalar R] (ω q : Q R) (pure : ω.w = 0)
    (moving : q ≠ scalar 0) : Positive (-forwardRate ω q) := by
  rw [forwardExact ω q pure, neg_neg]
  exact positive_product eight_pos (norm_pos moving)

theorem conj_conj (a : Q R) : conj (conj a) = a := by
  unfold conj
  rw [neg_neg, neg_neg, neg_neg]

theorem conj_add (a b : Q R) : conj (add a b) = add (conj a) (conj b) := by
  unfold conj add
  dsimp
  rw [neg_add, neg_add, neg_add]

theorem right_linear (a b c : Q R) : mul a (add b c) = add (mul a b) (mul a c) := by
  have h := reverse a (add b c)
  rw [conj_add, linear, ← reverse, ← reverse, ← conj_add] at h
  exact (conj_conj _).symm.trans ((congrArg conj h).trans (conj_conj _))

theorem scalar_left (s : R) (a : Q R) : mul (scalar s) a = scale s a := by
  conv => lhs; simp only [mul, scalar, zero_mul, neg_zero, add_zero, zero_add]
  rfl

theorem scale_mul (a b : Q R) (r : R) : mul a (scale r b) = scale r (mul a b) := by
  rw [← scalar_left, ← associative, right_scalar, homogeneous]

theorem symmetric (a b : Q R) : dot a b = dot b a := by
  unfold dot
  rw [mul_comm a.w, mul_comm a.x, mul_comm a.y, mul_comm a.z]

theorem adjoint (a b c : Q R) : dot (mul a b) c = dot b (mul (conj a) c) := by
  have h (p q : Q R) : (mul p q).w = (mul q p).w := by
    change (p.w*q.w + -(p.x*q.x)) + (-(p.y*q.y) + -(p.z*q.z)) = _
    rw [mul_comm p.w, mul_comm p.x, mul_comm p.y, mul_comm p.z]
    rfl
  rw [dot_conj, dot_conj, reverse, conj_conj, associative, h a, associative]

theorem pure_skew (ω a b : Q R) (pure : ω.w = 0) :
    dot (mul ω a) b + dot a (mul ω b) = 0 := by
  have hm : conj ω = scale (-(1:R)) ω := by
    conv => rhs; simp only [scale, neg_mul, one_mul, pure, neg_zero]
    unfold conj
    rw [pure]
  rw [adjoint, hm, homogeneous, symmetric a, symmetric a, dot_conj, dot_conj, homogeneous]
  change -(1:R) * (mul (mul ω b) (conj a)).w + _ = _
  rw [neg_mul, one_mul, neg_add_self]

/-- Polarization recovers every coefficient tested on the old finite table. -/
theorem polarized (a b c d : Q R) :
    dot (mul a b) (mul c d) + dot (mul a d) (mul c b) =
      two * (dot a c * dot b d) := by
  have h : add (mul b (conj d)) (mul d (conj b)) = scalar (two * dot b d) := by
    have r := reverse b (conj d)
    rw [conj_conj] at r
    rw [← r, dot_conj]
    unfold add scalar conj two
    dsimp
    rw [add_neg, add_neg, add_neg, add_mul, one_mul]
  rw [dot_conj (mul a b), dot_conj (mul a d), reverse, reverse,
      associative a b, associative a d, ← associative b, ← associative d]
  change (add _ _).w = _
  rw [← right_linear, ← linear, h, scalar_left, scale_mul]
  change two * dot b d * (mul a (conj c)).w = _
  rw [← dot_conj, mul_assoc, mul_comm (dot b d)]

/-- The laws are pointwise on arbitrary coordinates, including all the signed basis tests.
    The flow statement is a directional derivative of the quadratic form. -/
structure Geometry (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R]
    [Scalar R] [OrderedScalar R] : Prop where
  assoc : ∀ a b c : Q R, mul (mul a b) c = mul a (mul b c)
  reversal : ∀ a b : Q R, conj (mul a b) = mul (conj b) (conj a)
  normProduct : ∀ a b : Q R, norm (mul a b) = norm a * norm b
  nonnegative : ∀ a : Q R, nonneg (norm a)
  squareBounds : ∀ a : Q R, nonneg (norm a + -(a.w*a.w)) ∧ nonneg (norm a + -(a.x*a.x)) ∧
      nonneg (norm a + -(a.y*a.y)) ∧ nonneg (norm a + -(a.z*a.z))
  definite : ∀ a : Q R, norm a = 0 ↔ a = scalar 0
  domain : ∀ a b : Q R, mul a b = scalar 0 → a = scalar 0 ∨ b = scalar 0
  commutator : mul (i : Q R) j = k ∧ mul (j : Q R) i = neg k ∧
    mul (i : Q R) j ≠ mul j i ∧ norm (add (mul (i : Q R) j) (neg (mul j i))) = four
  mixed : ∀ a b c d : Q R, dot (mul a b) (mul c d) + dot (mul a d) (mul c b) =
      two * (dot a c * dot b d)
  adjoint : ∀ a b c : Q R, dot (mul a b) c = dot b (mul (conj a) c)
  rotation : ∀ ω a b : Q R, ω.w = 0 → dot (mul ω a) b + dot a (mul ω b) = 0
  split : ∀ (γ : R) (ω q : Q R), ω.w = 0 → rate γ ω q = -(two * γ * norm q)
  decay : ∀ (γ : R) (ω q : Q R), ω.w = 0 → Positive γ → q ≠ scalar 0 → Positive (-rate γ ω q)
  exactRate : ∀ ω q : Q R, ω.w = 0 → forwardRate ω q = -(eight * norm q)
  forward : ∀ ω q : Q R, ω.w = 0 → q ≠ scalar 0 → Positive (-forwardRate ω q)
  factors : norm (oneI : Q R) = two ∧ norm (oneJ : Q R) = two ∧
    mul (oneI : Q R) oneJ = oneIJK ∧ mul (oneJ : Q R) oneI ≠ oneIJK ∧ norm (oneIJK : Q R) = four

theorem geometry [OrderedScalar R] : Geometry R :=
  ⟨associative, reverse, multiplicative, norm_nonneg, bounds, definite, noZeroDivisors,
   noncommuting, polarized, adjoint, pure_skew, split, contracts, forwardExact,
   forwardContracts, factorization⟩

end FTN.Hamilton

namespace FTN.Hamilton
open Scalar
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

theorem dot_add (a b c : Q R) : dot (add a b) c = dot a c + dot b c := by
  rw [dot_conj, linear, dot_conj, dot_conj]
  rfl

theorem dot_scale (s : R) (a b : Q R) : dot (scale s a) b = s * dot a b := by
  rw [dot_conj, homogeneous, dot_conj]
  rfl

-- Read the coefficient of t directly from the squared length of the perturbed vector.
theorem variation (a b : Q R) (t : R) :
    norm (add a (scale t b)) = norm a + (t * (two * dot b a) + (t*t) * norm b) := by
  unfold norm
  rw [dot_add, symmetric a, symmetric (scale t b), dot_add, dot_add, dot_scale, dot_scale,
    symmetric a (scale t b), dot_scale, symmetric b (scale t b), dot_scale, ← mul_assoc t t, add_assoc]
  have h (x : R) : t * (two * x) = t*x + t*x := by
    unfold two
    rw [add_mul, one_mul, mul_add]
  rw [h, add_assoc (t * dot b a)]

theorem energy (γ : R) (ω q : Q R) (t : R) :
    norm (add q (scale t (velocity γ ω q))) =
      norm q + (t * rate γ ω q + (t*t) * norm (velocity γ ω q)) :=
  variation _ _ _

theorem clearRate (γ : R) (ω q : Q R) (pure : ω.w = 0) (speed : three * γ = four) :
    forwardRate ω q = three * rate γ ω q :=
  (forwardExact ω q pure).trans (forward γ ω q pure speed).symm
end FTN.Hamilton

namespace FTN.Hamilton

/- A concrete instance without postulates. Interpret a pair of tallies by cancelling
   one tick on either side. This also avoids depending on extensionality through
   the standard library's integer normalizer. -/
namespace Integer

open Int (ofNat negSucc subNatNat)
local notation "Z" => Int.subNatNat

theorem pos (a : Nat) : Z a 0 = ofNat a := by
  unfold Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem neg (a : Nat) : Z 0 a = -ofNat a := by cases a <;> rfl

theorem step (a b : Nat) : Z (a+1) (b+1) = Z a b := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem shift (a b k : Nat) : Z (a+k) (b+k) = Z a b := by
  induction k with
  | zero => rfl
  | succ _ ih => exact (step _ _).trans ih

theorem difference (x : Int) : ∃ a b : Nat, x = Z a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (pos a).symm⟩
  | negSucc a => exact ⟨0, a+1, (neg (a+1)).symm⟩

theorem cancelInd {P : Nat → Nat → Prop}
    (p : ∀ a, P a 0) (n : ∀ b, P 0 (b+1))
    (s : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b
  | a, 0 => p a
  | 0, b+1 => n b
  | a+1, b+1 => s a b (cancelInd p n s a b)

theorem zneg : ∀ a b, - Z a b = Z b a := by
  apply cancelInd
  · intro a; rw [pos, neg]
  · intro b; rw [neg, Int.neg_neg, pos]
  · intro a b ih; rw [step, step, ih]

theorem zadd : ∀ a b c d, Z a b + Z c d = Z (a+c) (b+d) := by
  apply cancelInd
  · intro a
    apply cancelInd
    · intro c; rw [pos, pos, pos]; rfl
    · intro d; rw [Nat.zero_add, pos]; rfl
    · intro c d ih; rw [step c d]; exact (ih.trans (step _ _).symm)
  · intro b
    apply cancelInd
    · intro c; rw [Nat.zero_add, pos c]; rfl
    · intro d; rw [Nat.succ_add]; rfl
    · intro c d ih; rw [step c d]; exact (ih.trans (step _ _).symm)
  · intro a b ih c d
    rw [step, Nat.succ_add, Nat.succ_add, step, ih]

theorem natAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem nmul (n : Nat) : ∀ a b, ofNat n * Z a b = Z (n*a) (n*b) := by
  apply cancelInd
  · intro a; rw [Nat.mul_zero, pos, pos]; rfl
  · intro b; rw [Nat.mul_zero, neg (n * _)]; rfl
  · intro a b ih; rw [step, Nat.mul_succ, Nat.mul_succ, shift, ih]

theorem comm (x y : Int) : x*y = y*x := by
  cases x <;> cases y
  · exact congrArg ofNat (Nat.mul_comm _ _)
  · exact congrArg Int.negOfNat (Nat.mul_comm _ _)
  · exact congrArg Int.negOfNat (Nat.mul_comm _ _)
  · exact congrArg ofNat (Nat.mul_comm _ _)

theorem negMul (n : Nat) (x : Int) : (-ofNat n)*x = -(ofNat n*x) := by
  cases n with
  | zero =>
    change 0*x = -(0*x)
    rw [comm, Int.mul_zero]; rfl
  | succ n =>
    cases x with
    | ofNat a => rfl
    | negSucc b => exact (Int.neg_neg (ofNat ((n+1)*(b+1)))).symm

theorem distribute (x y z : Int) : x*(y+z) = x*y + x*z := by
  obtain ⟨a,b,rfl⟩ := difference y
  obtain ⟨c,d,rfl⟩ := difference z
  rw [zadd]
  cases x with
  | ofNat n => rw [nmul, nmul, nmul, zadd, Nat.mul_add, Nat.mul_add]
  | negSucc n =>
    change (-ofNat (n+1)) * _ = (-ofNat (n+1))*_ + (-ofNat (n+1))*_
    rw [negMul, negMul, negMul, nmul, nmul, nmul, zneg, zneg, zneg, zadd,
        Nat.mul_add, Nat.mul_add]

theorem negMulAll (x y : Int) : (-x)*y = -(x*y) := by
  cases x with
  | ofNat n => exact negMul n y
  | negSucc n =>
    change - -ofNat (n+1) * y = -(-ofNat (n+1) * y)
    rw [Int.neg_neg, negMul, Int.neg_neg]

theorem mulNeg (x y : Int) : x*(-y) = -(x*y) := by
  rw [comm, negMulAll, comm]

theorem signs {P : Int → Prop} (p : ∀ a, P (ofNat a)) (n : ∀ a, P (-ofNat a)) :
    ∀ x, P x
  | .ofNat a => p a
  | .negSucc b => n (b+1)

theorem mulAssoc : ∀ (x y z : Int), x*y*z = x*(y*z) := by
  apply signs <;> intro a <;> apply signs <;> intro b <;> apply signs <;> intro c
  all_goals
    repeat first | rw [negMulAll] | rw [mulNeg]
    repeat apply congrArg Neg.neg
    exact congrArg ofNat (natAssoc a b c)

end Integer

open Integer in
instance intScalar : Scalar Int where
  add_assoc := by
    intro x y z
    obtain ⟨a,b,rfl⟩ := difference x
    obtain ⟨c,d,rfl⟩ := difference y
    obtain ⟨e,f,rfl⟩ := difference z
    rw [zadd, zadd, zadd, zadd, Nat.add_assoc, Nat.add_assoc]
  add_comm := by
    intro x y
    obtain ⟨a,b,rfl⟩ := difference x
    obtain ⟨c,d,rfl⟩ := difference y
    rw [zadd, zadd, Nat.add_comm a, Nat.add_comm b]
  zero_add := by
    intro x
    obtain ⟨a,b,rfl⟩ := difference x
    change Int.subNatNat 0 0 + _ = _
    rw [zadd, Nat.zero_add, Nat.zero_add]
  add_neg := by
    intro x
    obtain ⟨a,b,rfl⟩ := difference x
    rw [zneg, zadd, Nat.add_comm b]
    have h := shift 0 0 (a+b)
    rw [Nat.zero_add] at h
    exact h
  mul_assoc := mulAssoc
  mul_comm := comm
  one_mul := Int.one_mul
  mul_add := distribute
  one_ne_zero := by intro h; cases h
  neg_one_ne_one := by intro h; cases h

open Integer in
instance intOrderedScalar : OrderedScalar Int where
  nonneg x := ∃ n, x = Int.ofNat n
  sq_nonneg := by
    intro x
    cases x with
    | ofNat a => exact ⟨a*a, rfl⟩
    | negSucc a => exact ⟨(a+1)*(a+1), rfl⟩
  sum := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b, rfl⟩
  product := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b, rfl⟩
  pointed := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
    exact congrArg Int.ofNat (Nat.eq_zero_of_add_eq_zero_right
      (Int.ofNat.inj (show Int.ofNat (a+b) = Int.ofNat 0 from h)))
  domain := by
    apply signs <;> intro a <;> apply signs <;> intro b
    all_goals
      repeat first | rw [negMulAll] | rw [mulNeg]
      intro h
      repeat replace h := (Int.neg_neg _).symm.trans ((congrArg Neg.neg h).trans neg_zero)
      have h' := Int.ofNat.inj (show Int.ofNat (a*b) = Int.ofNat 0 from h)
      cases Nat.mul_eq_zero.mp h' with
      | inl ha => subst a; exact Or.inl rfl
      | inr hb => subst b; exact Or.inr rfl

end FTN.Hamilton

/-! ## Which distinctions does projection erase?

738f3c9:ToN/Kernel/Time.lean, lines 418–523, proves a two-slot KL balance
given a logarithm system. The quadratic identity below is the separate
purity calculation from d4e7889:world_model/lib/boltzmann_constant.n,
lines 97–105. It needs no logarithms or postulate about time.

`Carries A B` compares the capacity of types. Here we fix a particular
map from B to A and ask which observations of B survive it.
-/
namespace FTN.Erasure
open Hamilton Hamilton.Scalar Hamilton.OrderedScalar
universe u v w

def Recoverable {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (p : X → Z) :=
  ∃ read : Y → Z, ∀ x, read (f x) = p x

-- If a projection admits a section, recovery of a signal is exactly
-- constancy on each fiber. The section supplies a representative.
theorem recoverIff {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (s : Y → X)
    (sectionLaw : ∀ y, f (s y) = y) (p : X → Z) :
    Recoverable f p ↔ ∀ x y, f x = f y → p x = p y := by
  constructor
  · rintro ⟨read,h⟩ x y e
    exact (h x).symm.trans ((congrArg read e).trans (h y))
  · exact fun h => ⟨fun y => p (s y),fun x => h _ _ (sectionLaw (f x))⟩

-- Use observational indistinguishability as the transport. The maximal
-- guarantees are precisely the truths shared by all possible originals.
def SameView {X : Type u} {Y : Type v} (f : X → Y) (x y : X) := f x = f y

theorem exactObservation {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y)
    (s : Y → X) (sectionLaw : ∀ y, f (s y) = y) (p : X → Z)
    {D : Transport.Observer X} (m : Transport.Maximal (SameView f) D) :
    Recoverable f p ↔ ∀ x, D (fun y => p x = p y) x := by
  refine (recoverIff f s sectionLaw p).trans ?_
  constructor
  · intro stable x
    apply (Transport.maximalIff.mp m _ _).mpr
    intro y path
    apply stable x y
    induction path with
    | here => rfl
    | step _ e ih => exact ih.trans e
  · intro h x y e
    exact (Transport.maximalIff.mp m _ _).mp (h x) y (.step .here e)

-- A witness survives tagging and projection, but the type tag does
-- not. The two tags here are distinguishable already by inhabitation.
theorem forgetTag {A : Type u} (a : A) :
    (∀ x : A, Prod.snd (A,x) = x) ∧
    ¬ Recoverable (Prod.snd : Type u × A → A) Prod.fst := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨read,h⟩
  exact Chu.distinctTypes ((h (PUnit,a)).symm.trans (h (PEmpty,a)))

theorem tagCriterion {A : Type u} {Z : Type v} (p : Type u × A → Z) :
    Recoverable Prod.snd p ↔ ∀ x (T U : Type u), p (T,x) = p (U,x) := by
  constructor
  · rintro ⟨read,h⟩ x T U
    exact (h (T,x)).symm.trans (h (U,x))
  · exact fun h => ⟨fun x => p (A,x),fun ⟨T,x⟩ => h x A T⟩

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

-- Twice the purity drop after averaging two entries. Clear the factor
-- of two so that this works even over integers without rounding.
def loss (p q : R) := two * (p*p + q*q) + -((p+q)*(p+q))

theorem balance (p q : R) : loss p q = (p + -q)*(p + -q) := by
  have total : (p + -q)*(p + -q) + (p+q)*(p+q) = two * (p*p + q*q) := by
    rw [add_mul p (-q), add_mul p q, mul_add p, mul_add (-q), mul_add p, mul_add q,
        mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, interchange,
        interchange (p*p), interchange (-(q*p)), neg_add_self, neg_add_self, add_zero, zero_add,
        two, add_mul, one_mul, interchange (p*p) (q*q)]
  unfold loss
  rw [← total, add_assoc, add_neg, add_zero]

-- Once two states have the same image, a decoder must return one
-- estimate r for both. The first term on the right survives every
-- choice of r. The other vanishes exactly at the midpoint, if it exists.
def errorAt (p q r : R) := (p + -r)*(p + -r) + (q + -r)*(q + -r)

theorem decoderError (p q r : R) :
    two * errorAt p q r =
      loss p q + ((p+q) + -(two*r))*((p+q) + -(two*r)) := by
  have d : (p + -r) + -(q + -r) = p + -q := by
    rw [neg_add,neg_neg,interchange,neg_add_self,add_zero]
  have s : (p + -r) + (q + -r) = p+q + -(two*r) := by
    rw [interchange, two, add_mul,one_mul, neg_add]
  have e := balance (p + -r) (q + -r)
  rw [d] at e
  unfold loss at e
  rw [s, ← balance p q] at e
  unfold errorAt
  rw [← e, add_assoc, neg_add_self, add_zero]

variable [OrderedScalar R]

theorem zeroIff (p q : R) : loss p q = 0 ↔ p = q := by
  rw [balance]
  constructor
  · intro h
    have e := (domain h).elim id id
    exact cancel (a := -q) (by rw [add_comm (-q) p,e,neg_add_self])
  · rintro rfl
    rw [add_neg,zero_mul]

theorem positiveIff (p q : R) : Positive (loss p q) ↔ p ≠ q :=
  ⟨fun h e => h.2 ((zeroIff _ _).mpr e),
   fun n => ⟨by rw [balance]; exact sq_nonneg _,fun z => n ((zeroIff _ _).mp z)⟩⟩

theorem best (p q r : R) :
    nonneg (two * errorAt p q r + -loss p q) ∧
    (two * errorAt p q r = loss p q ↔ p + q = two*r) := by
  rw [decoderError]
  refine ⟨without_first (sq_nonneg _), ?_⟩
  rw [← balance]
  constructor
  · intro e
    exact (zeroIff _ _).mp (cancel (e.trans (add_zero _).symm))
  · intro e
    rw [(zeroIff _ _).mpr e,add_zero]

theorem losslessIff {X : Type u} {Y : Type v} (f : X → Y) (s : Y → X)
    (sectionLaw : ∀ y, f (s y) = y) (p : X → R) :
    Recoverable f p ↔ ∀ x y, f x = f y → loss (p x) (p y) = 0 := by
  refine (recoverIff f s sectionLaw p).trans ?_
  exact ⟨fun h x y e => (zeroIff _ _).mpr (h x y e),
    fun h x y e => (zeroIff _ _).mp (h x y e)⟩

-- A merged cell only exposes its total. A fixed ratio a:b reconstructs
-- both entries if the following equations hold after clearing a+b.
def Splits (a b x y : R) :=
  (x+y)*a = (a+b)*x ∧ (x+y)*b = (a+b)*y

omit [OrderedScalar R] in
theorem splitIff (a b x y : R) : Splits a b x y ↔ x*b = y*a := by
  unfold Splits
  constructor
  · intro h
    have e := h.1
    rw [add_mul, add_mul, mul_comm a x, mul_comm b x] at e
    exact (cancel e).symm
  · intro h
    constructor
    · rw [add_mul, add_mul, mul_comm a x, mul_comm b x, h]
    · rw [add_mul, add_mul, mul_comm a y, mul_comm b y, h]

-- The same split must work for both distributions without being told
-- which one generated the total. This is recovery of distributions,
-- a different question from recovering the label of a particular sample.
def CommonSplit (p₁ q₁ p₂ q₂ : R) :=
  ∃ a b, Positive a ∧ Positive b ∧ Splits a b p₁ p₂ ∧ Splits a b q₁ q₂

-- The cross-product test in 738f3c9:ToN/Kernel/Time.lean, strict_erasure_drop.
-- Positivity of the first pair supplies a candidate split.
theorem commonSplitIff {p₁ p₂ : R} (hp₁ : Positive p₁) (hp₂ : Positive p₂) (q₁ q₂ : R) :
    CommonSplit p₁ q₁ p₂ q₂ ↔ p₁*q₂ = p₂*q₁ := by
  constructor
  · rintro ⟨a,b,_,hb,hp,hq⟩
    have ep := (splitIff _ _ _ _).mp hp
    have eq := (splitIff _ _ _ _).mp hq
    have e : p₁*q₂*b = p₂*q₁*b := by
      rw [mul_comm p₁ q₂, mul_assoc q₂, ep, mul_left_comm q₂ p₂, ← eq, mul_assoc]
    have d : (p₁*q₂ + -(p₂*q₁))*b = 0 := by
      rw [add_mul, neg_mul, e, add_neg]
    have z := (domain d).resolve_right hb.2
    exact cancel (a := -(p₂*q₁)) (by rw [add_comm _ (p₁*q₂), z, neg_add_self])
  · intro h
    exact ⟨p₁,p₂,hp₁,hp₂,(splitIff _ _ _ _).mpr (mul_comm _ _),
      (splitIff _ _ _ _).mpr ((mul_comm _ _).trans (h.symm.trans (mul_comm _ _)))⟩

end FTN.Erasure

/-! ### Minimal observations for lossless recovery -/
namespace FTN.Erasure
universe u v w z j
variable {S : Type u} {Y : Type v} {X : Type w} {Z : Type z}

-- A test for a proposed reading only has to answer correctly at outputs
-- that occur. It need not compute an X at an unreachable output.
def Identifies (f : S → Y) (p : S → X) :=
  ∃ test : Y → X → Prop, ∀ s x, test (f s) x ↔ p s = x

theorem identifiesIff (f : S → Y) (p : S → X) :
    Identifies f p ↔ ∀ s t, f s = f t → p s = p t := by
  constructor
  · rintro ⟨test,h⟩ s t e
    apply (h s _).mp
    rw [e]
    exact (h t _).mpr rfl
  · intro h
    refine ⟨fun y x => ∃ t, f t = y ∧ p t = x, fun s x => ?_⟩
    exact ⟨fun ⟨t,e,a⟩ => (h t s e).symm.trans a, fun a => ⟨s,rfl,a⟩⟩

theorem identifiesLosslessIff {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R]
    [Hamilton.Scalar R] [Hamilton.OrderedScalar R] (f : S → Y) (p : S → R) :
    Identifies f p ↔ ∀ s t, f s = f t → loss (p s) (p t) = 0 :=
  (identifiesIff _ _).trans
    ⟨fun h s t e => (zeroIff _ _).mpr (h s t e),
     fun h s t e => (zeroIff _ _).mp (h s t e)⟩

-- For a total decoder, a representative for each used output suffices.
-- The choice on unused outputs may be arbitrary.
theorem recoverOnImage (f : S → Y) (p : S → X) (pick : Y → S)
    (onImage : ∀ s, f (pick (f s)) = f s) :
    Recoverable f p ↔ Identifies f p := by
  refine Iff.trans ?_ (identifiesIff f p).symm
  constructor
  · rintro ⟨read,h⟩ s t e
    exact (h s).symm.trans ((congrArg read e).trans (h t))
  · exact fun h => ⟨fun y => p (pick y),fun s => h _ _ (onImage s)⟩

theorem totalGap :
    Identifies (fun _ : Empty => ()) id ∧ ¬ Recoverable (fun _ : Empty => ()) id :=
  ⟨(identifiesIff _ _).mpr (fun s => nomatch s),fun ⟨read,_⟩ => nomatch read ()⟩

-- All possible measurements reduce to a single kind of experiment:
-- try to merge a pair. Arbitrary test outputs need no equality oracle.
variable {I : Type j}

def Separates (probe : I → X → Z) :=
  ∀ x y, (∀ i, probe i x = probe i y) → x = y

theorem probesIff (probe : I → X → Z) :
    (∀ {A : Type u} {B : Type v} (f : A → B) (p : A → X),
      (∀ i, Identifies f (fun a => probe i (p a))) → Identifies f p) ↔
    Separates probe := by
  constructor
  · intro all x y agree
    let p : ULift.{u} Bool → X := fun a => if a.down then x else y
    let f : ULift.{u} Bool → PUnit.{v+1} := fun _ => ⟨⟩
    have h : ∀ i, Identifies f (fun a => probe i (p a)) := by
      intro i
      apply (identifiesIff _ _).mpr
      rintro ⟨a⟩ ⟨b⟩ _
      cases a <;> cases b
      · rfl
      · exact (agree i).symm
      · exact agree i
      · rfl
    exact (identifiesIff f p).mp (all f p h) ⟨true⟩ ⟨false⟩ rfl
  · intro sep A B f p h
    exact (identifiesIff _ _).mpr fun a b e =>
      sep _ _ fun i => (identifiesIff _ _).mp (h i) a b e

-- Probe "is this state a?" only for selected a. Exactly the selections
-- that leave at most one state untested preserve every distinction.
def singletonProbe [DecidableEq X] (selected : X → Prop) (a : Subtype selected) (x : X) :=
  decide (a.val = x)

theorem singletonsIff [DecidableEq X] (selected : X → Prop) :
    Separates (singletonProbe selected) ↔
      ∀ x y, ¬ selected x → ¬ selected y → x = y := by
  constructor
  · intro sep x y hx hy
    apply sep x y
    intro a
    have ex : a.val ≠ x := fun e => hx (e ▸ a.property)
    have ey : a.val ≠ y := fun e => hy (e ▸ a.property)
    exact (decide_eq_false ex).trans (decide_eq_false ey).symm
  · intro atMostOne x y agree
    by_cases e : x = y
    · exact e
    · refine atMostOne x y (fun sx => e ?_) (fun sy => e (Eq.symm ?_))
      · exact of_decide_eq_true ((agree ⟨x,sx⟩).symm.trans (decide_eq_true rfl))
      · exact of_decide_eq_true ((agree ⟨y,sy⟩).trans (decide_eq_true rfl))

end FTN.Erasure

namespace FTN.Erasure
open Stages

-- Use the same finite rooms as the no-hotel theorem.
theorem roomSum (n m : Nat) : Nonempty (Iso (Rooms (n+m)) (Rooms m ⊕ Rooms n)) := by
  induction m with
  | zero =>
    exact ⟨⟨.inr,Sum.elim Empty.elim id,fun _ => rfl,
      fun | .inr _ => rfl | .inl e => nomatch e⟩⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    let f : Unit ⊕ Rooms (n+m) → (Unit ⊕ Rooms m) ⊕ Rooms n :=
      fun | .inl u => .inl (.inl u)
          | .inr x => Sum.map Sum.inr id (e.f x)
    let g : (Unit ⊕ Rooms m) ⊕ Rooms n → Unit ⊕ Rooms (n+m) :=
      fun | .inl (.inl u) => .inl u
          | .inl (.inr x) => .inr (e.g (.inl x))
          | .inr y => .inr (e.g (.inr y))
    refine ⟨⟨f,g,?_,?_⟩⟩
    · rintro (u|x)
      · rfl
      · change g (Sum.map Sum.inr id (e.f x)) = _
        have h := e.left x
        cases a : e.f x <;> rw [a] at h <;> exact congrArg Sum.inr h
    · rintro ((u|x)|y)
      · rfl
      · change Sum.map Sum.inr id (e.f (e.g (.inl x))) = _
        rw [e.right]
        rfl
      · change Sum.map Sum.inr id (e.f (e.g (.inr y))) = _
        rw [e.right]
        rfl

theorem roomsIff (n m : Nat) :
    (∃ f : Rooms n → Rooms m, ∀ x y, f x = f y → x = y) ↔ n ≤ m := by
  have grow : ∀ a b, a ≤ b → ∃ f : Rooms a → Rooms b, ∀ x y, f x = f y → x = y := by
    intro a b h
    induction h with
    | refl => exact ⟨id,fun _ _ e => e⟩
    | step _ ih =>
      obtain ⟨f,hf⟩ := ih
      exact ⟨fun x => Sum.inr (f x), fun x y e => hf x y (Sum.inr.inj e)⟩
  refine ⟨?_, grow n m⟩
  rintro ⟨f,h⟩
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨g,k⟩ := grow (m+1) n lt
  exact finite_no_embedding m (fun x => f (g x)) (fun x y e => k x y (h _ _ e))

-- Every binary pattern has a room, with pointwise round trips in both directions.
theorem binaryTable (k : Nat) :
    ∃ (probe : Rooms k → Rooms (2^k) → Bool) (write : (Rooms k → Bool) → Rooms (2^k)),
      Separates probe ∧ ∀ b i, probe i (write b) = b i := by
  induction k with
  | zero =>
    refine ⟨(fun i => nomatch i),fun _ => .inl (),?_,(fun _ i => nomatch i)⟩
    rintro (_|x) (_|y) _
    · rfl
    · exact nomatch y
    · exact nomatch x
    · exact nomatch x
  | succ k ih =>
    obtain ⟨probe,write,sep,back⟩ := ih
    rw [Nat.pow_succ,Nat.mul_two]
    obtain ⟨e⟩ := roomSum (2^k) (2^k)
    let read : Unit ⊕ Rooms k → Rooms (2^k) ⊕ Rooms (2^k) → Bool :=
      fun | .inl _ => Sum.elim (fun _ => false) (fun _ => true)
          | .inr i => Sum.elim (probe i) (probe i)
    refine ⟨fun i x => read i (e.f x), fun b => e.g
      ((if b (.inl ()) then Sum.inr else Sum.inl) (write (fun i => b (.inr i)))),?_,?_⟩
    · intro x y h
      have eq : e.f x = e.f y := by
        change ∀ i : Unit ⊕ Rooms k, read i (e.f x) = read i (e.f y) at h
        generalize e.f x = a, e.f y = b at h ⊢
        cases a <;> cases b
        · exact congrArg Sum.inl (sep _ _ (fun i => h (.inr i)))
        · exact nomatch h (.inl ())
        · exact nomatch h (.inl ())
        · exact congrArg Sum.inr (sep _ _ (fun i => h (.inr i)))
      exact (e.left x).symm.trans ((congrArg e.g eq).trans (e.left y))
    · intro b i
      dsimp only
      rw [e.right]
      rcases i with ⟨⟨⟩⟩|i
      · cases b (.inl ()) <;> rfl
      · cases b (.inl ()) <;> exact back (fun i => b (.inr i)) i

theorem binaryMinimum (n k : Nat) :
    (∃ probe : Rooms k → Rooms n → Bool, Separates probe) ↔ n ≤ 2^k := by
  obtain ⟨p,w,sep,back⟩ := binaryTable k
  refine Iff.trans ?_ (roomsIff n (2^k))
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨fun x => w (fun i => q i x), fun x y e => hq x y fun i => ?_⟩
    exact (back (fun i => q i x) i).symm.trans ((congrArg (p i) e).trans
      (back (fun i => q i y) i))
  · rintro ⟨f,hf⟩
    exact ⟨fun i x => p i (f x),fun x y h => hf _ _ (sep _ _ h)⟩

end FTN.Erasure

/-! ### Finite comparison laws and binary capacity -/
namespace FTN.Erasure
open Stages Arithmetic

-- Compare positive alphabet sizes. Adjoining the same independent
-- factor on both sides preserves and reflects the comparison.
-- The same conditions can be tested independently on positive sizes.
namespace SizeOrder
variable (r : Nat → Nat → Prop)
def Monotone := ∀ {a b}, 0 < a → a ≤ b → r a b
def Transitive := ∀ {a b c}, 0 < a → 0 < b → 0 < c → r a b → r b c → r a c
def Scales := ∀ {a b c}, 0 < a → 0 < b → 0 < c → r a b → r (c*a) (c*b)
def Cancels := ∀ {a b c}, 0 < a → 0 < b → 0 < c → r (c*a) (c*b) → r a b
def Nontrivial := ∃ a b, 0 < a ∧ 0 < b ∧ ¬ r a b
end SizeOrder

open SizeOrder
structure SizeOrder (r : Nat → Nat → Prop) : Prop where
  mono : Monotone r
  trans : Transitive r
  scales : Scales r
  cancels : Cancels r
  nontrivial : Nontrivial r

theorem SizeOrder.factor {r} (h : SizeOrder r) {a b c} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    r (c*a) (c*b) ↔ r a b := ⟨h.cancels ha hb hc,h.scales ha hb hc⟩

theorem ordinarySize : SizeOrder (· ≤ ·) :=
  ⟨fun _ => id,fun _ _ _ => Nat.le_trans,
   fun _ _ _ => Nat.mul_le_mul_left _,fun _ _ c e => Nat.le_of_mul_le_mul_left e c,
   ⟨2,1,by decide,by decide,Nat.not_le_of_lt (by decide)⟩⟩

-- Collapsing a single bit would collapse all positive sizes.
theorem bitStrict {r} (h : SizeOrder r) : ¬ r 2 1 := by
  intro collapse
  have shrink (n : Nat) : r (n+1) 1 := by
    induction n with
    | zero => exact h.mono (Nat.zero_lt_succ _) (Nat.le_refl _)
    | succ n ih =>
      have hn := Nat.zero_lt_succ n
      have e := (h.factor (by decide) (by decide) hn).mpr collapse
      rw [Nat.mul_two, Nat.mul_one] at e
      have le : n+1+1 ≤ n+1+(n+1) := Nat.add_le_add_left hn _
      exact h.trans (Nat.zero_lt_succ _) hn (by decide)
        (h.trans (Nat.zero_lt_succ _) (Nat.add_pos_left hn _) hn
          (h.mono (Nat.zero_lt_succ _) le) e) ih
  obtain ⟨a,b,ha,hb,no⟩ := h.nontrivial
  cases a with
  | zero => exact Nat.lt_irrefl _ ha
  | succ a => exact no (h.trans ha (by decide) hb (shrink a) (h.mono (by decide) hb))

-- Enough copies of any strict increase can carry a whole extra bit.
theorem amplify {a b : Nat} (ha : 0 < a) (lt : a < b) : 2*a^a ≤ b^a := by
  have bound (k : Nat) : (a+k)*a^k ≤ a*(a+1)^k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.add_assoc, addMul, Nat.one_mul,
          ← mulAssoc, ← mulAssoc a, Nat.mul_succ, Nat.mul_comm (a^k) a]
      exact Nat.add_le_add (Nat.mul_le_mul_right a ih)
        (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ a) k))
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [← mulAssoc, Nat.mul_two]
  exact Nat.le_trans (bound a) (Nat.mul_le_mul_left a (Nat.pow_le_pow_left lt a))

theorem sizeIff {r} (h : SizeOrder r) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    r a b ↔ a ≤ b := by
  refine ⟨fun e => Nat.le_of_not_lt fun lt => bitStrict h ?_, h.mono ha⟩
  have copies (k : Nat) : r (a^k) (b^k) := by
    induction k with
    | zero => exact h.mono (by decide : 0 < 1) (Nat.le_refl _)
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      apply h.trans (Nat.mul_pos (Nat.pow_pos ha) ha) (Nat.mul_pos (Nat.pow_pos ha) hb)
        (Nat.mul_pos (Nat.pow_pos hb) hb) ((h.factor ha hb (Nat.pow_pos ha)).mpr e)
      rw [Nat.mul_comm _ b, Nat.mul_comm (b^k) b]
      exact (h.factor (Nat.pow_pos ha) (Nat.pow_pos hb) hb).mpr ih
  apply (h.factor (by decide) (by decide) (Nat.pow_pos (n := b) hb)).mp
  rw [Nat.mul_one, Nat.mul_comm _ 2]
  have d := Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n := b) hb)
  exact h.trans d (Nat.pow_pos ha) (Nat.pow_pos hb) (h.mono d (amplify hb lt)) (copies b)

-- For q > 0 these are precisely the rational upper cuts p/q of log₂ n.
-- No logarithm or real-number implementation occurs in the comparison.
theorem binaryRate {r} (h : SizeOrder r) {n : Nat} (hn : 0 < n) (p q : Nat) :
    r (n^q) (2^p) ↔ ∃ probe : Rooms p → Rooms (n^q) → Bool, Separates probe :=
  (sizeIff h (Nat.pow_pos hn) (Nat.pow_pos (by decide))).trans
    (binaryMinimum (n^q) p).symm

theorem sizeOrderIff (r : Nat → Nat → Prop) :
    SizeOrder r ↔ ∀ a b, 0 < a → 0 < b → (r a b ↔ a ≤ b) := by
  refine ⟨fun h _ _ => sizeIff h,fun e => ?_⟩
  exact ⟨fun ha le => (e _ _ ha (Nat.lt_of_lt_of_le ha le)).mpr le,
    fun ha hb hc p q => (e _ _ ha hc).mpr (Nat.le_trans ((e _ _ ha hb).mp p) ((e _ _ hb hc).mp q)),
    fun ha hb hc p => (e _ _ (Nat.mul_pos hc ha) (Nat.mul_pos hc hb)).mpr
      (Nat.mul_le_mul_left _ ((e _ _ ha hb).mp p)),
    fun ha hb hc p => (e _ _ ha hb).mpr
      (Nat.le_of_mul_le_mul_left ((e _ _ (Nat.mul_pos hc ha) (Nat.mul_pos hc hb)).mp p) hc),
    ⟨2,1,by decide,by decide,fun p => Nat.not_le_of_lt (by decide : 1 < 2)
      ((e 2 1 (by decide) (by decide)).mp p)⟩⟩

-- All five are necessary in this menu. Each relation violates one law.
theorem sizeIndependent :
    (∃ r, ¬ Monotone r ∧ Transitive r ∧ Scales r ∧ Cancels r ∧ Nontrivial r) ∧
    (∃ r, Monotone r ∧ ¬ Transitive r ∧ Scales r ∧ Cancels r ∧ Nontrivial r) ∧
    (∃ r, Monotone r ∧ Transitive r ∧ ¬ Scales r ∧ Cancels r ∧ Nontrivial r) ∧
    (∃ r, Monotone r ∧ Transitive r ∧ Scales r ∧ ¬ Cancels r ∧ Nontrivial r) ∧
    (∃ r, Monotone r ∧ Transitive r ∧ Scales r ∧ Cancels r ∧ ¬ Nontrivial r) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨Eq, fun h => (by decide : 1 ≠ 2) (h (by decide) (by decide)),
      fun _ _ _ => Eq.trans,fun _ _ _ => congrArg (_ * ·),fun _ _ c => mulCancel c,
      ⟨2,1,by decide,by decide,by decide⟩⟩
  · refine ⟨fun a b => 2*a ≤ 3*b, fun _ le => Nat.le_trans (Nat.mul_le_mul_left 2 le)
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)),?_,?_,?_,⟨2,1,by decide,by decide,by decide⟩⟩
    · exact fun h => (by decide : ¬ 2*9 ≤ 3*4)
        (@h 9 6 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    · intro a b c _ _ _ e
      change 2*(c*a) ≤ 3*(c*b)
      rw [← mulAssoc, ← mulAssoc, Nat.mul_comm 2 c, Nat.mul_comm 3 c, mulAssoc, mulAssoc]
      exact Nat.mul_le_mul_left c e
    · intro a b c _ _ hc e
      change 2*(c*a) ≤ 3*(c*b) at e
      rw [← mulAssoc, ← mulAssoc, Nat.mul_comm 2 c, Nat.mul_comm 3 c, mulAssoc, mulAssoc] at e
      exact Nat.le_of_mul_le_mul_left e hc
  · refine ⟨fun a b => a ≤ b ∨ a ≤ 2, fun _ => Or.inl,?_,?_,?_,⟨3,1,by decide,by decide,by decide⟩⟩
    · rintro a b c _ _ _ (e|e) (f|f)
      · exact Or.inl (Nat.le_trans e f)
      · exact Or.inr (Nat.le_trans e f)
      · exact Or.inr e
      · exact Or.inr e
    · exact fun h => (by decide : ¬ (2*2 ≤ 2*1 ∨ 2*2 ≤ 2))
        (@h 2 1 2 (by decide) (by decide) (by decide) (by decide))
    · exact fun _ _ hc e => e.imp (fun le => Nat.le_of_mul_le_mul_left le hc)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ hc))
  · refine ⟨fun a b => a ≤ b ∨ 1 < b, fun _ => Or.inl,?_,?_,?_,⟨2,1,by decide,by decide,by decide⟩⟩
    · rintro a b c _ _ _ (e|e) (f|f)
      · exact Or.inl (Nat.le_trans e f)
      · exact Or.inr f
      · exact Or.inr (Nat.lt_of_lt_of_le e f)
      · exact Or.inr f
    · exact fun _ _ hc e => e.imp (Nat.mul_le_mul_left _)
        (fun lt => Nat.lt_of_lt_of_le lt (Nat.le_mul_of_pos_left _ hc))
    · exact fun h => (by decide : ¬ (2 ≤ 1 ∨ 1 < 1))
        (@h 2 1 2 (by decide) (by decide) (by decide) (by decide))
  · exact ⟨fun _ _ => True,fun _ _ => trivial,fun _ _ _ _ _ => trivial,
      fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,fun ⟨_,_,_,_,h⟩ => h trivial⟩

end FTN.Erasure

/-! ### Recover finite transport from binary observations

No prior encoding on a finite alphabet is required. If the larger
alphabet can be distinguished in k bits, so can the smaller one. One
sample may hide strict growth by rounding. A block of m samples suffices
to test a target alphabet of size m against *every* challenger.
-/
namespace FTN.Erasure
open Stages Capacity

-- Choosing finitely many preimages uses only induction on Rooms.
theorem selectFinite {B : Type} (n : Nat) (P : Rooms n → B → Prop)
    (h : ∀ a, ∃ b, P a b) : ∃ f : Rooms n → B, ∀ a, P a (f a) := by
  induction n with
  | zero => exact ⟨Empty.elim, fun a => nomatch a⟩
  | succ n ih =>
    obtain ⟨b,e⟩ := h (.inl ())
    obtain ⟨f,hf⟩ := ih (fun a => P (.inr a)) (fun a => h (.inr a))
    exact ⟨Sum.elim (fun _ => b) f,fun | .inl _ => e | .inr a => hf a⟩

theorem finiteCapacity (n m : Nat) : Carries (Rooms n) (Rooms m) ↔ n ≤ m := by
  constructor
  · rintro ⟨read,all⟩
    obtain ⟨f,h⟩ := selectFinite n (fun a b => read b = some a) all
    exact (roomsIff _ _).mp ⟨f,fun x y e =>
      Option.some.inj ((h x).symm.trans ((congrArg read e).trans (h y)))⟩
  · intro le
    induction le with
    | refl => exact Capacity.identity _
    | step _ ih =>
      obtain ⟨read,h⟩ := ih
      exact ⟨Sum.elim (fun _ => none) read, fun x =>
        (h x).elim (fun y e => ⟨.inr y,e⟩)⟩

theorem roundUp {n : Nat} (pos : 0 < n) : ∃ k : Nat, n ≤ 2^k ∧ 2^k < 2*n := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ n ih =>
    cases n with
    | zero => exact ⟨0,by decide,by decide⟩
    | succ n =>
      obtain ⟨k,l,r⟩ := ih (Nat.succ_pos n)
      rcases Nat.eq_or_lt_of_le l with eq|gt
      · refine ⟨k+1,?_,?_⟩ <;> rw [Nat.pow_succ,← eq,Nat.mul_comm _ 2]
        · rw [Nat.two_mul]
          exact Nat.add_le_add_left (Nat.succ_pos _) _
        · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)
      · exact ⟨k,gt,Nat.lt_trans r (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide))⟩

def Fits (n k : Nat) := ∃ probe : Rooms k → Rooms n → Bool, Separates probe

-- The same k tests all n, chosen using m alone.
theorem oneBudget {m : Nat} (hm : 0 < m) :
    ∃ k, ∀ n, Carries (Rooms n) (Rooms m) ↔ Fits (n^m) k := by
  obtain ⟨k,ok,small⟩ := roundUp (Nat.pow_pos (n := m) hm)
  refine ⟨k,fun n => (finiteCapacity _ _).trans (Iff.trans ?_ (binaryMinimum _ _).symm)⟩
  exact ⟨fun le => Nat.le_trans (Nat.pow_le_pow_left le m) ok,fun fit =>
    Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge (Nat.le_trans (amplify hm gt) fit) small)⟩

-- A rule on positive sizes satisfying the comparison laws induces the
-- same reachability as finite lossless representation.
theorem finiteTransport {r : Nat → Nat → Prop} (h : SizeOrder (Transport.Reach r))
    {n m} (hn : 0 < n) (hm : 0 < m) :
    Transport.Reach r n m ↔ Carries (Rooms n) (Rooms m) :=
  (sizeIff h hn hm).trans (finiteCapacity n m).symm

end FTN.Erasure

/-! ### A minimal checklist that forces finite transport

Start with any moves between finite sizes, including size zero. Use
reachability for comparison, so transitivity comes for free. A move
adjoining one possibility need only be reachable. A common positive
factor represents adjoining an independent finite system on both sides.
Require that at least one comparison between *positive* sizes fails.
Otherwise all nonempty systems could be indistinguishable.
-/
namespace FTN.Finite
open Transport Stages Capacity Erasure

abbrev Moves := Nat → Nat → Prop
def Expand (R : Moves) := ∀ n, Reach R n (n+1)
def Scale (R : Moves) := ∀ {a b c}, 0 < c → Reach R a b → Reach R (c*a) (c*b)
def Cancel (R : Moves) := ∀ {a b c}, 0 < c → Reach R (c*a) (c*b) → Reach R a b
def Nontrivial (R : Moves) := SizeOrder.Nontrivial (Reach R)
def Laws (R : Moves) := Expand R ∧ Scale R ∧ Cancel R ∧ Nontrivial R

variable {R : Moves}

theorem orderIff : Laws R ↔ ∀ a b, Reach R a b ↔ a ≤ b := by
  constructor
  · rintro ⟨step,scale,cancel,sep⟩
    have mono {a b} (le : a ≤ b) : Reach R a b := by
      induction le with
      | refl => exact .here
      | step _ ih => exact ih.trans (step _)
    have h : SizeOrder (Reach R) := ⟨fun _ => mono,fun _ _ _ => Reach.trans,
      fun _ _ => scale,fun _ _ => cancel,sep⟩
    intro a b
    refine ⟨fun e => ?_, mono⟩
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      cases b with
      | succ b => exact (sizeIff h (Nat.succ_pos _) (Nat.succ_pos _)).mp e
      | zero =>
        have back := scale (by decide : 0 < 2) ((mono (Nat.succ_pos a)).trans e)
        rw [Nat.mul_zero, Nat.mul_one] at back
        exact (bitStrict h (back.trans (step 0))).elim
  · intro h
    exact ⟨fun n => (h _ _).mpr (Nat.le_succ n),
      fun _ e => (h _ _).mpr (Nat.mul_le_mul_left _ ((h _ _).mp e)),
      fun pos e => (h _ _).mpr (Nat.le_of_mul_le_mul_left ((h _ _).mp e) pos),
      ⟨2,1,by decide,by decide,fun e => (by decide : ¬ 2 ≤ 1) ((h _ _).mp e)⟩⟩

theorem decoderIff : Laws R ↔ ∀ n m, Reach R n m ↔ Carries (Rooms n) (Rooms m) :=
  orderIff.trans ⟨fun h n m => (h n m).trans (finiteCapacity _ _).symm,
    fun h n m => (h n m).trans (finiteCapacity _ _)⟩

-- The unique least direct rule adds one state. Any longer primitive
-- can be removed, even when all the rest are removed simultaneously.
def Next (a b : Nat) := a+1 = b

theorem nextOrder (a b) : Reach Next a b ↔ a ≤ b := by
  constructor
  · intro e
    induction e with
    | here => exact Nat.le_refl _
    | step _ h ih => exact Nat.le_trans (Nat.le_succ_of_le ih) (Nat.le_of_eq h)
  · intro e
    induction e with
    | refl => exact .here
    | step _ ih => exact .step ih rfl

theorem leastSteps (h : Laws R) : Least R Next := by
  have order := orderIff.mp h
  refine ⟨fun a b => (order a b).trans (nextOrder a b).symm, ?_⟩
  intro S same a b e
  change a+1 = b at e
  subst b
  have c : Cover R a (a+1) := by
    refine ⟨h.1 a,Nat.ne_of_lt (Nat.lt_succ_self _),?_⟩
    intro z l r
    rcases Nat.eq_or_lt_of_le ((order _ _).mp l) with e|lt
    · exact .inl e.symm
    · exact .inr (Nat.le_antisymm ((order _ _).mp r) lt)
  exact c.forced same

theorem exhaustive : Stages.Checklist.Exhaustive Agree (Passes Laws) (guarantee Next) :=
  (exhaustiveIffReachability (allows := Laws) (orderIff.mpr nextOrder)).mpr
    (fun _ _ h g x y => (orderIff.mp h x y).trans (orderIff.mp g x y).symm)

-- A reflexive and transitive relation can be its own presentation.
theorem closed (r : Moves) (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (a b : Nat) : Reach r a b ↔ r a b := by
  refine ⟨fun h => ?_,fun e => .step .here e⟩
  induction h with
  | here => exact refl _
  | step _ e ih => exact trans ih e

-- Stay put, allow small sources to shrink, allow nontrivial targets
-- to absorb everything, or allow all moves.
theorem independent :
    (∃ R, ¬ Expand R ∧ Scale R ∧ Cancel R ∧ Nontrivial R) ∧
    (∃ R, Expand R ∧ ¬ Scale R ∧ Cancel R ∧ Nontrivial R) ∧
    (∃ R, Expand R ∧ Scale R ∧ ¬ Cancel R ∧ Nontrivial R) ∧
    (∃ R, Expand R ∧ Scale R ∧ Cancel R ∧ ¬ Nontrivial R) := by
  refine ⟨?_,?_,?_,?_⟩
  · have r := @closed Eq (fun _ => rfl) (fun u v => Eq.trans u v)
    exact ⟨Eq, fun h => Nat.zero_ne_one ((r _ _).mp (h 0)),
      fun _ e => (r _ _).mpr (congrArg (_ * ·) ((r _ _).mp e)),
      fun p e => (r _ _).mpr (Nat.eq_of_mul_eq_mul_left p ((r _ _).mp e)),
      ⟨2,1,by decide,by decide,fun e => (by decide : 2 ≠ 1) ((r _ _).mp e)⟩⟩
  · let S : Moves := fun a b => a ≤ b ∨ a ≤ 2
    have r := @closed S (fun _ => .inl (Nat.le_refl _)) (fun u v =>
      u.elim (fun e => v.imp (Nat.le_trans e) (Nat.le_trans e)) Or.inr)
    refine ⟨S,fun n => (r _ _).mpr (.inl (Nat.le_succ n)),?_,?_,
      ⟨3,1,by decide,by decide,fun e => (by decide : ¬ S 3 1) ((r _ _).mp e)⟩⟩
    · exact fun h => (by decide : ¬ S 4 2) ((r _ _).mp
        (h (by decide : 0 < 2) ((r 2 1).mpr (.inr (Nat.le_refl _)))))
    · exact fun p e => (r _ _).mpr (((r _ _).mp e).imp
        (fun le => Nat.le_of_mul_le_mul_left le p) (Nat.le_trans (Nat.le_mul_of_pos_left _ p)))
  · let S : Moves := fun a b => a ≤ b ∨ 1 < b
    have r := @closed S (fun _ => .inl (Nat.le_refl _)) (fun u v =>
      v.elim (fun e => u.imp (fun f => Nat.le_trans f e) (fun f => Nat.lt_of_lt_of_le f e)) Or.inr)
    refine ⟨S,fun n => (r _ _).mpr (.inl (Nat.le_succ n)),?_,?_,
      ⟨2,1,by decide,by decide,fun e => (by decide : ¬ S 2 1) ((r _ _).mp e)⟩⟩
    · exact fun p e => (r _ _).mpr (((r _ _).mp e).imp (Nat.mul_le_mul_left _)
        (fun gt => Nat.lt_of_lt_of_le gt (Nat.le_mul_of_pos_left _ p)))
    · exact fun h => (by decide : ¬ S 2 1) ((r _ _).mp
        (h (by decide : 0 < 2) ((r 4 2).mpr (.inr (by decide)))))
  · exact ⟨fun _ _ => True,fun _ => .step .here trivial,fun _ _ => .step .here trivial,
      fun _ _ => .step .here trivial,fun ⟨_,_,_,_,h⟩ => h (.step .here trivial)⟩

end FTN.Finite

/-! ### One checklist for the finite observer

The target only specifies answers about data capacity. It never mentions
the proposed moves. Agreement of all answers recovers their reachability,
which makes it possible to test all seven clauses at once.
-/
namespace FTN.Finite
open Transport Stages Capacity Erasure
variable {R : Moves} {D : Observer Nat}

def Answers (D : Observer Nat) :=
  ∀ P a, D P a ↔ ∀ b, Carries (Rooms a) (Rooms b) → P b

theorem answersIff (m : Maximal R D) : Answers D ↔ Laws R := by
  have reference : Answers (guarantee Next) := by
    intro P a
    exact ⟨fun h b fits => h b ((nextOrder _ _).mpr ((finiteCapacity _ _).mp fits)),
      fun h b path => h b ((finiteCapacity _ _).mpr ((nextOrder _ _).mp path))⟩
  have eqv := sameGuarantees m (existsMax Next)
  constructor
  · intro h
    have paths := eqv.mp (fun P a => (h P a).trans (reference P a).symm)
    exact orderIff.mpr fun a b => (paths a b).trans (nextOrder a b)
  · intro h
    have agree := eqv.mpr (leastSteps h).1
    exact fun P a => (agree P a).trans (reference P a)

structure Selection where
  sound : Bool
  persistent : Bool
  saturated : Bool
  expand : Bool
  scale : Bool
  cancel : Bool
  nontrivial : Bool

def Pass (s : Selection) (R : Moves) (D : Observer Nat) :=
  (s.sound → Sound D) ∧ (s.persistent → Persistent R D) ∧ (s.saturated → Saturated R D) ∧
  (s.expand → Expand R) ∧ (s.scale → Scale R) ∧ (s.cancel → Cancel R) ∧
  (s.nontrivial → Nontrivial R)

def all : Selection := ⟨true,true,true,true,true,true,true⟩

theorem realized : Pass all Next (guarantee Next) := by
  obtain ⟨s,p,k⟩ := three.mp (existsMax Next)
  obtain ⟨e,l,c,n⟩ := orderIff.mpr nextOrder
  exact ⟨fun _ => s,fun _ => p,fun _ => k,fun _ => e,fun _ => l,fun _ => c,fun _ => n⟩

-- The exact target for a pair: give the capacity answers and let
-- the moves reach precisely the states preserving every answer.
theorem characterization :
    Pass all R D ↔ Answers D ∧ ∀ x y, Below D x y ↔ Reach R x y := by
  constructor
  · rintro ⟨a,b,d,e,l,c,n⟩
    have m : Maximal R D := three.mpr ⟨a rfl,b rfl,d rfl⟩
    exact ⟨(answersIff m).mpr ⟨e rfl,l rfl,c rfl,n rfl⟩,recover m⟩
  · rintro ⟨h,paths⟩
    have m := existsMax Next
    have ref := (answersIff m).mpr (orderIff.mpr nextOrder)
    have same (P) (a) := (h P a).trans (ref P a).symm
    have eq (x y) : Reach R x y ↔ Reach Next x y := by
      refine (paths x y).symm.trans (Iff.trans ?_ (recover m _ _))
      exact ⟨fun p Q q => (same _ _).mp (p Q ((same _ _).mpr q)),
        fun p Q q => (same _ _).mpr (p Q ((same _ _).mp q))⟩
    have good : Maximal R D := by
      apply maximalIff.mpr
      intro P a
      exact (same _ _).trans ((sameGuarantees m (existsMax R)).mpr
        (fun x y => (eq x y).symm) P a)
    obtain ⟨a,b,d⟩ := three.mp good
    obtain ⟨e,l,c,n⟩ := (answersIff good).mp h
    exact ⟨fun _ => a, fun _ => b, fun _ => d, fun _ => e,
      fun _ => l, fun _ => c, fun _ => n⟩

-- Of the 128 selections, only the full checklist forces these answers.
-- A missing move law admits a maximal observer with different reachability.
-- A missing observer clause fails even with the moves fixed to Next.
theorem minimalChecklist (s : Selection) :
    (∀ R D, Pass s R D → Answers D) ↔ s = all := by
  constructor
  · intro force
    obtain ⟨x,y,z,t⟩ := orderIff.mpr nextOrder
    have need {D} (a : s.sound → Sound D) (b : s.persistent → Persistent Next D)
        (c : s.saturated → Saturated Next D) : Maximal Next D := by
      have p : Pass s Next D := ⟨a,b,c,fun _ => x,fun _ => y,fun _ => z,fun _ => t⟩
      have h := (answersIff (existsMax Next)).mpr (orderIff.mpr nextOrder)
      exact maximalIff.mpr fun P a => (force _ _ p P a).trans (h P a).symm
    obtain ⟨point,move⟩ := (enoughIff (R := Next) s.sound s.persistent s.saturated).mp (fun _ => need)
    have laws {R} (e : s.expand → Expand R) (l : s.scale → Scale R)
        (c : s.cancel → Cancel R) (n : s.nontrivial → Nontrivial R) : Laws R := by
      obtain ⟨a,b,d⟩ := three.mp (existsMax R)
      exact (answersIff (existsMax R)).mp (force _ _
        ⟨fun _ => a, fun _ => b, fun _ => d,e,l,c,n⟩)
    obtain ⟨⟨_,ne,v,w,o⟩,⟨_,i,nl,j,k⟩,⟨_,p,q,nc,r⟩,⟨_,u,g,h,nn⟩⟩ := independent
    have first := point 0
    have second := (move 0 1 rfl).resolve_right Nat.zero_ne_one
    have e : s.expand = true := Decidable.byContradiction fun no =>
      ne (laws (fun on => (no on).elim) (fun _ => v) (fun _ => w) (fun _ => o)).1
    have l : s.scale = true := Decidable.byContradiction fun no =>
      nl (laws (fun _ => i) (fun on => (no on).elim) (fun _ => j) (fun _ => k)).2.1
    have c : s.cancel = true := Decidable.byContradiction fun no =>
      nc (laws (fun _ => p) (fun _ => q) (fun on => (no on).elim) (fun _ => r)).2.2.1
    have n : s.nontrivial = true := Decidable.byContradiction fun no =>
      nn (laws (fun _ => u) (fun _ => g) (fun _ => h) (fun on => (no on).elim)).2.2.2
    cases s
    obtain ⟨rfl,rfl⟩ := first
    cases second
    cases e
    cases l
    cases c
    cases n
    rfl
  · rintro rfl R D pass
    exact (characterization.mp pass).1

end FTN.Finite

/-! ## Exact rational coordinates and Hurwitz integers -/
namespace FTN.Hamilton.Exact

open Scalar

/-- A shared denominator suffices for all four coordinates. Cross products
    compare actual values even when the chosen denominators differ. -/
structure Ratio (A : Type) where
  num : A
  den : Nat
  positive : 0 < den

abbrev H := Ratio (Q Int)
abbrev S := Ratio Int

def same (a b : H) := scale (Int.ofNat b.den) a.num = scale (Int.ofNat a.den) b.num
def sameScalar (a b : S) := Int.ofNat b.den * a.num = Int.ofNat a.den * b.num

def times (a b : H) : H :=
  ⟨mul a.num b.num, a.den*b.den, Nat.mul_pos a.positive b.positive⟩
def squareNorm (a : H) : S :=
  ⟨norm a.num, a.den*a.den, Nat.mul_pos a.positive a.positive⟩
def product (a b : S) : S :=
  ⟨a.num * b.num, a.den*b.den, Nat.mul_pos a.positive b.positive⟩

theorem ratioEq {A : Type} {a b : Ratio A} (f : a.num = b.num) (g : a.den = b.den) :
    a = b := by cases a; cases b; cases f; cases g; rfl

theorem assoc (a b c : H) : times (times a b) c = times a (times b c) :=
  ratioEq (associative a.num b.num c.num) (Integer.natAssoc a.den b.den c.den)

theorem composition (a b : H) :
    squareNorm (times a b) = product (squareNorm a) (squareNorm b) := by
  apply ratioEq (multiplicative a.num b.num)
  change a.den*b.den * (a.den*b.den) = a.den*a.den * (b.den*b.den)
  rw [Integer.natAssoc, ← Integer.natAssoc b.den, Nat.mul_comm b.den a.den,
    Integer.natAssoc a.den b.den b.den, Integer.natAssoc]

theorem scaleMul (a b : Q Int) (r s : Int) :
    mul (scale r a) (scale s b) = scale (r*s) (mul a b) := by
  rw [homogeneous, ← right_scalar b s, ← associative, right_scalar]
  apply Q.eq <;> exact (mul_assoc _ _ _).symm

theorem timesCongr {a b c d : H} (h : same a c) (k : same b d) :
    same (times a b) (times c d) :=
  (scaleMul _ _ (Int.ofNat c.den) (Int.ofNat d.den)).symm.trans
    ((congr (congrArg mul h) k).trans (scaleMul _ _ (Int.ofNat a.den) (Int.ofNat b.den)))

theorem scaleNorm (a : Q Int) (r : Int) : norm (scale r a) = (r*r)*norm a := by
  rw [← right_scalar, multiplicative, mul_comm (norm a)]
  change (r*r + 0*0 + (0*0 + 0*0))*_ = _
  rw [zero_mul, add_zero, add_zero, add_zero]

theorem normCongr {a b : H} (h : same a b) :
    sameScalar (squareNorm a) (squareNorm b) :=
  (scaleNorm _ (Int.ofNat b.den)).symm.trans
    ((congrArg norm h).trans (scaleNorm _ (Int.ofNat a.den)))

/-- The Hurwitz order contains precisely the four integral or four
    half-integral coordinates. They must use the same shift. -/
inductive Hurwitz
  | integral (a : Q Int)
  | half (a : Q Int)

def odd (x : Int) := (1+1)*x + 1

def value : Hurwitz → H
  | .integral a => ⟨a, 1, Nat.zero_lt_succ _⟩
  | .half a => ⟨⟨odd a.w, odd a.x, odd a.y, odd a.z⟩, 2, Nat.zero_lt_succ _⟩

theorem oddSquare (x : Int) : ∃ n : Nat, odd x * odd x = Int.ofNat (4*n+1) := by
  have sq (a : Nat) : odd (Int.ofNat a) * odd (Int.ofNat a) = Int.ofNat (4*(a*a+a)+1) := by
    change Int.ofNat ((2*a+1)*(2*a+1)) = _
    apply congrArg Int.ofNat
    have twice : 2*a + 2*a = 4*a := by
      rw [Nat.mul_comm 2 a, Nat.mul_comm 4 a]; exact (Nat.mul_add a 2 2).symm
    rw [Nat.mul_succ, Nat.succ_mul, ← Integer.natAssoc (2*a), Nat.mul_comm (2*a) 2,
      ← Integer.natAssoc 2, Integer.natAssoc (2*2), Nat.mul_add 4,
      ← Nat.add_assoc _ _ 1, Nat.add_assoc _ (2*a) (2*a), twice]
  cases x with
  | ofNat a => exact ⟨a*a+a, sq a⟩
  | negSucc a =>
    have op : odd (Int.negSucc a) = -odd (Int.ofNat a) := by
      change (1+1)* -(Int.ofNat a + 1) + 1 = -((1+1)*Int.ofNat a + 1)
      rw [mul_neg, mul_add, mul_one, neg_add, neg_add, add_assoc, add_assoc, neg_add_self,
        add_zero, neg_add]
    rw [op, neg_mul, mul_neg, neg_neg]
    exact ⟨a*a+a, sq a⟩

theorem integralNorm (x : Hurwitz) :
    ∃ n : Nat, norm (value x).num = Int.ofNat ((value x).den * (value x).den * n) := by
  cases x with
  | integral a =>
    obtain ⟨n, h⟩ := norm_nonneg a
    exact ⟨n, h.trans (congrArg Int.ofNat (Nat.one_mul n).symm)⟩
  | half a =>
    obtain ⟨w,hw⟩ := oddSquare a.w
    obtain ⟨x,hx⟩ := oddSquare a.x
    obtain ⟨y,hy⟩ := oddSquare a.y
    obtain ⟨z,hz⟩ := oddSquare a.z
    refine ⟨(w+x)+(y+z)+1, ?_⟩
    unfold norm dot
    dsimp only [value]
    rw [hw,hx,hy,hz]
    change Int.ofNat ((4*w+1 + (4*x+1)) + (4*y+1 + (4*z+1))) =
      Int.ofNat (4*((w+x)+(y+z)+1))
    apply congrArg Int.ofNat
    have h (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
      rw [Nat.add_assoc, Nat.add_left_comm b, ← Nat.add_assoc]
    rw [h (4*w) 1, h (4*y) 1, h (4*w+4*x), Nat.mul_succ, Nat.mul_add, Nat.mul_add,
      Nat.mul_add]

def nat (n : Nat) : S := ⟨Int.ofNat n, 1, Nat.zero_lt_succ 0⟩

theorem hurwitzNorm (x : Hurwitz) :
    ∃ n, sameScalar (squareNorm (value x)) (nat n) := by
  obtain ⟨n, h⟩ := integralNorm x
  exact ⟨n, (one_mul (norm (value x).num)).trans h⟩

theorem orderedFactors :
    let a := value (.integral oneI)
    let b := value (.integral oneJ)
    let c := value (.integral oneIJK)
    sameScalar (squareNorm a) (nat 2) ∧ sameScalar (squareNorm b) (nat 2) ∧
      same (times a b) c ∧ ¬same (times b a) c ∧ sameScalar (squareNorm c) (nat 4) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  intro h
  have : Int.negSucc 0 = Int.ofNat 1 := congrArg Q.z h
  cases this

/-- Combine two rational coordinates without reducing their fractions. -/
theorem pair (a b : S) :
    ∃ (d : Nat) (x y : Int), 0 < d ∧
      Int.ofNat a.den * x = Int.ofNat d * a.num ∧
      Int.ofNat b.den * y = Int.ofNat d * b.num := by
  refine ⟨a.den * b.den, Int.ofNat b.den * a.num, Int.ofNat a.den * b.num,
    Nat.mul_pos a.positive b.positive, (mul_assoc _ _ _).symm, ?_⟩
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

/-- Every four independently chosen fractions have a representation with one
    positive denominator. The original (p - n)/(d+1) is ⟨Z p n, d+1, _⟩. -/
theorem common (w x y z : S) :
    ∃ a : H, sameScalar ⟨a.num.w, a.den, a.positive⟩ w ∧
      sameScalar ⟨a.num.x, a.den, a.positive⟩ x ∧
      sameScalar ⟨a.num.y, a.den, a.positive⟩ y ∧
      sameScalar ⟨a.num.z, a.den, a.positive⟩ z := by
  obtain ⟨d,u,v,hd,hu,hv⟩ := pair w x
  obtain ⟨e,r,s,he,hr,hs⟩ := pair y z
  have expand (a : S) (p : Int) (b c : Nat)
      (h : Int.ofNat a.den * p = Int.ofNat b * a.num) :
      Int.ofNat a.den * (Int.ofNat c * p) = Int.ofNat (b*c) * a.num := by
    rw [mul_left_comm, h, mul_left_comm]
    exact (mul_assoc _ _ _).symm
  refine ⟨⟨⟨Int.ofNat e * u, Int.ofNat e * v, Int.ofNat d * r, Int.ofNat d * s⟩,
      d*e, Nat.mul_pos hd he⟩, expand w u d e hu, expand x v d e hv, ?_, ?_⟩
  · have h := expand y r e d hr
    rw [Nat.mul_comm e d] at h
    exact h
  · have h := expand z s e d hs
    rw [Nat.mul_comm e d] at h
    exact h

theorem rationalDefinite (a : H) : (squareNorm a).num = 0 ↔ a.num = scalar 0 :=
  definite a.num

theorem rationalDomain (a b : H) (h : (times a b).num = scalar 0) :
    a.num = scalar 0 ∨ b.num = scalar 0 := noZeroDivisors a.num b.num h

end FTN.Hamilton.Exact

namespace FTN.Hamilton.Exact

open Scalar

theorem cancelFactor {a b c : Int} (h : c ≠ 0) (e : c*a = c*b) : a = b := by
  have hz : c * (a + -b) = 0 := by rw [mul_add, mul_neg, e, add_neg]
  have hn := (OrderedScalar.domain hz).resolve_left h
  exact cancel (a := -b) (((add_comm _ _).trans hn).trans (neg_add_self b).symm)

theorem scalarTrans {a b c : S} (u : sameScalar a b) (v : sameScalar b c) :
    sameScalar a c := by
  apply cancelFactor (c := Int.ofNat b.den)
  · exact fun h => (Nat.ne_of_gt b.positive) (Int.ofNat.inj h)
  unfold sameScalar at u v
  rw [mul_left_comm, u, mul_left_comm (Int.ofNat b.den), ← v, mul_left_comm]

theorem scalarEquivalence : Equivalence sameScalar :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => scalarTrans h k⟩

theorem equivalence : Equivalence same := by
  refine ⟨fun _ => rfl, fun h => Eq.symm h, ?_⟩
  intro a b c h k
  have coord (f : Q Int → Int) (p : ∀ r q, f (scale r q) = r*f q) :
      f (scale (Int.ofNat c.den) a.num) = f (scale (Int.ofNat a.den) c.num) := by
    rw [p,p]
    apply scalarTrans (a := ⟨f a.num,a.den,a.positive⟩) (b := ⟨f b.num,b.den,b.positive⟩)
      (c := ⟨f c.num,c.den,c.positive⟩)
    · exact (p _ _).symm.trans ((congrArg f h).trans (p _ _))
    · exact (p _ _).symm.trans ((congrArg f k).trans (p _ _))
  exact Q.eq (coord Q.w (fun _ _ => rfl)) (coord Q.x (fun _ _ => rfl))
    (coord Q.y (fun _ _ => rfl)) (coord Q.z (fun _ _ => rfl))

theorem normUnique {a b : H} (u : same a b) {m n : Nat}
    (h : sameScalar (squareNorm a) (nat m)) (k : sameScalar (squareNorm b) (nat n)) :
    m = n := by
  have e := scalarTrans (scalarEquivalence.symm h) (scalarTrans (normCongr u) k)
  change (1 : Int) * Int.ofNat m = 1 * Int.ofNat n at e
  rw [one_mul, one_mul] at e
  exact Int.ofNat.inj e

theorem normProduct {a b : H} {m n : Nat}
    (h : sameScalar (squareNorm a) (nat m)) (k : sameScalar (squareNorm b) (nat n)) :
    sameScalar (squareNorm (times a b)) (nat (m*n)) := by
  rw [composition]
  change (1 : Int) * (squareNorm a).num = Int.ofNat (squareNorm a).den * Int.ofNat m at h
  change (1 : Int) * (squareNorm b).num = Int.ofNat (squareNorm b).den * Int.ofNat n at k
  change (1 : Int) * ((squareNorm a).num * (squareNorm b).num) =
    (Int.ofNat (squareNorm a).den * Int.ofNat (squareNorm b).den) * (Int.ofNat m * Int.ofNat n)
  rw [one_mul] at h k
  rw [one_mul, h, k, mul_assoc, mul_left_comm (Int.ofNat m), mul_assoc]

end FTN.Hamilton.Exact

namespace FTN.Hamilton.Exact

open Scalar

def lowBit : Bool → Nat
  | false => 0
  | true  => 1

def build (a : Int) (b : Bool) := two*a + Int.ofNat (lowBit b)

theorem parity (x : Int) : ∃ a b, x = build a b := by
  have p (n : Nat) : ∃ a b, Int.ofNat n = build a b := by
    induction n with
    | zero => exact ⟨0, false, rfl⟩
    | succ n ih =>
      obtain ⟨a,b,h⟩ := ih
      change ∃ a b, Int.ofNat n + 1 = build a b
      rw [h]
      cases b with
      | false =>
        refine ⟨a,true,?_⟩
        change two*a + (0:Int) + 1 = two*a + 1
        rw [add_zero]
      | true =>
        refine ⟨a+1,false,?_⟩
        change two*a + (1:Int) + 1 = two*(a+1) + 0
        rw [add_zero, mul_add, mul_one, add_assoc]
        rfl
  apply Integer.signs (P := fun x => ∃ a b, x = build a b) p _ x
  intro n
  obtain ⟨a,b,h⟩ := p n
  rw [h]
  cases b with
  | false =>
    refine ⟨-a,false,?_⟩
    change -(two*a + (0:Int)) = two * -a + 0
    rw [add_zero, add_zero, mul_neg]
  | true =>
    refine ⟨-(a+1),true,?_⟩
    change -(two*a + (1:Int)) = two * -(a+1) + 1
    rw [mul_neg, mul_add, mul_one, neg_add, neg_add, add_assoc]
    change -(two*a) + -(1:Int) = -(two*a) + (-(1+1)+1)
    rw [neg_add, add_assoc (-1), neg_add_self, add_zero]

theorem squareBit (a : Int) (b : Bool) :
    ∃ n : Nat, build a b * build a b = Int.ofNat (4*n + lowBit b) := by
  cases b with
  | true => exact oddSquare a
  | false =>
    obtain ⟨n,h⟩ := OrderedScalar.sq_nonneg a
    refine ⟨n,?_⟩
    change (two*a + (0:Int))*(two*a + 0) = (two*two) * Int.ofNat n
    rw [add_zero, mul_assoc, mul_left_comm a, ← mul_assoc two two, h]

theorem gap (r : Nat) (lo : 0 < r) (hi : r < 4) (k n : Nat) :
    4*k + r ≠ 4*n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add]
    cases n with
    | zero => exact Nat.ne_of_gt lo
    | succ n =>
      rw [Nat.mul_succ]
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_left _ _))
  | succ k ih =>
    cases n with
    | zero => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le lo (Nat.le_add_left _ _))
    | succ n =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.add_right_comm _ 4 r]
      intro h
      exact ih n (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

/-- For half-grid points in dimension four, a whole squared norm forces
    uniform parity. Each odd numerator contributes one modulo four. -/
theorem halfGrid (q : Q Int) :
    (∃ n : Nat, norm q = Int.ofNat (4*n)) ↔
      ∃ x : Hurwitz, same ⟨q, 2, Nat.zero_lt_succ 1⟩ (value x) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨w,x,y,z⟩ := q
    obtain ⟨a,i,rfl⟩ := parity w
    obtain ⟨b,j,rfl⟩ := parity x
    obtain ⟨c,k,rfl⟩ := parity y
    obtain ⟨d,l,rfl⟩ := parity z
    obtain ⟨s,hs⟩ := squareBit a i
    obtain ⟨t,ht⟩ := squareBit b j
    obtain ⟨u,hu⟩ := squareBit c k
    obtain ⟨v,hv⟩ := squareBit d l
    unfold norm dot at h
    dsimp only at h
    rw [hs,ht,hu,hv] at h
    have e : (4*s+lowBit i + (4*t+lowBit j)) + (4*u+lowBit k + (4*v+lowBit l)) =
        4*n := Int.ofNat.inj h
    have swap (p q r s : Nat) : p+q+(r+s) = p+r+(q+s) := by
      rw [Nat.add_assoc, Nat.add_left_comm q, ← Nat.add_assoc]
    rw [swap (4*s) (lowBit i), swap (4*u) (lowBit k), swap (4*s+4*t),
      ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add] at e
    have uniform : i = j ∧ j = k ∧ k = l := by
      cases i <;> cases j <;> cases k <;> cases l
      all_goals first
        | exact ⟨rfl,rfl,rfl⟩
        | exact False.elim (gap _ (by decide) (by decide) _ _ e)
    obtain ⟨rfl,rfl,rfl⟩ := uniform
    cases i with
    | true => exact ⟨.half ⟨a,b,c,d⟩, rfl⟩
    | false =>
      refine ⟨.integral ⟨a,b,c,d⟩, ?_⟩
      apply Q.eq <;> exact (one_mul _).trans (add_zero _)
  · rintro ⟨x,h⟩
    obtain ⟨n,hn⟩ := hurwitzNorm x
    have e := scalarTrans (normCongr h) hn
    exact ⟨n,(one_mul _).symm.trans e⟩

end FTN.Hamilton.Exact

namespace FTN.Hamilton.Exact

open Scalar

def Odd (x : Int) := ∃ a, x = odd a

theorem oddProduct (a b : Int) : Odd (odd a * odd b) := by
  refine ⟨odd a * b + a, ?_⟩
  change odd a * (two*b+1) = two*(odd a*b+a)+1
  rw [mul_add (odd a), mul_one, mul_left_comm, mul_add two, add_assoc]
  rfl

theorem oddNeg {x : Int} (h : Odd x) : Odd (-x) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨-(a+1), ?_⟩
  change -(two*a + 1) = two * -(a+1) + 1
  rw [mul_neg, mul_add, mul_one, neg_add, neg_add, add_assoc]
  change -(two*a) + -(1:Int) = -(two*a) + (-(1+1)+1)
  rw [neg_add, add_assoc (-1), neg_add_self, add_zero]

theorem oddPair {a b : Int} (ha : Odd a) (hb : Odd b) : ∃ c, a+b = two*c := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  refine ⟨x+y+1, ?_⟩
  change (two*x+1) + (two*y+1) = two*(x+y+1)
  rw [interchange, mul_add two, mul_one, mul_add]
  rfl

theorem oddSum {a b c d : Int} (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d) :
    ∃ x, (a+b)+(c+d) = two*x := by
  obtain ⟨p,hp⟩ := oddPair ha hb
  obtain ⟨q,hq⟩ := oddPair hc hd
  exact ⟨p+q, (congr (congrArg (· + ·) hp) hq).trans (mul_add _ _ _).symm⟩

def grid (q : Q Int) : H := ⟨q, 2, Nat.zero_lt_succ 1⟩

theorem inGrid (a b : Hurwitz) : ∃ q, same (grid q) (times (value a) (value b)) := by
  cases a <;> cases b
  · rename_i p q
    refine ⟨scale two (mul p q), ?_⟩
    apply Q.eq <;> exact one_mul _
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rename_i p q
    obtain ⟨w,hw⟩ := oddSum (oddProduct p.w q.w) (oddNeg (oddProduct p.x q.x))
      (oddNeg (oddProduct p.y q.y)) (oddNeg (oddProduct p.z q.z))
    obtain ⟨x,hx⟩ := oddSum (oddProduct p.w q.x) (oddProduct p.x q.w)
      (oddProduct p.y q.z) (oddNeg (oddProduct p.z q.y))
    obtain ⟨y,hy⟩ := oddSum (oddProduct p.w q.y) (oddNeg (oddProduct p.x q.z))
      (oddProduct p.y q.w) (oddProduct p.z q.x)
    obtain ⟨z,hz⟩ := oddSum (oddProduct p.w q.z) (oddProduct p.x q.y)
      (oddNeg (oddProduct p.y q.x)) (oddProduct p.z q.w)
    have e {s t : Int} (h : t = two*s) : (two*two)*s = two*t :=
      (mul_assoc _ _ _).trans (congrArg (two * ·) h.symm)
    exact ⟨⟨w,x,y,z⟩, Q.eq (e hw) (e hx) (e hy) (e hz)⟩

/-- Order closure follows from the same norm law as factorization. -/
theorem closed (a b : Hurwitz) : ∃ c : Hurwitz, same (times (value a) (value b)) (value c) := by
  obtain ⟨p,hp⟩ := hurwitzNorm a
  obtain ⟨q,hq⟩ := hurwitzNorm b
  obtain ⟨x,h⟩ := inGrid a b
  have normEq := scalarTrans (normCongr h) (normProduct hp hq)
  obtain ⟨c,hc⟩ := (halfGrid x).mp ⟨p*q, (one_mul _).symm.trans normEq⟩
  exact ⟨c, equivalence.trans (equivalence.symm h) hc⟩

end FTN.Hamilton.Exact

/-! ## The Cayley–Dickson tower

   A basis vector at each doubling is either
   (x,0) or (0,x). Its innermost bit gives the sign, true for +1.
   The order of the four clauses below is fixed by the doubling law
   (a,b)(c,d) = (ac − d* b, da + b c*), with * denoting conjugation. -/
namespace FTN.Tower

def Basis : Nat → Type
  | 0 => Bool
  | n + 1 => Sum (Basis n) (Basis n)

open Sum in
def neg : (n : Nat) → Basis n → Basis n
  | 0 => Bool.not
  | n + 1 => Sum.elim (fun x => inl (neg n x)) (fun x => inr (neg n x))

open Sum in
def conj : (n : Nat) → Basis n → Basis n
  | 0 => id
  | n + 1 => Sum.elim (fun x => inl (conj n x)) (fun x => inr (neg n x))

open Sum in
def product : (n : Nat) → Basis n → Basis n → Basis n
  | 0 => fun (x y : Bool) => if x then y else !y
  | n + 1 => Sum.elim
    (fun a => Sum.elim (fun c => inl (product n a c)) (fun d => inr (product n d a)))
    (fun b => Sum.elim (fun c => inr (product n b (conj n c)))
      (fun d => inl (neg n (product n (conj n d) b))))

def Assoc {A : Type} (m : A → A → A) := ∀ x y z, m (m x y) z = m x (m y z)
def Comm {A : Type} (m : A → A → A) := ∀ x y, m x y = m y x
def Defect {A : Type} (m : A → A → A) := ∃ x y z, m (m x y) z ≠ m x (m y z)

-- Any injective product-preserving inclusion carries a concrete defect.
theorem carry {A B : Type} {m : A → A → A} {p : B → B → B}
    (f : A → B) (inj : ∀ a b, f a = f b → a = b) (pres : ∀ a b, p (f a) (f b) = f (m a b))
    (h : Defect m) : Defect p := by
  obtain ⟨x,y,z,ne⟩ := h
  refine ⟨f x, f y, f z, fun e => ne (inj _ _ ?_)⟩
  rw [pres, pres, pres, pres] at e
  exact e

theorem exclude {A : Type} {m : A → A → A} (h : Defect m) : ¬ Assoc m := by
  obtain ⟨x,y,z,ne⟩ := h
  exact fun a => ne (a x y z)

open Sum

def i : Basis 2 := inl (inr true)
def j : Basis 2 := inr (inl true)
def k : Basis 2 := inr (inr true)

theorem order : product 2 i j = k ∧ product 2 j i = neg 2 k := ⟨rfl,rfl⟩

theorem octonion : Defect (product 3) := by
  refine ⟨inl i, inl j, inr (inl (inl true)), ?_⟩
  change inr (α := Basis 2) k ≠ inr (neg 2 k)
  exact fun h => Bool.noConfusion (inr.inj (inr.inj (inr.inj h)))

theorem higher (n : Nat) : Defect (product (3 + n)) := by
  induction n with
  | zero => exact octonion
  | succ n h =>
    exact carry (p := product (3 + n + 1)) (m := product (3 + n))
      inl (fun _ _ => inl.inj) (fun _ _ => rfl) h

-- Exhaustion on signed axes has a proof of coverage for every level.
def all : (n : Nat) → (Basis n → Bool) → Bool
  | 0 => fun p => p true && p false
  | n + 1 => fun p => all n (fun x => p (inl x)) && all n (fun x => p (inr x))

theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion h

theorem covered (n : Nat) (p : Basis n → Bool) (h : all n p = true) :
    ∀ x, p x = true := by
  induction n with
  | zero =>
    have e : p true = true ∧ p false = true := andTrue h
    exact fun x => Bool.rec e.2 e.1 x
  | succ n ih =>
    have e : all n (fun x => p (inl x)) = true ∧ all n (fun x => p (inr x)) = true :=
      andTrue h
    exact fun x => Sum.rec (ih _ e.1) (ih _ e.2) x

def same : (n : Nat) → Basis n → Basis n → Bool
  | 0 => fun (a b : Bool) => a == b
  | n + 1 => Sum.elim
    (fun a => Sum.elim (same n a) (fun _ => false))
    (fun a => Sum.elim (fun _ => false) (same n a))

theorem identical (n : Nat) (x y : Basis n) (h : same n x y = true) : x = y := by
  induction n with
  | zero => exact @eq_of_beq Bool _ _ x y h
  | succ n ih =>
    change Sum (Basis n) (Basis n) at x y
    cases x <;> cases y
    · exact congrArg inl (ih _ _ h)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact congrArg inr (ih _ _ h)

theorem lower (n : Nat) (h : all n (fun x => all n (fun y =>
    same n (product n x y) (product n y x))) = true) : Comm (product n) :=
  fun x y => identical n _ _ (covered n _ (covered n _ h x) y)

set_option maxHeartbeats 1000000 in
theorem associative : Assoc (product 2) := by
  let m := product 2
  let ok := fun x y z => same 2 (m (m x y) z) (m x (m y z))
  have h : all 2 (fun x => all 2 (fun y => all 2 (ok x y))) = true := rfl
  exact fun x y z => identical 2 _ _ (covered 2 _ (covered 2 _ (covered 2 _ h x) y) z)

theorem unique (n : Nat) : (Assoc (product n) ∧ ¬ Comm (product n)) ↔ n = 2 := by
  constructor
  · rintro ⟨a,c⟩
    match n with
    | 0 => exact False.elim (c (lower 0 rfl))
    | 1 => exact False.elim (c (lower 1 rfl))
    | 2 => rfl
    | t + 3 => exact False.elim (exclude (Nat.add_comm 3 t ▸ higher t : Defect (product (t+3))) a)
  · rintro rfl
    refine ⟨associative, fun c => ?_⟩
    have h : k = neg 2 k := c i j
    exact Bool.noConfusion (inr.inj (inr.inj h))

-- Polarize the squared norm on the four positive coordinate axes.
-- A shifted dot encodes −1, 0 and 1 by 0, 1 and 2.
inductive Axis where
  | real | imagI | imagJ | imagK

def basis : Axis → Basis 2
  | .real => inl (inl true)
  | .imagI => i
  | .imagJ => j
  | .imagK => k

def dotShift (a b : Basis 2) : Nat :=
  if same 2 a b then 2 else if same 2 (neg 2 a) b then 0 else 1

def axes (p : Basis 2 → Bool) :=
  p (basis .real) && p i && p j && p k

theorem each (p : Basis 2 → Bool) (h : axes p = true) (a : Axis) :
    p (basis a) = true := by
  obtain ⟨h₃, hk⟩ := andTrue h
  obtain ⟨h₂, hj⟩ := andTrue h₃
  obtain ⟨hr, hi⟩ := andTrue h₂
  cases a <;> assumption

def normTest (a b c d : Basis 2) : Bool :=
  let m := product 2
  dotShift (m a b) (m c d) + dotShift (m a d) (m c b) ==
    (if same 2 a c && same 2 b d then 4 else 2 : Nat)

def rotation (u a b : Basis 2) : Bool :=
  dotShift a (product 2 u b) + dotShift b (product 2 u a) == 2

set_option maxHeartbeats 1000000 in
theorem polarized (a b c d : Axis) :
    normTest (basis a) (basis b) (basis c) (basis d) = true := by
  have h : axes (fun x => axes (fun y => axes (fun z => axes (normTest x y z)))) = true := rfl
  exact each _ (each _ (each _ (each _ h a) b) c) d

theorem skew (a b : Axis) :
    rotation i (basis a) (basis b) = true ∧
    rotation j (basis a) (basis b) = true ∧
    rotation k (basis a) (basis b) = true := by
  have combine (u : Basis 2) (h : axes (fun x => axes (rotation u x)) = true) :=
    each _ (each _ h a) b
  exact ⟨combine i rfl,combine j rfl,combine k rfl⟩

-- Full vectors at every level, with no restrictions to signed coordinates.
open Hamilton (Q Scalar OrderedScalar)
open Hamilton.Scalar
open Hamilton (neg_zero add_zero zero_mul mul_zero neg_add neg_neg mul_neg neg_mul mul_one)

structure Space (R : Type) [Zero R] where
  V : Type
  z : V
  sum : V → V → V
  opp : V → V
  star : V → V
  prod : V → V → V
  sq : V → R
  zl : ∀ a, sum z a = a
  zr : ∀ a, sum a z = a
  cancel : ∀ a, sum a (opp a) = z
  nz : opp z = z
  cz : star z = z
  ml : ∀ a, prod z a = z
  mr : ∀ a, prod a z = z
  sz : sq z = 0

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def double (s : Space R) : Space R where
  V := s.V × s.V
  z := (s.z,s.z)
  sum x y := (s.sum x.1 y.1, s.sum x.2 y.2)
  opp x := (s.opp x.1, s.opp x.2)
  star x := (s.star x.1, s.opp x.2)
  prod x y := (s.sum (s.prod x.1 y.1) (s.opp (s.prod (s.star y.2) x.2)),
               s.sum (s.prod y.2 x.1) (s.prod x.2 (s.star y.1)))
  sq x := s.sq x.1 + s.sq x.2
  zl _ := Prod.ext (s.zl _) (s.zl _)
  zr _ := Prod.ext (s.zr _) (s.zr _)
  cancel _ := Prod.ext (s.cancel _) (s.cancel _)
  nz := Prod.ext s.nz s.nz
  cz := Prod.ext s.cz s.nz
  ml x := by dsimp only; rw [s.ml,s.mr,s.nz,s.zl,s.mr,s.ml,s.zl]
  mr x := by dsimp only; rw [s.cz,s.mr,s.ml,s.nz,s.zl,s.ml,s.mr,s.zl]
  sz := by dsimp only; rw [s.sz,zero_add]

def level (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] : Nat → Space R
  | 0 => ⟨R, 0, (· + ·), Neg.neg, id, (· * ·), (fun x => x*x), zero_add, add_zero,
          add_neg, neg_zero, rfl, zero_mul, mul_zero, zero_mul 0⟩
  | n+1 => double (level R n)

-- Each signed basis computation embeds in this vector model.
def vec (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] :
    (n : Nat) → Basis n → (level R n).V
  | 0 => fun (b : Bool) => if b then (1:R) else -(1:R)
  | n+1 => Sum.elim (fun a => (vec R n a,(level R n).z))
                    (fun a => ((level R n).z,vec R n a))

theorem vecNeg (n : Nat) (x : Basis n) :
    (level R n).opp (vec R n x) = vec R n (neg n x) := by
  induction n with
  | zero => change Bool at x; cases x; exact neg_neg (1:R); rfl
  | succ n ih =>
    change Sum (Basis n) (Basis n) at x
    cases x with
    | inl a => exact Prod.ext (ih a) (level R n).nz
    | inr a => exact Prod.ext (level R n).nz (ih a)

theorem vecConj (n : Nat) (x : Basis n) :
    (level R n).star (vec R n x) = vec R n (conj n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Sum (Basis n) (Basis n) at x
    cases x with
    | inl a => exact Prod.ext (ih a) (level R n).nz
    | inr a => exact Prod.ext (level R n).cz (vecNeg n a)

theorem paired {A B C : Type} {a b : A} {c d : B} (f : A → B → C) (h : a = b) (k : c = d) :
    f a c = f b d := congr (congrArg f h) k

theorem vecNorm (n : Nat) (x : Basis n) : (level R n).sq (vec R n x) = (1:R) := by
  induction n with
  | zero =>
    change Bool at x
    cases x
    · change -(1:R) * -1 = 1
      rw [neg_mul, one_mul, neg_neg]
    · exact one_mul (R := R) _
  | succ n ih =>
    change Sum (Basis n) (Basis n) at x
    cases x with
    | inl a => exact (paired (· + ·) (ih a) (level R n).sz).trans (add_zero _)
    | inr a => exact (paired (· + ·) (level R n).sz (ih a)).trans (zero_add _)

theorem vecProduct (n : Nat) (x y : Basis n) :
    (level R n).prod (vec R n x) (vec R n y) = vec R n (product n x y) := by
  induction n with
  | zero =>
    change Bool at x y
    cases x <;> cases y
    · change -(1:R) * -1 = 1
      rw [neg_mul, one_mul, neg_neg]
    · exact mul_one (-(1:R))
    · exact one_mul (R := R) _
    · exact one_mul (R := R) _
  | succ n ih =>
    change Sum (Basis n) (Basis n) at x y
    cases x <;> cases y <;>
      dsimp only [level, vec, product, Sum.elim, double]
    all_goals try rw [Space.cz]
    all_goals repeat first | rw [Space.ml] | rw [Space.mr] | rw [Space.nz] | rw [Space.zl] | rw [Space.zr] | rw [vecConj] | rw [ih] | rw [vecNeg]


def coords (x : (level R 2).V) : Q R :=
  let ((w,a),(b,c)) := x
  ⟨w,a,b,c⟩

theorem coordsProd (x y : (level R 2).V) :
    coords ((level R 2).prod x y) = Hamilton.mul (coords x) (coords y) := by
  change (R × R) × (R × R) at x y
  obtain ⟨⟨a,b⟩,c,d⟩ := x
  obtain ⟨⟨e,f⟩,g,h⟩ := y
  dsimp only [coords, level, double, Hamilton.mul, id]
  rw [mul_neg d h, neg_neg, neg_add, neg_mul h c, neg_add, neg_neg, neg_mul f d, neg_neg,
      neg_mul f c, mul_comm f b, mul_comm g c, mul_comm f a, mul_comm h c, mul_comm g a,
      mul_comm f d, mul_comm h a, mul_comm f c, add_comm (-(d*g)) (c*h), add_comm (b*g) (a*h)]

theorem table (a b : Basis 2) :
    Hamilton.mul (coords (vec R 2 a)) (coords (vec R 2 b)) =
      coords (vec R 2 (product 2 a b)) := by
  rw [← coordsProd, vecProduct]


def left (s : Space R) (x : s.V) : (double s).V := (x,s.z)
def right (s : Space R) (x : s.V) : (double s).V := (s.z,x)

theorem LL (s : Space R) (a b : s.V) :
    (double s).prod (left s a) (left s b) = left s (s.prod a b) := by
  dsimp only [left,double]
  rw [s.mr,s.nz,s.zr,s.ml,s.ml,s.zl]

theorem LR (s : Space R) (a b : s.V) :
    (double s).prod (left s a) (right s b) = right s (s.prod b a) := by
  dsimp only [left,right,double]
  rw [s.mr,s.mr,s.nz,s.zl,s.ml,s.zr]

-- Doubling converts the commutator of x and y into an associator.
-- The order reverses because (a,0)(0,b) = (0,ba).
theorem turn (s : Space R) (e : s.V) (unit : ∀ x, s.prod e x = x) (x y : s.V) :
    let m := (double s).prod
    m (m (left s x) (left s y)) (right s e) = right s (s.prod x y) ∧
    m (left s x) (m (left s y) (right s e)) = right s (s.prod y x) := by
  dsimp only
  rw [LL, LR, LR, unit, unit, LR]
  exact ⟨rfl,rfl⟩

theorem inherited (s : Space R) (e : s.V) (unit : ∀ x, s.prod e x = x)
    (x y : s.V) (ne : s.prod x y ≠ s.prod y x) : Defect (double s).prod := by
  obtain ⟨a,b⟩ := turn s e unit x y
  exact ⟨left s x,left s y,right s e,fun h =>
    ne (congrArg Prod.snd (a.symm.trans (h.trans b)))⟩

def identityVec (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] :
    (n : Nat) → (level R n).V
  | 0 => (1:R)
  | n+1 => left (level R n) (identityVec R n)

theorem unitVec (n : Nat) (x : (level R n).V) :
    (level R n).prod (identityVec R n) x = x ∧ (level R n).prod x (identityVec R n) = x := by
  induction n with
  | zero => exact ⟨one_mul (R := R) _, mul_one (R := R) _⟩
  | succ n ih =>
    let s := level R n
    let e := identityVec R n
    have star : s.star e = e := by
      clear x ih
      unfold s e
      induction n with
      | zero => rfl
      | succ n h => exact Prod.ext h (level R n).nz
    change s.V × s.V at x
    have a : s.prod e x.1 = x.1 := (ih x.1).1
    have b : s.prod x.1 e = x.1 := (ih x.1).2
    have c : s.prod x.2 e = x.2 := (ih x.2).2
    change (double s).prod (left s e) x = x ∧ (double s).prod x (left s e) = x
    dsimp only [left,double]
    rw [a,s.mr,s.nz,s.zr,c,s.ml,s.zr,b,s.cz,s.ml,s.nz,s.zr,s.ml,star,c,s.zl]
    exact ⟨rfl,rfl⟩

theorem orderMatters (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] :
    (level R 2).prod (vec R 2 i) (vec R 2 j) ≠ (level R 2).prod (vec R 2 j) (vec R 2 i) := by
  intro h
  rw [vecProduct, vecProduct] at h
  exact neg_one_ne_one (R := R) (congrArg (fun v => (coords v).z) h.symm)


section
variable (R)

theorem vectorHigher (n : Nat) : Defect (level R (3+n)).prod := by
  induction n with
  | zero =>
    exact inherited (level R 2) (identityVec R 2) (fun x => (unitVec 2 x).1)
      _ _ (orderMatters R)
  | succ n ih =>
    let s := level R (3+n)
    exact carry (p := (double s).prod) (left s) (fun _ _ h => congrArg Prod.fst h) (LL s) ih

theorem vectorUnique
    (n : Nat) :
    (Assoc (level R n).prod ∧ ¬ Comm (level R n).prod) ↔ n = 2 := by
  constructor
  · rintro ⟨a,c⟩
    match n with
    | 0 => exact False.elim (c (mul_comm (R := R)))
    | 1 =>
      apply False.elim
      apply c
      intro x y
      change R × R at x y
      dsimp only [level, double, id]
      rw [mul_comm x.fst y.fst, mul_comm y.snd x.snd, add_comm (y.snd * x.fst)]
    | 2 => rfl
    | t + 3 =>
      have h := vectorHigher R t
      rw [Nat.add_comm] at h
      exact False.elim (exclude h a)
  · rintro rfl
    constructor
    · intro x y z
      let m := (level R 2).prod
      have e : coords (m (m x y) z) = coords (m x (m y z)) := by
        dsimp only [m]
        rw [coordsProd, coordsProd, coordsProd, coordsProd, Hamilton.associative]
      exact congrArg (fun q : Q R => ((q.w,q.x),(q.y,q.z))) e
    · exact fun c => orderMatters R (c _ _)

-- A signed pair in each half has squared norm two. At the next doubling
-- two such nonzero pairs annihilate, accounting for the deficit of four.
def sedL : (level R 4).V := (vec R 3 (inl k), vec R 3 (inl j))
def sedR : (level R 4).V := (vec R 3 (inr j), vec R 3 (inr (neg 2 k)))

theorem sedenion :
    (level R 4).sq (sedL R) = (1:R)+1 ∧ (level R 4).sq (sedR R) = (1:R)+1 ∧
    (level R 4).prod (sedL R) (sedR R) = (level R 4).z := by
  refine ⟨paired (· + ·) (vecNorm 3 (inl k)) (vecNorm 3 (inl j)),
          paired (· + ·) (vecNorm 3 (inr j)) (vecNorm 3 (inr (neg 2 k))), ?_⟩
  let a : Basis 3 := inl k
  let b : Basis 3 := inl j
  let c : Basis 3 := inr j
  let d : Basis 3 := inr (neg 2 k)
  let s := level R 3
  let v := vec R 3
  change (s.sum (s.prod (v a) (v c)) (s.opp (s.prod (s.star (v d)) (v b))),
          s.sum (s.prod (v d) (v a)) (s.prod (v b) (s.star (v c)))) = (s.z,s.z)
  dsimp only [s,v]
  rw [vecConj, vecConj, vecProduct, vecProduct, vecProduct, vecProduct]
  exact Prod.ext (s.cancel (v (product 3 a c)))
    ((congrArg (s.sum (v (product 3 d a))) (vecNeg 3 (product 3 d a)).symm).trans
      (s.cancel (v (product 3 d a))))


theorem deficit :
    let s := level R 4
    let d := (1:R)+1
    s.sq (s.prod (sedL R) (sedR R)) + -(s.sq (sedL R) * s.sq (sedR R)) = -(d*d) := by
  obtain ⟨a,b,c⟩ := sedenion R
  dsimp only
  rw [a,b,c, Space.sz,zero_add]

theorem failsNorm [OrderedScalar R] :
    let s := level R 4
    s.sq (s.prod (sedL R) (sedR R)) ≠ s.sq (sedL R) * s.sq (sedR R) := by
  have ne : (1:R)+1 ≠ 0 := fun e => neg_one_ne_one (Hamilton.neg_unique e).symm
  obtain ⟨a,b,c⟩ := sedenion R
  dsimp only
  rw [a,b,c,Space.sz]
  exact fun e => (OrderedScalar.domain e.symm).elim ne ne

end

theorem squareDouble (x : R) : (x+x)*(x+x) = ((1:R)+1)*(1+1)*(x*x) := by
  rw [mul_add, Hamilton.add_mul x, mul_add, mul_one, Hamilton.add_mul, Hamilton.add_mul, one_mul]

theorem sqTwice (x : (level R 2).V) :
    (level R 2).sq ((level R 2).sum x x) = ((1:R)+1)*(1+1)*(level R 2).sq x := by
  change (R × R) × (R × R) at x
  dsimp only [level,double]
  rw [squareDouble x.1.1, squareDouble x.1.2, squareDouble x.2.1, squareDouble x.2.2,
    ← mul_add, ← mul_add (((1:R)+1)*(1+1)) (x.2.1*x.2.1), ← mul_add]

theorem vecOpp (x y : (level R 2).V) :
    (level R 2).prod x ((level R 2).opp y) =
      (level R 2).opp ((level R 2).prod x y) := by
  change (R × R) × (R × R) at x y
  dsimp only [level,double,id]
  repeat first | rw [neg_add] | rw [neg_neg] | rw [mul_neg] | rw [neg_mul]


-- The two ways around the octonion associator differ by twice r*k.
-- The quaternionic commutator becomes an octonionic associator.
def associator (s : Space R) (x y z : s.V) : s.V :=
  s.sum (s.prod (s.prod x y) z) (s.opp (s.prod x (s.prod y z)))

theorem octDifference (r : (level R 2).V) :
    let h := level R 2
    let t := h.prod r (vec R 2 k)
    associator (double h) (left h (vec R 2 i)) (left h (vec R 2 j)) (right h r) =
      right h (h.sum t t) := by
  dsimp only [associator]
  have a := ((vectorUnique R 2).mpr rfl).1
  rw [LL, LR, LR, LR, a, vecProduct, vecProduct, order.1, order.2, ← vecNeg, vecOpp]
  have opp (u : (level R 2).V) : (level R 2).opp ((level R 2).opp u) = u :=
    Prod.ext (Prod.ext (neg_neg (R := R) _) (neg_neg (R := R) _))
             (Prod.ext (neg_neg (R := R) _) (neg_neg (R := R) _))
  let h := level R 2
  let t := h.prod r (vec R 2 k)
  change (h.sum h.z (h.opp h.z), h.sum t (h.opp (h.opp t))) = (h.z, h.sum t t)
  rw [h.nz, h.zl, opp]

theorem octNorm (r : (level R 2).V) :
    let h := level R 2
    (double h).sq (associator (double h) (left h (vec R 2 i)) (left h (vec R 2 j))
      (right h r)) = ((1:R)+1)*(1+1)*h.sq r := by
  have comp (x y : (level R 2).V) :
      (level R 2).sq ((level R 2).prod x y) = (level R 2).sq x * (level R 2).sq y := by
    change Hamilton.norm (coords ((level R 2).prod x y)) =
      Hamilton.norm (coords x) * Hamilton.norm (coords y)
    rw [coordsProd, Hamilton.multiplicative]
  dsimp only
  rw [octDifference]
  let h := level R 2
  let t := h.prod r (vec R 2 k)
  change h.sq h.z + h.sq (h.sum t t) = _
  rw [h.sz,zero_add,sqTwice,comp,vecNorm,mul_one]


def NormFails (s : Space R) := ∃ x y, s.sq (s.prod x y) ≠ s.sq x * s.sq y

theorem higherNorm (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]
    [OrderedScalar R] (n : Nat) : NormFails (level R (4+n)) := by
  induction n with
  | zero => exact ⟨_,_,failsNorm R⟩
  | succ n ih =>
    let s := level R (4+n)
    have preserves (x : s.V) : (double s).sq (left s x) = s.sq x := by
      change s.sq x + s.sq s.z = s.sq x
      rw [s.sz,add_zero]
    obtain ⟨x,y,h⟩ := ih
    change NormFails (double s)
    refine ⟨left s x,left s y,?_⟩
    rw [LL,preserves,preserves,preserves]
    exact h

structure Laws (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] : Prop where
  signed : ∀ n, (Assoc (product n) ∧ ¬ Comm (product n)) ↔ n = 2
  realized : ∀ n x y, (level R n).prod (vec R n x) (vec R n y) = vec R n (product n x y)
  coordinates : ∀ x y, coords ((level R 2).prod x y) = Hamilton.mul (coords x) (coords y)
  full : ∀ n, (Assoc (level R n).prod ∧ ¬ Comm (level R n).prod) ↔ n = 2
  nonassociative : ∀ n, Defect (level R (3+n)).prod
  oct : ∀ r, let h := level R 2
             (double h).sq (associator (double h) (left h (vec R 2 i)) (left h (vec R 2 j))
               (right h r)) = ((1:R)+1)*(1+1)*h.sq r
  zeroProduct : (level R 4).sq (sedL R) = (1:R)+1 ∧ (level R 4).sq (sedR R) = (1:R)+1 ∧
    (level R 4).prod (sedL R) (sedR R) = (level R 4).z
  lostNorm : ∀ n, NormFails (level R (4+n))

theorem synthesis (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]
    [OrderedScalar R] : Laws R :=
  ⟨unique, vecProduct, coordsProd, vectorUnique R, vectorHigher R, octNorm, sedenion R, higherNorm R⟩

end FTN.Tower

/-! ### Which property selects four dimensions?

   The angular part
   of the velocity is orthogonal to the radius at every doubling.
   The proof below uses no associativity or division at those levels. -/
namespace FTN.Tower
open Hamilton (Scalar OrderedScalar Positive)
open Hamilton.Scalar Hamilton.OrderedScalar
open Hamilton (neg_zero add_zero neg_add neg_neg mul_neg neg_mul add_mul)

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def dot : (n : Nat) → (level R n).V → (level R n).V → R
  | 0 => fun (a b : R) => a*b
  | n+1 => fun x y => dot n x.1 y.1 + dot n x.2 y.2

def scale (r : R) : (n : Nat) → (level R n).V → (level R n).V
  | 0 => fun (x : R) => r*x
  | n+1 => fun x => (scale r n x.1,scale r n x.2)

def real : (n : Nat) → (level R n).V → R
  | 0 => id
  | n+1 => fun x => real n x.1

theorem sumDot (n : Nat) (x y z : (level R n).V) :
    dot n ((level R n).sum x y) z = dot n x z + dot n y z := by
  induction n with
  | zero => exact add_mul (R := R) _ _ _
  | succ n ih =>
    dsimp only [dot,level,double]
    rw [ih,ih,Hamilton.interchange]

theorem negDot (n : Nat) (x y : (level R n).V) :
    dot n ((level R n).opp x) y = -dot n x y := by
  induction n with
  | zero => exact neg_mul (R := R) _ _
  | succ n ih =>
    dsimp only [dot,level,double]
    rw [ih,ih,neg_add]

theorem dotNeg (n : Nat) (x y : (level R n).V) :
    dot n x ((level R n).opp y) = -dot n x y := by
  induction n with
  | zero => exact mul_neg (R := R) _ _
  | succ n ih =>
    dsimp only [dot,level,double]
    rw [ih,ih,neg_add]

theorem scaleDot (n : Nat) (r : R) (x : (level R n).V) :
    dot n (scale r n x) x = r * (level R n).sq x := by
  induction n with
  | zero => exact mul_assoc (R := R) _ _ _
  | succ n ih =>
    dsimp only [dot,level,double,scale]
    rw [ih,ih,mul_add]

theorem oppSum (n : Nat) (x y : (level R n).V) :
    let s := level R n
    s.opp (s.sum x y) = s.sum (s.opp x) (s.opp y) := by
  induction n with
  | zero => exact neg_add (R := R) _ _
  | succ n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

theorem oppOpp (n : Nat) (x : (level R n).V) :
    (level R n).opp ((level R n).opp x) = x := by
  induction n with
  | zero => exact neg_neg (R := R) _
  | succ n ih => exact Prod.ext (ih x.1) (ih x.2)

theorem starOpp (n : Nat) (x : (level R n).V) :
    (level R n).star ((level R n).opp x) = (level R n).opp ((level R n).star x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih x.1) rfl

theorem starStar (n : Nat) (x : (level R n).V) :
    (level R n).star ((level R n).star x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih x.1) (oppOpp n x.2)

theorem pureStar (n : Nat) (x : (level R n).V) (h : real n x = 0) :
    (level R n).star x = (level R n).opp x := by
  induction n with
  | zero =>
    change R at x
    change x = 0 at h
    change x = -x
    rw [h,neg_zero]
  | succ n ih => exact Prod.ext (ih x.1 h) rfl

theorem negProduct (n : Nat) (x y : (level R n).V) :
    let s := level R n
    s.prod (s.opp x) y = s.opp (s.prod x y) ∧ s.prod x (s.opp y) = s.opp (s.prod x y) := by
  induction n with
  | zero => exact ⟨neg_mul (R := R) _ _,mul_neg (R := R) _ _⟩
  | succ n ih =>
    dsimp only [level,double]
    constructor <;> apply Prod.ext <;> dsimp only
    all_goals repeat first | rw [starOpp] | rw [(ih _ _).1] | rw [(ih _ _).2] | rw [oppSum]


def tri (n : Nat) (x y z : (level R n).V) := dot n ((level R n).prod x y) z

theorem doubling (n : Nat) (x y z : (level R (n+1)).V) :
    let c := (level R n).star
    tri (n+1) x y z =
      (tri n x.1 y.1 z.1 + -tri n (c y.2) x.2 z.1) +
      (tri n y.2 x.1 z.2 + tri n x.2 (c y.1) z.2) := by
  dsimp only [tri,dot,level,double]
  rw [sumDot,sumDot,negDot]

theorem flipFirst (n : Nat) (x y z : (level R n).V) :
    tri n ((level R n).opp x) y z = -tri n x y z := by
  unfold tri
  rw [(negProduct n _ _).1,negDot]

theorem flipSecond (n : Nat) (x y z : (level R n).V) :
    tri n x ((level R n).opp y) z = -tri n x y z := by
  unfold tri
  rw [(negProduct n _ _).2,negDot]

theorem flipThird (n : Nat) (x y z : (level R n).V) :
    tri n x y ((level R n).opp z) = -tri n x y z := dotNeg n _ _

theorem swing (a b c d : R) : (a+b)+(c+d) = (a+c)+(d+b) := by
  rw [add_assoc,add_comm b,add_assoc c,← add_assoc]

theorem swapEnds (a b c d : R) : (a+b)+(c+d) = (a+d)+(c+b) := by
  rw [add_comm c d,swing]

theorem adjoints (n : Nat) (x y z : (level R n).V) :
    let c := (level R n).star
    tri n x y z = tri n (c x) z y ∧ tri n x y z = tri n y (c z) (c x) := by
  induction n with
  | zero =>
    change R at x y z
    change x*y*z = x*z*y ∧ x*y*z = y*z*x
    constructor
    · rw [mul_assoc,mul_comm y z,mul_assoc]
    · rw [mul_assoc,mul_comm x]
  | succ n ih =>
    let s := level R n
    have l (a b c : s.V) := (ih a b c).1
    have cyclic (a b c : s.V) := (ih a b c).2
    have r (a b c : s.V) : tri n a b c = tri n c (s.star b) a := by
      rw [l a b c,cyclic,starStar]
    dsimp only
    rw [doubling,doubling,doubling]
    dsimp only [level,double]
    repeat first | rw [starOpp] | rw [starStar] | rw [flipFirst] | rw [flipSecond] |
      rw [flipThird] | rw [neg_neg]
    constructor
    · rw [l x.1 y.1 z.1, r y.2 x.1 z.2,cyclic (s.star y.2) x.2 z.1,starStar,
          cyclic (s.star z.2) x.2 y.1,starStar, swapEnds]
    · rw [cyclic x.1 y.1 z.1,l (s.star y.2) x.2 z.1,starStar,
          cyclic (s.star z.2) y.2 (s.star x.1),starStar,starStar,
          r x.2 (s.star y.1) z.2,starStar]
      exact swing _ _ _ _


-- The identity used to derive contraction survives even when multiplication
-- ceases to be associative and later acquires zero divisors.
variable [OrderedScalar R]

theorem orthogonal (n : Nat) (ω q : (level R n).V) (h : real n ω = 0) :
    tri n ω q q = 0 := by
  have e := (adjoints n ω q q).1
  rw [pureStar n ω h,flipFirst] at e
  have z : (Hamilton.two : R) * tri n ω q q = 0 := by
    rw [Hamilton.two,add_mul,one_mul]
    exact (congrArg (tri n ω q q + ·) e).trans (add_neg _)
  exact (domain z).resolve_left Hamilton.two_pos.2

theorem definite (n : Nat) (x : (level R n).V) :
    nonneg ((level R n).sq x) ∧ ((level R n).sq x = 0 → x = (level R n).z) := by
  induction n with
  | zero => exact ⟨sq_nonneg (R := R) _,fun h => (domain (R := R) h).elim id id⟩
  | succ n ih =>
    obtain ⟨p,a⟩ := ih x.1
    obtain ⟨q,b⟩ := ih x.2
    refine ⟨sum p q,fun h => ?_⟩
    obtain ⟨l,r⟩ := Hamilton.sum_zero p q h
    exact Prod.ext (a l) (b r)

def rate (n : Nat) (γ : R) (ω q : (level R n).V) :=
  let s := level R n
  Hamilton.two * dot n (s.sum (scale (-γ) n q) (s.prod ω q)) q

theorem split (n : Nat) (γ : R) (ω q : (level R n).V) (pure : real n ω = 0) :
    rate n γ ω q = -(Hamilton.two * γ * (level R n).sq q) := by
  have h := orthogonal n ω q pure
  unfold tri at h
  unfold rate
  dsimp only
  rw [sumDot,scaleDot,h,add_zero,neg_mul,mul_neg,mul_assoc]

theorem contracts (n : Nat) (γ : R) (ω q : (level R n).V) (pure : real n ω = 0)
    (speed : Positive γ) (moving : q ≠ (level R n).z) : Positive (-rate n γ ω q) := by
  rw [split n γ ω q pure,neg_neg]
  obtain ⟨nn,zero⟩ := definite n q
  exact Hamilton.positive_product (Hamilton.positive_product Hamilton.two_pos speed)
    ⟨nn,fun h => moving (zero h)⟩

-- This conjunction singles out dimension 2² inside this tower. Its
-- contraction and positive definiteness clauses hold independently of n.
structure Ceiling (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]
    [OrderedScalar R] (n : Nat) : Prop where
  assoc : Assoc (level R n).prod
  orderSensitive : ¬ Comm (level R n).prod
  normProduct : ∀ x y, (level R n).sq ((level R n).prod x y) =
    (level R n).sq x * (level R n).sq y
  positive : ∀ x, x ≠ (level R n).z → Positive ((level R n).sq x)
  contractive : ∀ γ ω q, real n ω = 0 → Positive γ → q ≠ (level R n).z →
    Positive (-rate n γ ω q)

theorem ceiling (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]
    [OrderedScalar R] (n : Nat) : Ceiling R n ↔ n = 2 := by
  constructor
  · exact fun h => (vectorUnique R n).mp ⟨h.assoc,h.orderSensitive⟩
  · rintro rfl
    obtain ⟨a,b⟩ := (vectorUnique R 2).mpr rfl
    refine ⟨a,b,?_,?_,contracts 2⟩
    · intro x y
      change Hamilton.norm (coords ((level R 2).prod x y)) =
        Hamilton.norm (coords x) * Hamilton.norm (coords y)
      rw [coordsProd,Hamilton.multiplicative]
    · intro x h
      obtain ⟨p,z⟩ := definite 2 x
      exact ⟨p, fun hz => h (z hz)⟩

end FTN.Tower

/- Doubling again turns an associator into the defect of norm composition.
   Its sign and magnitude are determined by the fourth input. -/
namespace FTN.Tower
open Hamilton (Scalar OrderedScalar two Positive)
open Hamilton.Scalar
open Hamilton (add_zero neg_add neg_neg mul_neg neg_mul add_mul interchange)

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def Composition (s : Space R) := ∀ x y, s.sq (s.prod x y) = s.sq x * s.sq y

theorem dotComm (n : Nat) (x y : (level R n).V) : dot n x y = dot n y x := by
  induction n with
  | zero => exact mul_comm (R := R) _ _
  | succ n ih => exact paired (· + ·) (ih x.1 y.1) (ih x.2 y.2)

theorem square (n : Nat) (x : (level R n).V) : (level R n).sq x = dot n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact paired (· + ·) (ih x.1) (ih x.2)

theorem sqNeg (n : Nat) (x : (level R n).V) :
    (level R n).sq ((level R n).opp x) = (level R n).sq x := by
  rw [square,negDot,dotNeg,neg_neg,square]

theorem sqStar (n : Nat) (x : (level R n).V) :
    (level R n).sq ((level R n).star x) = (level R n).sq x := by
  induction n with
  | zero => rfl
  | succ n ih => exact paired (· + ·) (ih x.1) (sqNeg n x.2)

theorem sqSum (n : Nat) (x y : (level R n).V) :
    let s := level R n
    s.sq (s.sum x y) = (s.sq x + s.sq y) + two * dot n x y := by
  dsimp only
  rw [square,sumDot,dotComm n x,sumDot,dotComm n y ((level R n).sum x y),sumDot,
    dotComm n y x, square, square, Hamilton.two,add_mul,one_mul, swapEnds]

theorem adjointRight (n : Nat) (x y z : (level R n).V) :
    tri n x y z = tri n z ((level R n).star y) x := by
  rw [(adjoints n x y z).1,(adjoints n _ _ _).2,starStar]

theorem defectFormula (n : Nat) (comp : Composition (level R n))
    (a b c d : (level R n).V) :
    let s := level R n
    let t := double s
    t.sq (t.prod (a,b) (c,d)) =
      t.sq (a,b) * t.sq (c,d) + two * dot n (associator s d a c) b := by
  let s := level R n
  have u : dot n (s.prod a c) (s.prod (s.star d) b) = dot n (s.prod d (s.prod a c)) b := by
    rw [dotComm]
    exact ((adjoints n d (s.prod a c) b).1).symm
  have v : dot n (s.prod d a) (s.prod b (s.star c)) = dot n (s.prod (s.prod d a) c) b := by
    rw [dotComm]
    exact (adjointRight n (s.prod d a) c b).symm
  dsimp only [double,associator]
  rw [sqSum,sqSum,interchange,sqNeg,comp,comp,comp,comp,sqStar,sqStar,dotNeg,u,v,
      sumDot,negDot,← mul_add, add_comm (-_), swing,
      mul_comm (s.sq d) (s.sq a),mul_comm (s.sq d) (s.sq b),
      ← mul_add,← mul_add,← add_mul]


theorem separate (n : Nat) (x y : (level R n).V)
    (e : (level R n).sum x ((level R n).opp y) = (level R n).z) : x = y := by
  induction n with
  | zero =>
    change R at x y
    change x + -y = 0 at e
    exact (neg_neg x).symm.trans (congrArg Neg.neg (Hamilton.neg_unique e).symm |>.trans (neg_neg y))
  | succ n ih =>
    exact Prod.ext (ih x.1 y.1 (congrArg Prod.fst e)) (ih x.2 y.2 (congrArg Prod.snd e))

-- The fourth input b can be chosen to be the associator itself.
-- Then no failure of associativity can escape detection by the norm.
theorem nextComposition [OrderedScalar R] (n : Nat) (comp : Composition (level R n)) :
    Composition (level R (n+1)) ↔ Assoc (level R n).prod := by
  let s := level R n
  constructor
  · intro h d a c
    let b := associator s d a c
    have eqn := defectFormula n comp a b c d
    dsimp only at eqn
    change Composition (double s) at h
    have hz := Hamilton.cancel (eqn.symm.trans ((h (a,b) (c,d)).trans (add_zero _).symm))
    have z : dot n b b = 0 := (Hamilton.OrderedScalar.domain hz).resolve_left Hamilton.two_pos.2
    exact separate n _ _ ((definite n b).2 ((square n b).trans z))
  · intro h x y
    have eqn := defectFormula n comp x.1 x.2 y.1 y.2
    dsimp only [associator] at eqn
    rw [sumDot, negDot, h, add_neg, Hamilton.mul_zero,add_zero] at eqn
    exact eqn

theorem descendAssoc (s : Space R) (h : Assoc (double s).prod) : Assoc s.prod := by
  intro x y z
  have e := h (left s x) (left s y) (left s z)
  rw [LL,LL,LL,LL] at e
  exact congrArg Prod.fst e

theorem descendNorm (s : Space R) (h : Composition (double s)) : Composition s := by
  intro x y
  have e := h (left s x) (left s y)
  rw [LL] at e
  dsimp only [double,left] at e
  rw [s.sz,add_zero,add_zero,add_zero] at e
  exact e

theorem descendComm (s : Space R) (h : Comm (double s).prod) : Comm s.prod := by
  intro x y
  have e := h (left s x) (left s y)
  rw [LL,LL] at e
  exact congrArg Prod.fst e


theorem threshold (P : Nat → Prop) (drop : ∀ m, P (m+1) → P m)
    (k : Nat) (top : P k) (gap : ¬ P (k+1)) (n : Nat) : P n ↔ n ≤ k := by
  have down (a b : Nat) (h : a ≤ b) : P b → P a := by
    induction h with
    | refl => exact id
    | step _ ih => exact fun p => ih (drop _ p)
  exact ⟨fun p => Nat.le_of_not_lt (fun h => gap (down _ _ h p)),fun h => down _ _ h top⟩

section
variable (R)

theorem commutativeLevels (n : Nat) : Comm (level R n).prod ↔ n ≤ 1 := by
  refine threshold (fun m => Comm (level R m).prod) (fun m => descendComm (level R m)) 1
      ?_ ((vectorUnique R 2).mpr rfl).2 n
  intro x y
  change R × R at x y
  dsimp only [level, double, id]
  rw [mul_comm x.fst y.fst, mul_comm y.snd x.snd, add_comm (y.snd * x.fst)]

theorem associativeLevels (n : Nat) : Assoc (level R n).prod ↔ n ≤ 2 :=
  threshold (fun m => Assoc (level R m).prod) (fun m => descendAssoc (level R m)) 2
    ((vectorUnique R 2).mpr rfl).1 (exclude (vectorHigher R 0)) n

/-! ### When does the norm law fail?

The scalar laws exclude 2 = 0, but allow 2 * 2 = 0. In that case changing
a sign leaves any doubled reading unchanged. This removes the signs and
conjugations in the multiplication rule. The doubled four-input pairing
then has a symmetry that cancels the entire norm defect at the next step.
-/
namespace CharacteristicFour
variable {R}
variable (h : two * two = (0:R))

-- Doubled triple product and doubled pairing against a fourth vector.
def T (n : Nat) (x y z : (level R n).V) := two * tri n x y z

include h
theorem sign (x : R) : two * -x = two * x := by
  rw [mul_neg]
  symm
  apply Hamilton.neg_unique
  have zz := congrArg (· * x) h
  rw [mul_assoc, Hamilton.zero_mul] at zz
  exact (show two * x + two * x = two*(two*x) by rw [Hamilton.two,add_mul 1 1 ((1+1)*x),one_mul]).trans zz

theorem conjugate (n : Nat) (x y : (level R n).V) :
    two * dot n x ((level R n).star y) = two * dot n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [level,double,dot]
    rw [dotNeg,mul_add,sign h, ih, mul_add]

theorem cycle (n : Nat) (x y z : (level R n).V) :
    T n x y z = T n y ((level R n).star z) x := by
  unfold T
  rw [(adjoints n x y z).2]
  exact conjugate h n _ _

theorem star1 (n : Nat) (x y z : (level R n).V) :
    T n ((level R n).star x) y z = T n x y z :=
  (cycle h n _ _ _).trans ((conjugate h n _ x).trans (cycle h n x y z).symm)

theorem star2 (n : Nat) (x y z : (level R n).V) :
    T n x ((level R n).star y) z = T n x y z := by
  rw [cycle h, star1 h, ← cycle h]

theorem swap (n : Nat) (x y z : (level R n).V) :
    T n x y z = T n y x z := by
  rw [cycle h,star2 h]
  have e : T n y z x = T n ((level R n).star y) x z :=
    congrArg (two * ·) (adjoints n y z x).1
  exact e.trans (star1 h _ _ _ _)

theorem add (n : Nat) (x y z t : (level R n).V) :
    T n ((level R n).sum x y) z t = T n x z t + T n y z t := by
  rw [cycle h,cycle h n x,cycle h n y]
  unfold T tri
  rw [dotComm, sumDot, dotComm n x, dotComm n y, mul_add]

theorem expand (n : Nat) (x y z : (level R (n+1)).V) :
    T (n+1) x y z = (T n x.1 y.1 z.1 + T n x.2 y.2 z.1) +
      (T n x.1 y.2 z.2 + T n x.2 y.1 z.2) := by
  have e : T (n+1) x y z =
      (T n x.1 y.1 z.1 + T n ((level R n).star y.2) x.2 z.1) +
      (T n y.2 x.1 z.2 + T n x.2 ((level R n).star y.1) z.2) := by
    unfold T
    rw [doubling,mul_add,mul_add,mul_add,sign h]
  rw [e,star1 h,star2 h,swap h n y.2 x.2,swap h n y.2 x.1]

-- Swapping the two middle inputs of this pairing will remove the defect.
def A (n : Nat) (x y z t : (level R n).V) := T n ((level R n).prod x y) z t

theorem shift (n : Nat) (x y z t : (level R n).V) :
    A n x y z t = T n x y ((level R n).prod z ((level R n).star t)) := by
  rw [A, cycle h]
  unfold T tri
  rw [dotComm]

theorem flip (n : Nat) (x y z t : (level R n).V) :
    A n x y z t = A n y x z t := by rw [shift h,shift h,swap h]

theorem expandA (n : Nat) (x y z t : (level R (n+1)).V) :
    A (n+1) x y z t =
      ((A n x.1 y.1 z.1 t.1 + A n x.2 y.2 z.1 t.1) +
       (A n x.1 y.2 z.2 t.1 + A n x.2 y.1 z.2 t.1)) +
      ((A n x.1 y.1 z.2 t.2 + A n x.2 y.2 z.2 t.2) +
       (A n x.1 y.2 z.1 t.2 + A n x.2 y.1 z.1 t.2)) := by
  have u (a b : (level R n).V) :
      T n ((level R (n+1)).prod x y).1 a b = A n x.1 y.1 a b + A n x.2 y.2 a b := by
    have opp (c : (level R n).V) : T n ((level R n).opp c) a b = T n c a b := by
      unfold T
      rw [flipFirst,sign h]
    dsimp only [level,double]
    rw [add h,opp]
    refine congrArg (A n x.1 y.1 a b + ·) ?_
    rw [← A,shift h,star1 h,swap h,← shift h]
  have v (a b : (level R n).V) :
      T n ((level R (n+1)).prod x y).2 a b = A n x.1 y.2 a b + A n x.2 y.1 a b := by
    dsimp only [level,double]
    rw [add h,← A,← A,flip h n y.2,shift h n x.2,star2 h,← shift h]
  rw [A,expand h,u,v,u,v]

-- In each half the middle swap exchanges just two summands.
theorem symmetric (n : Nat) (x y z t : (level R n).V) :
    A n x y z t = A n x z y t := by
  induction n with
  | zero =>
    change R at x y z t
    change two * (x*y*z*t) = two * (x*z*y*t)
    rw [mul_assoc x y z, mul_assoc x z y, mul_comm y z]
  | succ n ih =>
    rw [expandA h, expandA h]
    rw [ih x.1 y.1 z.1 t.1, ih x.2 y.2 z.1 t.1, ih x.1 y.2 z.2 t.1, ih x.2 y.1 z.2 t.1,
      ih x.1 y.1 z.2 t.2, ih x.2 y.2 z.2 t.2, ih x.1 y.2 z.1 t.2, ih x.2 y.1 z.1 t.2]
    refine paired (· + ·) (swapEnds _ _ _ _) ?_
    rw [add_comm (_ + _) (_ + _), swapEnds]

theorem allLevels (n : Nat) : Composition (level R n) := by
  induction n with
  | zero =>
    intro x y
    change R at x y
    change x*y*(x*y) = x*x*(y*y)
    rw [mul_assoc x, mul_assoc x, Hamilton.mul_left_comm y]
  | succ n ih =>
    intro x y
    have e := defectFormula n ih x.1 x.2 y.1 y.2
    dsimp only [associator] at e
    have v : A n y.2 x.1 y.1 x.2 = T n y.2 ((level R n).prod x.1 y.1) x.2 := by
      rw [flip h,symmetric h,A,swap h]
    unfold A T tri at v
    rw [sumDot,negDot,mul_add,mul_neg,v,add_neg,add_zero] at e
    exact e

end CharacteristicFour

-- At level four two elements of squared norm two multiply to zero.
-- This obstruction persists by restriction to every higher level.
theorem exactComposition (n : Nat) :
    Composition (level R n) ↔ n ≤ 3 ∨ two * two = (0:R) := by
  have down {a b : Nat} (le : a ≤ b) : Composition (level R b) → Composition (level R a) := by
    induction le with
    | refl => exact id
    | step _ ih => exact fun h => ih (descendNorm _ h)
  constructor
  · intro h
    cases Nat.lt_or_ge 3 n with
    | inr le => exact .inl le
    | inl gt =>
      have e := down gt h (sedL R) (sedR R)
      obtain ⟨a,b,c⟩ := sedenion R
      rw [a,b,c,Space.sz] at e
      exact .inr e.symm
  · rintro (le | zero)
    · apply down le
      have comp : Composition (level R 2) := by
        intro x y
        change Hamilton.norm (coords ((level R 2).prod x y)) =
          Hamilton.norm (coords x) * Hamilton.norm (coords y)
        rw [coordsProd, Hamilton.multiplicative]
      intro x y
      have eqn := defectFormula 2 comp x.1 x.2 y.1 y.2
      dsimp only [associator] at eqn
      rw [sumDot, negDot, ((vectorUnique R 2).mpr rfl).1, add_neg, Hamilton.mul_zero,add_zero] at eqn
      exact eqn
    · exact CharacteristicFour.allLevels zero n

theorem compositionCut (gap : two * two ≠ (0:R)) (n : Nat) :
    Composition (level R n) ↔ n ≤ 3 :=
  (exactComposition R n).trans ⟨fun h => h.resolve_right gap, Or.inl⟩

theorem compositionLevels [OrderedScalar R] (n : Nat) :
    Composition (level R n) ↔ n ≤ 3 :=
  compositionCut R (Hamilton.positive_product Hamilton.two_pos Hamilton.two_pos).2 n

-- Arithmetic modulo four witnesses the exceptional case.
private theorem allFour {p : Fin 4 → Prop} (a : p ⟨0, by decide⟩) (b : p ⟨1, by decide⟩)
    (c : p ⟨2, by decide⟩) (d : p ⟨3, by decide⟩) : ∀ i, p i
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨3,_⟩ => d
  | ⟨n+4,h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

theorem allLevelsWitness :
    ∃ K : Type, ∃ (_ : Zero K) (_ : One K) (_ : Add K) (_ : Mul K) (_ : Neg K) (_ : Scalar K),
      two * two = (0 : K) ∧ ¬ Assoc (level K 3).prod ∧ ∀ n, Composition (level K n) := by
  letI : Zero (Fin 4) := ⟨⟨0, by decide⟩⟩
  letI : One (Fin 4) := ⟨⟨1, by decide⟩⟩
  haveI : Scalar (Fin 4) := by
    constructor
    case one_ne_zero => exact fun h => (by decide : (1 : Nat) ≠ 0) (congrArg Fin.val h)
    case neg_one_ne_one => exact fun h => (by decide : (3 : Nat) ≠ 1) (congrArg Fin.val h)
    all_goals apply allFour
    all_goals first | rfl | apply allFour
    all_goals first | rfl | (apply allFour <;> rfl)
  refine ⟨Fin 4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, rfl, exclude (vectorHigher _ 0), ?_⟩
  exact CharacteristicFour.allLevels rfl

theorem ladder [OrderedScalar R] (n : Nat) :
    (Comm (level R n).prod ↔ n ≤ 1) ∧
    (Assoc (level R n).prod ↔ n ≤ 2) ∧
    (Composition (level R n) ↔ n ≤ 3) ∧
    (∀ γ ω q, real n ω = 0 → Positive γ → q ≠ (level R n).z → Positive (-rate n γ ω q)) :=
  ⟨commutativeLevels R n, associativeLevels R n, compositionLevels R n, contracts n⟩

end

end FTN.Tower

/-! ### Minimal tests for a level of the tower

A checklist may ask for any subset of six literals, one assertion and one
denial of each law. Neighboring levels differ in at most one answer.
-/
namespace FTN.Tower
open Hamilton (Scalar two)

inductive Test where
  | comm | assoc | norm

variable (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def holdsAt (n : Nat) : Test → Prop
  | .comm => Comm (level R n).prod
  | .assoc => Assoc (level R n).prod
  | .norm => Composition (level R n)

-- `ask t true` selects a law. `ask t false` selects its negation.
def passesTests (ask : Test → Bool → Bool) (n : Nat) :=
  ∀ t, (ask t true = true → holdsAt R n t) ∧ (ask t false = true → ¬ holdsAt R n t)

variable (ask : Test → Bool → Bool)

theorem passesTestsIff (gap : two * two ≠ (0:R)) (n : Nat) :
    passesTests R ask n ↔
      ask .comm (!decide (n ≤ 1)) = false ∧
      ask .assoc (!decide (n ≤ 2)) = false ∧
      ask .norm (!decide (n ≤ 3)) = false := by
  have bit (t : Test) (k : Nat) (e : holdsAt R n t ↔ n ≤ k) :
      ((ask t true = true → holdsAt R n t) ∧ (ask t false = true → ¬ holdsAt R n t)) ↔
        ask t (!decide (n ≤ k)) = false := by
    have off {b : Bool} (h : b ≠ true) : b = false := by
      cases b
      · rfl
      · exact absurd rfl h
    by_cases h : n ≤ k
    · rw [decide_eq_true h]
      exact ⟨fun p => off (fun on => p.2 on (e.mpr h)),
        fun f => ⟨fun _ => e.mpr h, fun on => (nomatch f.symm.trans on)⟩⟩
    · rw [decide_eq_false h]
      exact ⟨fun p => off (fun on => h (e.mp (p.1 on))),
        fun f => ⟨fun on => (nomatch f.symm.trans on), fun _ q => h (e.mp q)⟩⟩
  have c := bit .comm 1 (commutativeLevels R n)
  have a := bit .assoc 2 (associativeLevels R n)
  have q := bit .norm 3 (compositionCut R gap n)
  exact ⟨fun h => ⟨c.mp (h _), a.mp (h _), q.mp (h _)⟩,
    fun h t => match t with
      | .comm => c.mpr h.1
      | .assoc => a.mpr h.2.1
      | .norm => q.mpr h.2.2⟩

-- Of 64 checklists, precisely two isolate level 2 and two isolate level 3.
-- For quaternions, norm composition is optional. For octonions, failure
-- of commutativity is optional. No other level is isolated.
theorem isolatesIff (gap : two * two ≠ (0:R)) (n : Nat) :
    (∀ m, passesTests R ask m ↔ m = n) ↔
    (n = 2 ∧ ask .comm false = true ∧ ask .assoc true = true ∧
      ask .comm true = false ∧ ask .assoc false = false ∧ ask .norm false = false) ∨
    (n = 3 ∧ ask .assoc false = true ∧ ask .norm true = true ∧
      ask .comm true = false ∧ ask .assoc true = false ∧ ask .norm false = false) := by
  have on {b : Bool} (h : b ≠ false) : b = true := by
    cases b
    · exact absurd rfl h
    · rfl
  have read (m) := passesTestsIff R ask gap m
  constructor
  · intro h
    have give (m) := (read m).symm.trans (h m)
    have top := (give n).mpr rfl
    match n with
    | 0 => exact absurd ((give 1).mp top) (by decide)
    | 1 => exact absurd ((give 0).mp top) (by decide)
    | 2 =>
      left
      refine ⟨rfl, ?_, ?_, top⟩
      · exact on fun e =>
          absurd ((give 1).mp ⟨e,top.2⟩) (by decide)
      · exact on fun e =>
          absurd ((give 3).mp ⟨top.1,e,top.2.2⟩) (by decide)
    | 3 =>
      right
      refine ⟨rfl, ?_, ?_, top⟩
      · exact on fun e =>
          absurd ((give 2).mp ⟨top.1,e,top.2.2⟩) (by decide)
      · exact on fun e =>
          absurd ((give 4).mp ⟨top.1,top.2.1,e⟩) (by decide)
    | k+4 => exact absurd ((give (k+5)).mp top) (Nat.succ_ne_self _)
  · rintro (⟨rfl,c,a,t⟩ | ⟨rfl,a,q,t⟩) m
    · refine ⟨fun h => (vectorUnique R m).mp ⟨(h _).1 a, (h _).2 c⟩, ?_⟩
      exact fun e => e.symm ▸ (read 2).mpr t
    · constructor
      · intro h
        have lo := Nat.lt_of_not_ge (fun e => (h _).2 a ((associativeLevels R m).mpr e))
        exact Nat.le_antisymm ((compositionCut R gap m).mp ((h _).1 q)) lo
      · exact fun e => e.symm ▸ (read 3).mpr t

end FTN.Tower

/-! ## Two-bit coordinates for the signed axes in `N.Source` -/
namespace FTN.Geometry
open N.Category N.Source FTN.Tower Sum

-- The two bit indices select i and j. The inner Bool is positive for +1.
def unit (a b : Bool) (positive : Bool := true) : Basis 2 :=
  let z : Basis 1 := if a then inr positive else inl positive
  if b then inr z else inl z

def twist (a b c d : Bool) := ((a ^^ b) && c) ^^ (b && d)

theorem signRule (a b c d : Bool) :
    product 2 (unit a b) (unit c d) =
      unit (a ^^ c) (b ^^ d) (!(twist a b c d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem determinant (a b c d : Bool) :
    (twist a b c d ^^ twist c d a b) = ((a && d) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem cocycle (a b c d e f : Bool) :
    (twist a b c d ^^ twist (a ^^ c) (b ^^ d) e f) =
    (twist c d e f ^^ twist a b (c ^^ e) (d ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def leaf (s : Bool) := if s then construct else refute

def encode (x : Basis 2) : N.Category :=
  let pair (p a b : Bool) := parallel (leaf p) (parallel (leaf a) (leaf b))
  match x with
  | inl (inl p) => pair p true true
  | inl (inr p) => pair p false true
  | inr (inl p) => pair p true false
  | inr (inr p) => pair p false false

def four (f : Bool → Bool → N.Category) :=
  parallel (parallel (f false false) (f true false))
           (parallel (f false true) (f true true))

theorem table :
    m_hamiltonSigns = four (fun a b => four (fun c d => leaf (!(twist a b c d)))) ∧
    m_orderMatters = parallel (encode (product 2 i j)) (encode (product 2 j i)) := ⟨rfl,rfl⟩

def encodeOct (x : Basis 3) : N.Category :=
  Sum.elim (fun a => tick (encode a)) (fun b => pile (encode b)) x

theorem oct :
    let p := product 3
    let ell : Basis 3 := inr (unit false false)
    m_octDefect = parallel (encodeOct (p (p (inl i) (inl j)) ell))
                           (encodeOct (p (inl i) (p (inl j) ell))) ∧
    m_octLeft ≠ m_octRight := by
  refine ⟨rfl, ?_⟩
  intro h
  have hh := (N.Category.parallel.inj (N.Category.pile.inj h)).1
  exact N.Category.noConfusion (show N.Category.construct = N.Category.refute from hh)

theorem cancellations :
    product 2 j k = neg 2 (product 2 k j) ∧ product 2 k k = product 2 j j ∧
    m_sedCancellation = parallel m_bits (N.dual m_bits) := ⟨rfl,rfl,rfl⟩

-- Relate the sparse inputs to the dense signed output and its norm.
def represents (m : N.Category) (q : Hamilton.Q Int) :=
  let s := fun (p : Bool) => if p then (1 : Int) else -1
  ∃ w x y z, q = ⟨s w, s x, s y, s z⟩ ∧
    m = parallel (parallel (leaf w) (leaf x)) (parallel (leaf y) (leaf z))

def steps : Nat → N.Category
  | 0 => construct
  | n + 1 => tick (steps n)

theorem factors :
    let x : Hamilton.Q Int := ⟨1,1,0,0⟩
    let y : Hamilton.Q Int := ⟨1,0,1,0⟩
    let xy := Hamilton.mul x y
    let yx := Hamilton.mul y x
    m_onePlusI = parallel (encode (unit false false)) (encode i) ∧
    m_onePlusJ = parallel (encode (unit false false)) (encode j) ∧
    represents m_factorsIJ xy ∧ represents m_factorsJI yx ∧
    m_normProduct = steps (Hamilton.norm x * Hamilton.norm y).toNat ∧
    m_normIJ = steps (Hamilton.norm xy).toNat ∧
    m_normJI = steps (Hamilton.norm yx).toNat :=
  ⟨rfl,rfl,⟨true,true,true,true,rfl,rfl⟩,⟨true,true,true,false,rfl,rfl⟩,rfl,rfl,rfl⟩

end FTN.Geometry

namespace FTN.Geometry
open FTN.Tower Sum

def realOne : (n : Nat) → Basis n
  | 0 => true
  | n + 1 => inl (realOne n)

theorem neutral (n : Nat) :
    conj n (realOne n) = realOne n ∧
    (∀ x, product n (realOne n) x = x) ∧
    (∀ x, product n x (realOne n) = x) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun _ => rfl, ?_⟩
    intro x
    change Bool at x
    cases x <;> rfl
  | succ n ih =>
    obtain ⟨bar, l, r⟩ := ih
    refine ⟨congrArg inl bar, ?_, ?_⟩
    · intro x
      change Sum (Basis n) (Basis n) at x
      cases x with
      | inl a => exact congrArg inl (l a)
      | inr b => exact congrArg inr (r b)
    · intro x
      change Sum (Basis n) (Basis n) at x
      cases x with
      | inl a => exact congrArg inl (r a)
      | inr b =>
        change inr (α := Basis n) (product n b (conj n (realOne n))) = inr b
        rw [bar, r]

-- The associativity test at the new axis is exactly the old commutativity test.
theorem transfer (n : Nat) (x y : Basis n) :
    let p := product (n+1)
    let e : Basis (n+1) := inr (realOne n)
    p (p (inl x) (inl y)) e = p (inl x) (p (inl y) e) ↔
      product n x y = product n y x := by
  change inr (α := Basis n) (product n (realOne n) (product n x y)) =
         inr (product n (product n (realOne n) y) x) ↔ _
  rw [(neutral n).2.1, (neutral n).2.1]
  exact ⟨inr.inj, congrArg inr⟩

end FTN.Geometry

/-! ## Durations, derivations and N witnesses

An N numeral is the value of advancing the positive leaf. The same clock
controls the arithmetical action on chains, strict admission in the staged
logic, and the gap where duality of guarded objects is available.
-/
namespace FTN
open N N.Category N.Source

def numeral : Nat → Category
  | 0 => construct
  | k + 1 => tick (numeral k)

theorem readNumeral (k) : height (numeral k) = k := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem successor (k) : τ (numeral k) = numeral (k+1) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg tick ih

theorem duration (n s : Nat) : advance n (numeral s) = numeral (s+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg τ ih).trans (successor (s+n))

theorem addition (a b : Nat) : act (numeral a) (numeral b) = numeral (b+a) := by
  induction a with
  | zero => rfl
  | succ _ ih => exact congrArg tick ih

theorem durationFaithful (x : Category) (a b : Nat) :
    advance a x = advance b x ↔ a = b := by
  refine ⟨fun h => ?_, fun h => congrArg (fun n => advance n x) h⟩
  have e := congrArg height h
  rw [elapsed, elapsed] at e
  exact Arithmetic.addCancel e

theorem primeDuration (x : Category) (k : Nat) (pos : 0 < k) :
    ∃ xs, Arithmetic.AllPrime xs ∧ advance (Arithmetic.product xs) x = advance k x ∧
      ∀ ys, Arithmetic.AllPrime ys → advance (Arithmetic.product ys) x = advance k x →
        xs.Perm ys ∧ ∀ p, Arithmetic.multiplicity p xs = Arithmetic.multiplicity p ys := by
  obtain ⟨xs, hx, ex⟩ := Arithmetic.synthesis.existence k pos
  refine ⟨xs, hx, (durationFaithful x _ _).mpr ex, ?_⟩
  intro ys hy ey
  exact Arithmetic.synthesis.uniqueness xs ys hx hy
    (ex.trans ((durationFaithful x _ _).mp ey).symm)

theorem polynomialTime {e f} (h : Arithmetic.norm e = Arithmetic.norm f)
    (ρ : Nat → Nat) (x : Category) :
    advance (Arithmetic.eval ρ e) x = advance (Arithmetic.eval ρ f) x :=
  (durationFaithful _ _ _).mpr (Arithmetic.semiringReflection h ρ)

-- Every later edge is represented by one use of the minted positive gap.
def Edge (s t : Nat) :=
  ∃ g, act (act m_step (numeral g)) (numeral s) = numeral t

theorem positiveGap (s t : Nat) : Edge s t ↔ s < t := by
  constructor
  · rintro ⟨g,h⟩
    change act (numeral (g+1)) (numeral s) = numeral t at h
    have ht := congrArg height ((addition (g+1) s).symm.trans h)
    rw [readNumeral, readNumeral] at ht
    exact ht ▸ Nat.lt_succ_of_le (Nat.le_add_right s g)
  · intro h
    obtain ⟨g, e⟩ := Nat.le.dest h
    refine ⟨g, (addition (g+1) s).trans (congrArg numeral ?_)⟩
    exact (Nat.succ_add s g).symm.trans e

theorem certificateEdge {v} (h : Stages.Checked v) (s t : Nat) :
    v.admit t (v.reflect s) ↔ Edge s t :=
  (Stages.allLater h s t).trans (positiveGap s t).symm

theorem guardedDuality {v} (h : Stages.Checked v) (s t : Nat) (X : Chu.Object.{u}) :
    Nonempty (Chu.Iso (Chu.dual (Chu.later s t X)) (Chu.later s t (Chu.dual X))) ↔
      v.admit t (v.reflect s) :=
  (Chu.dualLaterIff s t X).trans (Stages.allLater h s t).symm

theorem oneNewClaim {v} (h : Stages.Checked v) (s : Nat) (c : Stages.Claim) :
    (v.admit (s+1) c ∧ ¬ v.admit s c) ↔ c = v.reflect s := by
  refine (Stages.newTickets h s (s+1) c).trans ⟨?_, ?_⟩
  · rintro ⟨r,hc,a,b⟩
    exact hc.trans (congrArg v.reflect (Nat.le_antisymm (Nat.le_of_lt_succ b) a))
  · exact fun e => ⟨s, e, Nat.le_refl s, Nat.lt_succ_self s⟩

-- The exported pair of rows witnesses why the step to τ matters.
theorem diagonalExample :
    dual m_p = m_p ∧ m_byPolarity = m_rowP ∧ m_byEvolution = m_byInput ∧
    m_byEvolution ≠ m_rowP ∧ m_byEvolution ≠ m_rowQ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact paired parallel (actCommutes m_p m_p) (actCommutes m_q m_q)
  · exact fun e => escapes act m_p (Category.parallel.inj e).1
  · exact fun e => escapes act m_q (Category.parallel.inj e).2

-- These are laws about the source mints as operators on *arbitrary* inputs.
theorem openMints (x : Category) :
    act m_I x = x ∧ act m_no x = dual x ∧ act m_step x = tick x ∧
    act m_lift x = pile x ∧ act m_copy x = parallel x x ∧
    act m_roundTrip x = x ∧ act m_firstEdge x = parallel x (tick x) ∧
    act m_storedIdentity x = x ∧ act (τ m_I) x ≠ act (τ m_storedIdentity) x ∧
    act m_timesSix x = parallel (act (numeral 6) x) (act (numeral 6) x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, involution x, rfl, rfl, distinguish x, rfl⟩

theorem tickReading (s : Nat) :
    act m_firstEdge (numeral s) = parallel (numeral s) (numeral (s+1)) ∧
    τ (act m_firstEdge (numeral s)) = act m_firstEdge (numeral (s+1)) ∧
    act m_oldGuest (numeral s) = numeral (Stages.hotel.f (.inr s)) ∧
    m_newGuest = numeral (Stages.hotel.f (.inl ())) :=
  ⟨rfl, (actCommutes _ _).trans (congrArg (act m_firstEdge) (successor s)), rfl, rfl⟩

theorem booleanReading (x y : Bool) :
    act (Geometry.leaf x) (Geometry.leaf y) = Geometry.leaf (x == y) := by
  cases x <;> cases y <;> rfl

end FTN

/-! ### Which Hurwitz integers square to −1? -/
namespace FTN.Hamilton.Exact

open Scalar OrderedScalar

theorem natUnit {n : Nat} (h : n*n = 1) : n = 1 := by
  cases n with
  | zero => cases h
  | succ n =>
    change (n.succ*n + n).succ = Nat.succ 0 at h
    exact congrArg Nat.succ (Nat.eq_zero_of_add_eq_zero_left (Nat.succ.inj h))

theorem intUnit {x : Int} (h : x*x = 1) : x = 1 ∨ x = -1 := by
  revert x
  apply Integer.signs
  · exact fun n e => .inl (congrArg Int.ofNat (natUnit (n := n) (Int.ofNat.inj e)))
  · intro n e
    rw [neg_mul, mul_neg, neg_neg] at e
    exact .inr (congrArg Neg.neg (congrArg Int.ofNat (natUnit (n := n) (Int.ofNat.inj e))))

theorem splitUnit {a b : Int} (ha : nonneg a) (hb : nonneg b) (h : a+b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  have e : m + n = 1 := Int.ofNat.inj h
  cases n with
  | zero => exact .inl ⟨congrArg Int.ofNat e,rfl⟩
  | succ n =>
    have z := Nat.succ.inj e
    exact .inr ⟨congrArg Int.ofNat (Nat.eq_zero_of_add_eq_zero_right z),
      congrArg Int.ofNat (congrArg Nat.succ (Nat.eq_zero_of_add_eq_zero_left z))⟩

def squareMinusOne (q : Hurwitz) : Prop :=
  same (times (value q) (value q)) (value (.integral (scalar (-1))))

-- The norm forces a unit. Adding the real part of q² to the squared
-- norm then cancels all three imaginary coordinates, leaving 2w² = 0.
theorem pureUnit {q : Hurwitz} (h : squareMinusOne q) :
    (value q).num.w = 0 ∧ norm (value q).num = Int.ofNat ((value q).den * (value q).den) := by
  obtain ⟨n,hn⟩ := hurwitzNorm q
  have en := natUnit (normUnique h (normProduct hn hn) (n := 1) rfl)
  subst n
  let a := (value q).num
  let d := Int.ofNat ((value q).den * (value q).den)
  change (1 : Int) * norm a = d * 1 at hn
  rw [one_mul,mul_one] at hn
  have hw := congrArg Q.w h
  change (1 : Int) * (mul a a).w = d * (-1) at hw
  rw [one_mul,mul_neg,mul_one] at hw
  have e : norm a + (mul a a).w = 0 := by rw [hn, hw, add_neg]
  change (a.w*a.w + a.x*a.x + (a.y*a.y + a.z*a.z)) +
    (a.w*a.w + -(a.x*a.x) + (-(a.y*a.y) + -(a.z*a.z))) = 0 at e
  rw [interchange, interchange (a.w*a.w), add_neg, add_zero,
    ← neg_add, add_neg, add_zero] at e
  exact ⟨(pair_zero e).1, hn⟩


def signedAxis (q : Hurwitz) : Prop :=
  q = .integral i ∨ q = .integral (neg i) ∨
  q = .integral j ∨ q = .integral (neg j) ∨
  q = .integral k ∨ q = .integral (neg k)

-- Common half shift precludes a vanishing real coordinate. In the
-- integral case, exactly one of the three imaginary squares is one.
theorem sixAxes (q : Hurwitz) : squareMinusOne q ↔ signedAxis q := by
  constructor
  · intro h
    obtain ⟨w, e⟩ := pureUnit h
    cases q with
    | half a =>
      obtain ⟨n,hn⟩ := oddSquare a.w
      change odd a.w = 0 at w
      rw [w,zero_mul] at hn
      have bad : Int.ofNat 0 = Int.ofNat (4*n+1) := hn
      cases Int.ofNat.inj bad
    | integral a =>
      change a.w = 0 at w
      change (a.w*a.w + a.x*a.x + (a.y*a.y + a.z*a.z)) = 1 at e
      rw [w,zero_mul,zero_add] at e
      rcases splitUnit (sq_nonneg a.x) (sum (sq_nonneg a.y) (sq_nonneg a.z)) e with p|p
      · obtain ⟨y,z⟩ := pair_zero p.2
        rcases intUnit p.1 with x|x
        · exact .inl (congrArg Hurwitz.integral (Q.eq w x y z))
        · exact .inr (.inl (congrArg Hurwitz.integral (Q.eq w x y z)))
      · have x := (domain p.1).elim id id
        refine .inr (.inr ?_)
        rcases splitUnit (sq_nonneg a.y) (sq_nonneg a.z) p.2 with r|r
        · have z := (domain r.2).elim id id
          rcases intUnit r.1 with y|y
          · exact .inl (congrArg Hurwitz.integral (Q.eq w x y z))
          · exact .inr (.inl (congrArg Hurwitz.integral (Q.eq w x y z)))
        · have y := (domain r.1).elim id id
          refine .inr (.inr ?_)
          rcases intUnit r.2 with z|z
          · exact .inl (congrArg Hurwitz.integral (Q.eq w x y z))
          · exact .inr (congrArg Hurwitz.integral (Q.eq w x y z))
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

-- The half unit ω = (1+i+j+k)/2 cycles i,j,k by conjugation.
def omega : H := value (.half (scalar 0))

def rotate (a : Q Int) : H :=
  times (times omega (value (.integral a))) (grid (conj omega.num))

theorem omegaCycle :
    sameScalar (squareNorm omega) (nat 1) ∧
    same (times (times omega omega) omega) (value (.integral (scalar (-1)))) ∧
    same (rotate i) (value (.integral j)) ∧
    same (rotate j) (value (.integral k)) ∧
    same (rotate k) (value (.integral i)) ∧
    same (rotate (neg i)) (value (.integral (neg j))) ∧
    same (rotate (neg j)) (value (.integral (neg k))) ∧
    same (rotate (neg k)) (value (.integral (neg i))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- None of the six axes is fixed by quaternion conjugation.
theorem axisMoves (q : Hurwitz) (hq : squareMinusOne q) :
    conj (value q).num ≠ (value q).num := by
  have ne : (-1 : Int) ≠ 1 := Scalar.neg_one_ne_one
  rcases (sixAxes q).mp hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun e => ne (congrArg Q.x e)
  · exact fun e => ne (congrArg Q.x e.symm)
  · exact fun e => ne (congrArg Q.y e)
  · exact fun e => ne (congrArg Q.y e.symm)
  · exact fun e => ne (congrArg Q.z e)
  · exact fun e => ne (congrArg Q.z e.symm)

-- A sequence head is fixed by †. In fact a whole sequence can be fixed.
-- Thus even an assignment allowed to inspect the entire tree cannot send
-- every category to an imaginary unit while turning † into conjugation.
theorem noAxisReading (f : N.Category → Hurwitz) (axes : ∀ x, squareMinusOne (f x))
    (flip : ∀ x, (value (f (N.dual x))).num = conj (value (f x)).num) : False :=
  axisMoves _ (axes N.Source.m_selfDual) (flip N.Source.m_selfDual).symm

end FTN.Hamilton.Exact

/-! ## A scalar line and three imaginary coordinates

The four-axis cancellation of 05fe3f8:kernel/shells.bend admits a converse.
The center and the kernel of the sum give a unique decomposition. This
uses ordinary Hamilton coordinates, without assuming inverses of 2 or 4.
Interpreting the scalar coordinate as physical time is a further step.
-/
namespace FTN.Hamilton.Axes
open Scalar OrderedScalar
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def Central (q : Q R) := ∀ p, mul q p = mul p q
def turn (u q : Q R) := mul (mul u q) (conj u)
def shell (q : Q R) := add (add q (turn i q)) (add (turn j q) (turn k q))
def vector (q : Q R) : Q R := ⟨0, q.x, q.y, q.z⟩

theorem project (q : Q R) : shell q = scalar (four * q.w) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [shell, turn, i, j, k, mul, conj, add, scalar, one_mul, mul_one,
      mul_zero, zero_mul, mul_neg, neg_zero, neg_neg, add_zero, zero_add, add_neg,
      neg_add_self]
    conv => rhs; simp only [scalar, four, two, add_mul, one_mul]
  rw [← neg_add, add_neg]

variable [OrderedScalar R]

theorem kernel (q : Q R) : shell q = scalar 0 ↔ q.w = 0 := by
  rw [project]
  constructor
  · intro h
    exact (domain (show four * q.w = 0 from congrArg Q.w h)).resolve_left four_pos.2
  · intro h
    rw [h, mul_zero]

theorem center (q : Q R) : Central q ↔ q = scalar q.w := by
  constructor
  · intro h
    have vanish (t : R) (e : t = -t) : t = 0 := by
      have z : two * t = 0 := by
        rw [two, add_mul, one_mul]
        exact (congrArg (t + ·) e).trans (add_neg _)
      exact (domain z).resolve_left two_pos.2
    have hx := congrArg Q.z (h j)
    have hy := congrArg Q.z (h i).symm
    have hz := congrArg Q.y (h i)
    simp only [i, j, mul, one_mul, mul_one, mul_zero, zero_mul, neg_zero, add_zero, zero_add] at hx hy hz
    exact Q.eq rfl (vanish _ hx) (vanish _ hy) (vanish _ hz)
  · intro h p
    rw [h, scalar_left, right_scalar]

-- Although the shell formula chooses axes, its kernel can be recovered
-- without choosing any basis, by testing against the center.
theorem orthogonal (v : Q R) :
    shell v = scalar 0 ↔ ∀ c, Central c → dot v c = 0 := by
  constructor
  · intro h c hc
    rw [(center c).mp hc]
    conv => lhs; simp only [dot, scalar, (kernel v).mp h, zero_mul, mul_zero, zero_add]
  · intro h
    have eq := h (scalar 1) ((center _).mpr rfl)
    conv at eq => lhs; simp only [dot, scalar, mul_one, mul_zero, add_zero]
    exact (kernel v).mpr eq

theorem decomposition (q c v : Q R) :
    (Central c ∧ shell v = scalar 0 ∧ add c v = q) ↔
      c = scalar q.w ∧ v = vector q := by
  constructor
  · rintro ⟨hc,hv,rfl⟩
    have hc := (center c).mp hc
    have hv := (kernel v).mp hv
    rw [hc]
    constructor
    · conv => rhs; simp only [add, scalar, hv, add_zero]
      rfl
    · conv => rhs; simp only [add, scalar, vector, zero_add]
      exact Q.eq hv rfl rfl rfl
  · rintro ⟨rfl,rfl⟩
    refine ⟨(center _).mpr rfl, (kernel _).mpr rfl, ?_⟩
    conv => lhs; simp only [add, scalar, vector, add_zero, zero_add]

-- The same product gives the positive norm via q q̄ and a signed form via q².
omit [OrderedScalar R] in
theorem interval (q : Q R) :
    (mul q q).w = norm (scalar q.w) + -norm (vector q) := by
  conv => lhs; simp only [mul, add_assoc]
  conv => rhs; simp only [norm, dot, scalar, vector, zero_mul, zero_add, add_zero, neg_add, add_assoc]

end FTN.Hamilton.Axes

/-! ## Which rational points make the cycle an internal symmetry?

Work with integer squared lengths, the integral grid and translation by its
points. Requiring a unit in the family to cycle the three axes singles out
the Hurwitz order. Permuting coordinates externally would not suffice.
-/
namespace FTN.Hamilton.Exact
open Scalar

/-- For a unit, u i = j u is conjugation i ↦ j with the inverse cleared.
    All three equations use the numerator since both sides have the same denominator. -/
def Cycles (u : H) : Prop :=
  sameScalar (squareNorm u) (nat 1) ∧
  mul u.num i = mul j u.num ∧ mul u.num j = mul k u.num ∧ mul u.num k = mul i u.num

def opposite (u : H) : H := ⟨neg u.num,u.den,u.positive⟩

theorem omegaCycles : Cycles omega := ⟨rfl,rfl,rfl,rfl⟩

-- Any rational unit implementing this cycle is one of the two lifts.
theorem cycleUnique {u : H} (h : Cycles u) :
    same u omega ∨ same u (opposite omega) := by
  obtain ⟨unit, hi, hj, hk⟩ := h
  have hx := congrArg Q.z hj
  have hy := congrArg Q.x hk
  have hz := congrArg Q.y hi
  simp only [mul, i, j, k, mul_zero, zero_mul, mul_one, one_mul, neg_zero, add_zero, zero_add] at hx hy hz
  let d := Int.ofNat u.den
  change (1:Int) * norm u.num = d*d*1 at unit
  rw [one_mul,mul_one] at unit
  unfold norm dot at unit
  rw [hx,hy,hz] at unit
  have e : (two*u.num.w)*(two*u.num.w) = d*d := by
    unfold two
    rw [add_mul, one_mul, add_mul, mul_add]
    exact unit
  have signs {t : Int} (ht : t*t = d*d) : t = d ∨ t = -d := by
    have z : (t + -d)*(t+d) = 0 := by
      rw [add_mul, mul_add, neg_mul, mul_add, mul_comm d t, ht, add_comm (t*d), add_neg]
    rcases OrderedScalar.domain z with a | b
    · exact .inl (cancel (a := -d) (((add_comm _ _).trans a).trans (neg_add_self d).symm))
    · exact .inr (neg_unique ((add_comm _ _).trans b))
  rcases signs e with p|p
  · left
    change scale two u.num = scale d ⟨1,1,1,1⟩
    unfold scale
    dsimp only
    rw [hx,hy,hz,p,mul_one]
  · right
    change scale two u.num = scale d ⟨-1,-1,-1,-1⟩
    unfold scale
    dsimp only
    rw [hx,hy,hz,p,mul_neg,mul_one]

/-- Adding an ordinary integral quaternion keeps the chosen denominator. -/
def shift (q : H) (a : Q Int) : H :=
  ⟨add q.num (scale (Int.ofNat q.den) a), q.den, q.positive⟩

/-- A set of rational points containing the integral grid, stable under its
    translations, and having integer squared lengths. No half-grid assumed. -/
structure IntegralFamily (P : H → Prop) : Prop where
  respects : ∀ {q r}, same q r → P q → P r
  whole : ∀ a, P (value (.integral a))
  shiftBy : ∀ {q}, P q → ∀ a, P (shift q a)
  lengths : ∀ {q}, P q → ∃ n, sameScalar (squareNorm q) (nat n)

variable {P : H → Prop}

-- Subtract squared lengths before and after translation by a.
-- The polarization identity forces twice every coordinate to be integral.
def IntegralSquaredLength (q : H) := ∃ n, sameScalar (squareNorm q) (nat n)

theorem localPairing {q : H} {a : Q Int} (hq : IntegralSquaredLength q)
    (ha : IntegralSquaredLength (shift q a)) :
    ∃ b : Int, two * dot a q.num = Int.ofNat q.den * b := by
  obtain ⟨n,hn⟩ := hq
  obtain ⟨m,hm⟩ := ha
  let d := Int.ofNat q.den
  change (1:Int) * norm q.num = d*d*Int.ofNat n at hn
  change (1:Int) * norm (add q.num (scale d a)) = d*d*Int.ofNat m at hm
  rw [one_mul] at hn
  rw [one_mul, variation, hn, add_left_comm, ← mul_add] at hm
  refine ⟨Int.ofNat m + -(Int.ofNat n + norm a), ?_⟩
  apply cancelFactor (c := d) (fun e => Nat.ne_of_gt q.positive (Int.ofNat.inj e))
  change d * (two * dot a q.num) = d * (d * (Int.ofNat m + -(Int.ofNat n + norm a)))
  rw [← mul_assoc d d, mul_add, mul_neg, ← hm, add_assoc, add_neg, add_zero]

theorem IntegralFamily.pairing (h : IntegralFamily P) {q : H} (hq : P q) (a : Q Int) :
    ∃ b : Int, two * dot a q.num = Int.ofNat q.den * b :=
  localPairing (h.lengths hq) (h.lengths (h.shiftBy hq a))

theorem IntegralFamily.contained (h : IntegralFamily P) {q : H} (hq : P q) :
    ∃ r : Hurwitz, same q (value r) := by
  obtain ⟨w,hw⟩ := h.pairing hq (scalar 1)
  obtain ⟨x,hx⟩ := h.pairing hq i
  obtain ⟨y,hy⟩ := h.pairing hq j
  obtain ⟨z,hz⟩ := h.pairing hq k
  simp only [dot,scalar,i,j,k,zero_mul,one_mul,add_zero,zero_add] at hw hx hy hz
  let a : Q Int := ⟨w,x,y,z⟩
  have eq : same q (grid a) := Q.eq hw hx hy hz
  obtain ⟨n,hn⟩ := h.lengths hq
  have e := scalarTrans (normCongr (equivalence.symm eq)) hn
  obtain ⟨r,hr⟩ := (halfGrid a).mp ⟨n, (one_mul _).symm.trans e⟩
  exact ⟨r, equivalence.trans eq hr⟩

theorem IntegralFamily.rigidity (h : IntegralFamily P) :
    (∃ u, P u ∧ Cycles u) ↔ ∀ q, P q ↔ ∃ r : Hurwitz, same q (value r) := by
  constructor
  · rintro ⟨u,hu,hc⟩
    have hw : P omega := by
      rcases cycleUnique hc with e|e
      · exact h.respects e hu
      · exact h.respects (q := shift (opposite omega) oneIJK) rfl
          (h.shiftBy (h.respects e hu) oneIJK)
    intro q
    refine ⟨h.contained, ?_⟩
    rintro ⟨r,hr⟩
    apply h.respects (equivalence.symm hr)
    cases r with
    | integral a => exact h.whole a
    | half a =>
      have e : shift omega a = value (.half a) := by
        refine ratioEq ?_ rfl
        apply Q.eq <;> exact add_comm 1 _
      exact e ▸ h.shiftBy hw a
  · intro hall
    exact ⟨omega, (hall omega).mpr ⟨.half (scalar 0),rfl⟩, omegaCycles⟩

/-- The Hurwitz order satisfies the hypotheses, including translation
    invariance for arbitrary representatives of the same rational point. -/
theorem hurwitzFamily : IntegralFamily (fun q => ∃ r : Hurwitz, same q (value r)) where
  respects e := fun ⟨r,h⟩ => ⟨r,equivalence.trans (equivalence.symm e) h⟩
  whole a := ⟨.integral a,rfl⟩
  lengths := by
    rintro q ⟨r,e⟩
    obtain ⟨n,hn⟩ := hurwitzNorm r
    exact ⟨n, scalarTrans (normCongr e) hn⟩
  shiftBy := by
    rintro q ⟨r,e⟩ a
    have move {p : H} (h : same q p) : same (shift q a) (shift p a) := by
      have distribute (t : Int) (x y : Q Int) :
          scale t (add x y) = add (scale t x) (scale t y) := by
        apply Q.eq <;> exact mul_add _ _ _
      have commute (s t : Int) : scale s (scale t a) = scale t (scale s a) := by
        apply Q.eq <;> exact mul_left_comm _ _ _
      change scale (Int.ofNat p.den) (add q.num (scale (Int.ofNat q.den) a)) =
        scale (Int.ofNat q.den) (add p.num (scale (Int.ofNat p.den) a))
      rw [distribute,distribute,h,commute]
    have t := move e
    cases r with
    | integral b =>
      refine ⟨.integral (add b a),equivalence.trans t ?_⟩
      have one : scale 1 a = a := by apply Q.eq <;> exact one_mul _
      change scale 1 (add b (scale 1 a)) = scale 1 (add b a)
      rw [one]
    | half b =>
      refine ⟨.half (add b a),equivalence.trans t ?_⟩
      apply congrArg (scale (2:Int))
      have coords (x y : Int) : odd x + two*y = odd (x+y) := by
        unfold odd two
        rw [mul_add _ x y, add_assoc, add_comm (1:Int) ((1+1)*y), add_assoc]
      exact Q.eq (coords b.w a.w) (coords b.x a.x) (coords b.y a.y) (coords b.z a.z)

end FTN.Hamilton.Exact

/-! ### Recognizing the Hurwitz order from squared lengths -/
namespace FTN.Hamilton.Exact
open Scalar

-- If a rational square is integral, the original rational is integral.
-- Use the earlier prime factorization of the denominator.
open FTN.Arithmetic in
theorem squareDivisibility (d : Nat) (hd : 0 < d) (x : Nat)
    (h : d*d ∣ x*x) : d ∣ x := by
  obtain ⟨ps, hp, e⟩ := factor d hd
  subst d
  clear hd
  induction ps generalizing x with
  | nil => exact ⟨x, (Nat.one_mul x).symm⟩
  | cons p ps ih =>
    change (p * Arithmetic.product ps) * (p * Arithmetic.product ps) ∣ x*x at h
    have dvd : p ∣ x*x := by
      obtain ⟨k,e⟩ := h
      exact ⟨_,e.trans ((mulAssoc _ _ _).trans (mulAssoc _ _ _))⟩
    obtain ⟨y,rfl⟩ := (euclid hp.1 dvd).elim id id
    have sq (b : Nat) : p*b * (p*b) = p*p * (b*b) := by
      rw [mulAssoc, ← mulAssoc b p, Nat.mul_comm b p, mulAssoc p b, mulAssoc]
    obtain ⟨k,e⟩ := h
    rw [sq,sq,mulAssoc (p*p)] at e
    have pos := Nat.lt_trans (Nat.succ_pos 0) hp.1.1
    obtain ⟨z,ez⟩ := ih y hp.2 ⟨k,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pos pos) e⟩
    exact ⟨z,(congrArg (p * ·) ez).trans (mulAssoc _ _ _).symm⟩

theorem unsquare (d : Nat) (hd : 0 < d) (x : Int)
    (h : ∃ n, x*x = Int.ofNat d * Int.ofNat d * n) : ∃ w, x = Int.ofNat d * w := by
  have pos (a : Nat) (e : ∃ n, Int.ofNat (a*a) = Int.ofNat (d*d) * n) : d ∣ a := by
    obtain ⟨n,hn⟩ := e
    apply squareDivisibility d hd
    cases n with
    | ofNat b => exact ⟨b, Int.ofNat.inj hn⟩
    | negSucc b =>
      change Int.ofNat (a*a) = Int.ofNat (d*d) * -Int.ofNat (b+1) at hn
      rw [mul_neg] at hn
      have z : Int.ofNat (a*a + d*d*(b+1)) = 0 :=
        (congrArg (· + Int.ofNat (d*d*(b+1))) hn).trans (neg_add_self _)
      exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (Nat.mul_pos (Nat.mul_pos hd hd) (Nat.succ_pos _)) (Nat.le_add_left _ _))
        (Int.ofNat.inj z))
  revert h
  apply Integer.signs (P := fun t => (∃ n, t*t = Int.ofNat d * Int.ofNat d * n) →
    ∃ w, t = Int.ofNat d * w) _ _ x
  · intro a ha
    obtain ⟨w,ew⟩ := pos a ha
    exact ⟨Int.ofNat w,congrArg Int.ofNat ew⟩
  · rintro a ⟨n,ha⟩
    rw [neg_mul,mul_neg,neg_neg] at ha
    obtain ⟨w,ew⟩ := pos a ⟨n,ha⟩
    exact ⟨-Int.ofNat w, (congrArg Neg.neg (congrArg Int.ofNat ew)).trans
      (mul_neg (Int.ofNat d) (Int.ofNat w)).symm⟩

-- A rational quaternion belongs to the Hurwitz order exactly when
-- it has integer squared length before translation and after each of
-- the three imaginary-axis shifts. The real axis needs no test.
def Probes (q : H) :=
  IntegralSquaredLength q ∧ IntegralSquaredLength (shift q i) ∧
  IntegralSquaredLength (shift q j) ∧ IntegralSquaredLength (shift q k)

theorem probeIff (q : H) :
    Probes q ↔ ∃ r : Hurwitz, same q (value r) := by
  constructor
  · rintro ⟨h,hi,hj,hk⟩
    obtain ⟨x,hx⟩ := localPairing h hi
    obtain ⟨y,hy⟩ := localPairing h hj
    obtain ⟨z,hz⟩ := localPairing h hk
    simp only [dot,i,j,k,zero_mul,one_mul,add_zero,zero_add] at hx hy hz
    let d := Int.ofNat q.den
    obtain ⟨n,hn⟩ := h
    have e := scaleNorm q.num two
    change (1:Int) * norm q.num = d*d*Int.ofNat n at hn
    rw [one_mul] at hn
    rw [hn, mul_left_comm] at e
    unfold norm dot scale at e
    dsimp only at e
    have sq (a : Int) : (d*a)*(d*a) = d*d*(a*a) := by
      rw [mul_assoc, mul_left_comm a d, mul_assoc]
    rw [hx,hy,hz,sq,sq,sq,add_assoc,← mul_add,← mul_add] at e
    obtain ⟨w,hw⟩ := unsquare q.den q.positive (two*q.num.w)
      ⟨two*two*Int.ofNat n + -(x*x + (y*y+z*z)),by
        rw [mul_add,mul_neg,← e,add_assoc,add_neg,add_zero]⟩
    let a : Q Int := ⟨w,x,y,z⟩
    have eq : same q (grid a) := Q.eq hw hx hy hz
    have len := scalarTrans (b := squareNorm q) (c := nat n)
      (normCongr (equivalence.symm eq)) ((one_mul _).trans hn)
    obtain ⟨r,hr⟩ := (halfGrid a).mp ⟨n,(one_mul _).symm.trans len⟩
    exact ⟨r,equivalence.trans eq hr⟩
  · intro h
    exact ⟨hurwitzFamily.lengths h, hurwitzFamily.lengths (hurwitzFamily.shiftBy h i),
      hurwitzFamily.lengths (hurwitzFamily.shiftBy h j),
      hurwitzFamily.lengths (hurwitzFamily.shiftBy h k)⟩

-- Maximality recovers the internal cycle, even if the family was
-- never required to contain a unit, the grid or any translates.
def MaximalProbes (P : H → Prop) :=
  (∀ q, P q → Probes q) ∧
  ∀ S : H → Prop, (∀ q, S q → Probes q) → (∀ q, P q → S q) → ∀ q, S q → P q

theorem maximalProbesIff {P : H → Prop} :
    MaximalProbes P ↔ ∀ q, P q ↔ ∃ r : Hurwitz, same q (value r) := by
  constructor
  · rintro ⟨valid,maximal⟩ q
    exact (Iff.intro (valid q) (maximal Probes (fun _ h => h) valid q)).trans (probeIff q)
  · intro h
    exact ⟨fun q p => (probeIff q).mpr ((h q).mp p),
      fun _ valid _ q s => (h q).mpr ((probeIff q).mp (valid q s))⟩

theorem maximalCycle {P : H → Prop} (h : MaximalProbes P) : ∃ u, P u ∧ Cycles u :=
  ⟨omega, (maximalProbesIff.mp h omega).mpr ⟨.half (scalar 0), rfl⟩, omegaCycles⟩

-- Every one of the four measurements is necessary. The first
-- counterexample has length squared 1/3. Each of the remaining
-- counterexamples has length squared 1 and exactly one shift to 16/5.
theorem independentProbes :
    (∃ q, ¬ IntegralSquaredLength q ∧ IntegralSquaredLength (shift q i) ∧
        IntegralSquaredLength (shift q j) ∧ IntegralSquaredLength (shift q k)) ∧
    (∃ q, IntegralSquaredLength q ∧ ¬ IntegralSquaredLength (shift q i) ∧
        IntegralSquaredLength (shift q j) ∧ IntegralSquaredLength (shift q k)) ∧
    (∃ q, IntegralSquaredLength q ∧ IntegralSquaredLength (shift q i) ∧
        ¬ IntegralSquaredLength (shift q j) ∧ IntegralSquaredLength (shift q k)) ∧
    (∃ q, IntegralSquaredLength q ∧ IntegralSquaredLength (shift q i) ∧
        IntegralSquaredLength (shift q j) ∧ ¬ IntegralSquaredLength (shift q k)) := by
  have third : ¬ (9:Nat) ∣ 3 :=
    fun h => Nat.not_le_of_lt (by decide) (Arithmetic.divisorBound (by decide : 0 < 3) h)
  have frac : ¬ (25:Nat) ∣ 80 := fun h =>
    Nat.not_le_of_lt (show 5 < 25 by decide)
      (Arithmetic.divisorBound (by decide : 0 < 5)
        (Arithmetic.dvdDiff (a := 75) ⟨3, by rfl⟩ h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨0,1,1,1⟩,3,by decide⟩, ?_, ⟨2, by rfl⟩, ⟨2, by rfl⟩, ⟨2, by rfl⟩⟩
    rintro ⟨n,e⟩
    exact third ⟨n,Int.ofNat.inj e⟩
  · refine ⟨⟨⟨4,3,0,0⟩,5,by decide⟩, ⟨1, by rfl⟩, ?_, ⟨2, by rfl⟩, ⟨2, by rfl⟩⟩
    rintro ⟨n,e⟩
    exact frac ⟨n,Int.ofNat.inj e⟩
  · refine ⟨⟨⟨4,0,3,0⟩,5,by decide⟩, ⟨1, by rfl⟩, ⟨2, by rfl⟩, ?_, ⟨2, by rfl⟩⟩
    rintro ⟨n,e⟩
    exact frac ⟨n,Int.ofNat.inj e⟩
  · refine ⟨⟨⟨4,0,0,3⟩,5,by decide⟩, ⟨1, by rfl⟩, ⟨2, by rfl⟩, ⟨2, by rfl⟩, ?_⟩
    rintro ⟨n,e⟩
    exact frac ⟨n,Int.ofNat.inj e⟩

end FTN.Hamilton.Exact

namespace FTN.Hamilton.Exact
open Scalar

-- The first switch tests q. The remaining switches test q+1, q+i,
-- q+j and q+k. Rotate the coordinates to handle any omitted axis.
def Detects (b w x y z : Bool) :=
  ∀ q, (b = true → IntegralSquaredLength q) →
    (w = true → IntegralSquaredLength (shift q (scalar 1))) →
    (x = true → IntegralSquaredLength (shift q i)) →
    (y = true → IntegralSquaredLength (shift q j)) →
    (z = true → IntegralSquaredLength (shift q k)) → ∃ r : Hurwitz, same q (value r)

theorem omitReal {b x y z : Bool} (test : Detects b false x y z) :
    b = true ∧ x = true ∧ y = true ∧ z = true := by
  obtain ⟨⟨a,na,ai,aj,ak⟩, ⟨c,cc,nc,cj,ck⟩, ⟨d,dd,di,nd,dk⟩, ⟨e,ee,ei,ej,ne⟩⟩ :=
    independentProbes
  have run (q : H) := fun f => fun fi fj fk =>
    (probeIff q).mpr (test q f (fun h => nomatch h) fi fj fk)
  have need {u : Bool} (h : ¬ ¬ (u = true)) : u = true := by
    cases u
    · exact False.elim (h (fun e => nomatch e))
    · rfl
  exact ⟨need fun n => na (run a (fun h => (n h).elim) (fun _ => ai) (fun _ => aj) (fun _ => ak)).1,
    need fun n => nc (run c (fun _ => cc) (fun h => (n h).elim) (fun _ => cj) (fun _ => ck)).2.1,
    need fun n => nd (run d (fun _ => dd) (fun _ => di) (fun h => (n h).elim) (fun _ => dk)).2.2.1,
    need fun n => ne (run e (fun _ => ee) (fun _ => ei) (fun _ => ej) (fun h => (n h).elim)).2.2.2⟩

def roll (q : H) : H := ⟨⟨q.num.z,q.num.w,q.num.x,q.num.y⟩,q.den,q.positive⟩

theorem rollLength (q : H) : IntegralSquaredLength (roll q) ↔ IntegralSquaredLength q := by
  have len : squareNorm (roll q) = squareNorm q := by
    refine ratioEq ?_ rfl
    change norm (roll q).num = norm q.num
    simp only [norm,dot,roll]
    rw [add_assoc, add_comm (q.num.z*q.num.z), ← add_assoc (q.num.w*q.num.w), add_assoc]
  unfold IntegralSquaredLength
  rw [len]

theorem Detects.rollBack {b w x y z : Bool} (h : Detects b w x y z) :
    Detects b x y z w := by
  intro q f fw fx fy fz
  have v := h (roll q) (fun e => (rollLength q).mpr (f e))
    (fun e => (rollLength (shift q k)).mpr (fz e))
    (fun e => (rollLength (shift q (scalar 1))).mpr (fw e))
    (fun e => (rollLength (shift q i)).mpr (fx e))
    (fun e => (rollLength (shift q j)).mpr (fy e))
  have probe (a : Q Int) := hurwitzFamily.lengths (hurwitzFamily.shiftBy v a)
  exact (probeIff q).mp ⟨(rollLength q).mp (hurwitzFamily.lengths v),
    (rollLength (shift q i)).mp (probe j), (rollLength (shift q j)).mp (probe k),
    (rollLength (shift q k)).mp (probe (scalar 1))⟩

theorem minimumCoordinateTests :
    Detects true false true true true ∧
    ∀ b w x y z, Detects b w x y z →
      4 ≤ lowBit b + lowBit w + lowBit x + lowBit y + lowBit z := by
  refine ⟨fun q f _ fi fj fk => (probeIff q).mp ⟨f rfl,fi rfl,fj rfl,fk rfl⟩, ?_⟩
  intro b w x y z h
  cases w
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := omitReal h
    exact Nat.le_refl _
  cases x
  · obtain ⟨rfl,rfl,rfl,_⟩ := omitReal h.rollBack
    exact Nat.le_refl _
  cases y
  · obtain ⟨rfl,rfl,_,_⟩ := omitReal h.rollBack.rollBack
    exact Nat.le_refl _
  cases z
  · obtain ⟨rfl,_,_,_⟩ := omitReal h.rollBack.rollBack.rollBack
    exact Nat.le_refl _
  cases b <;> decide

end FTN.Hamilton.Exact

namespace FTN.Hamilton.Exact
open Scalar

/-! ## Which selections of the five squared lengths suffice? -/
private theorem halve {x : Int} (h : ¬ Odd x) : ∃ u, x = two*u := by
  obtain ⟨u,b,e⟩ := parity x
  cases b
  · exact ⟨u,e.trans (add_zero _)⟩
  · exact (h ⟨u,e⟩).elim

private theorem noOddDouble {x t : Int} (e : x = two*t) : ¬ Odd x := by
  rintro ⟨b,h⟩
  obtain ⟨m,hm⟩ := oddSquare b
  obtain ⟨n,hn⟩ := squareBit t false
  have et : build t false = odd b := (add_zero _).trans (e.symm.trans h)
  rw [et,hm] at hn
  exact gap _ (by decide : 0 < 1) (by decide) _ _ (Int.ofNat.inj hn)

private theorem evenRoot {x t : Int} (e : x*x = two*t) : ∃ u, x = two*u := by
  apply halve
  rintro ⟨a,rfl⟩
  exact noOddDouble e (oddProduct a a)

private theorem regroup (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by
  rw [mul_assoc, mul_left_comm b c, mul_assoc]

-- A rational root x/d of X² − aX + b is integral.
-- Complete the square and use parity to cancel the residual two.
private theorem monicRoot {d : Nat} (hd : 0 < d) (x a b : Int)
    (h : x*x + Int.ofNat d*Int.ofNat d*b = Int.ofNat d*a*x) :
    ∃ w, x = Int.ofNat d*w := by
  let r := Int.ofNat d
  have nz : r ≠ 0 := fun e => Nat.ne_of_gt hd (Int.ofNat.inj e)
  have sq (u v : Int) : (u + -v)*(u + -v) = u*u + -(two*(v*u)) + v*v := by
    rw [add_mul,mul_add,neg_mul,mul_add,mul_neg,mul_neg,neg_add,neg_neg,
      mul_comm u v,two,add_mul,one_mul,neg_add,add_assoc,add_assoc,add_assoc]
  have ed : (two*x + -(r*a))*(two*x + -(r*a)) = r*r*(a*a + -(two*two*b)) := by
    rw [sq, regroup two, mul_left_comm (r*a) two, ← mul_assoc two two, ← h,
      mul_add (two*two), neg_add, ← add_assoc, add_neg, zero_add, regroup r,
      add_comm, mul_add, mul_neg, mul_left_comm (two*two)]
  obtain ⟨k,ek⟩ := unsquare d hd (two*x + -(r*a)) ⟨_, ed⟩
  have ex : two*x = r*(k+a) := by rw [mul_add,← ek,add_assoc,neg_add_self,add_zero]
  have et : (k+a)*(k+a) = two*(a*(k+a) + -(two*b)) := by
    rw [ek,regroup] at ed
    have t := cancelFactor (c := r*r) (fun e => nz ((OrderedScalar.domain e).elim id id)) ed
    rw [add_mul k a, mul_add k, t, mul_comm k a, mul_add two, mul_neg, ← mul_assoc two two,
      add_comm _ (a*k), ← add_assoc, ← mul_add, add_assoc, add_comm (-(two*two*b)),
      ← add_assoc, two, add_mul (1:Int) 1 (a*(k+a)), one_mul]
  obtain ⟨v,ev⟩ := evenRoot et
  exact ⟨v,cancelFactor two_pos.2 (ex.trans ((congrArg (r*·) ev).trans (mul_left_comm _ _ _)))⟩

-- For odd t every aᵢ t − aᵢ² is even. The equation then makes
-- t² even, contradicting oddness.
private theorem evenShift {a : Q Int} {t : Int}
    (h : t*t + norm a = (dot oneIJK a + two)*t) : ∃ v, t = two*v := by
  apply halve
  rintro ⟨u, rfl⟩
  have coord (b : Int) : ∃ v, b*odd u + -(b*b) = two*v := by
    obtain ⟨c,k,rfl⟩ := parity b
    cases k
    · change ∃ v, (two*c+0)*odd u + -((two*c+0)*(two*c+0)) = two*v
      refine ⟨c*odd u + -(c*(two*c)), ?_⟩
      rw [add_zero,mul_assoc,mul_assoc,← mul_neg, ← mul_add]
    · exact oddPair (oddProduct c u) (oddNeg (oddProduct c c))
  obtain ⟨w,hw⟩ := coord a.w
  obtain ⟨x,hx⟩ := coord a.x
  obtain ⟨y,hy⟩ := coord a.y
  obtain ⟨z,hz⟩ := coord a.z
  have e : odd u * odd u = two*((w+x)+(y+z)+odd u) := by
    have arg := congrArg (· + -norm a) h
    rw [add_assoc,add_neg,add_zero,add_mul,add_assoc,add_comm (two*odd u),← add_assoc] at arg
    rw [arg]
    simp only [oneIJK,dot,norm,one_mul,add_mul,neg_add]
    rw [interchange (a.w*odd u + a.x*odd u), interchange (a.w*odd u), interchange (a.y*odd u),
      hw,hx,hy,hz,←mul_add,←mul_add,←mul_add,←mul_add]
  obtain ⟨v,hv⟩ := evenRoot e
  exact noOddDouble hv ⟨u,rfl⟩


-- Subtract one from each measurement and clear its denominator.
private theorem shifted {q : H} (u : Q Int) (hu : norm u = 1)
    (h : IntegralSquaredLength (shift q u)) :
    ∃ z : Int, norm q.num + Int.ofNat q.den * (two * dot u q.num) =
      Int.ofNat q.den * Int.ofNat q.den * z := by
  obtain ⟨n,hn⟩ := h
  let d := Int.ofNat q.den
  change (1:Int) * norm (add q.num (scale d u)) = d*d*Int.ofNat n at hn
  rw [one_mul,variation,hu,mul_one,←add_assoc] at hn
  exact ⟨Int.ofNat n + -1,by
    rw [mul_add,mul_neg,mul_one,←hn,add_assoc,add_neg,add_zero]⟩

-- For q with numerator p and denominator d, let D = d² and n = ‖p‖².
-- The measured integers aᵢ = (n + 2d pᵢ)/D give a monic quadratic
-- for t = 2n/D by summing the squares of 2d pᵢ = D aᵢ − n.
-- In particular t² + ‖a‖² = (Σaᵢ + 2)t, forcing t to be an even integer.
theorem shiftedOrigin {q : H} (hw : IntegralSquaredLength (shift q (scalar 1)))
    (hx : IntegralSquaredLength (shift q i)) (hy : IntegralSquaredLength (shift q j))
    (hz : IntegralSquaredLength (shift q k)) : IntegralSquaredLength q := by
  obtain ⟨w,ew⟩ := shifted _ rfl hw
  obtain ⟨x,ex⟩ := shifted _ rfl hx
  obtain ⟨y,ey⟩ := shifted _ rfl hy
  obtain ⟨z,ez⟩ := shifted _ rfl hz
  simp only [dot,scalar,i,j,k,zero_mul,one_mul,add_zero,zero_add] at ew ex ey ez
  let a : Q Int := ⟨w,x,y,z⟩
  let d := Int.ofNat q.den
  let D := d*d
  let n := norm q.num
  have vec : scale D a = add (scale n oneIJK) (scale d (scale two q.num)) := by
    apply Q.eq
    all_goals simp only [a,scale,oneIJK,add,mul_one]
    · exact ew.symm
    · exact ex.symm
    · exact ey.symm
    · exact ez.symm
  have eq : scale d (scale two q.num) = add (scale D a) (scale (-n) oneIJK) := by
    rw [vec]
    apply Q.eq <;> dsimp only [add,scale,oneIJK] <;>
      rw [mul_one,mul_one,add_comm n,add_assoc,add_neg,add_zero]
  have e := congrArg norm eq
  rw [scaleNorm,scaleNorm,variation, scaleNorm, symmetric, dot_scale,
    show norm (oneIJK : Q Int) = two*two from rfl,neg_mul,neg_mul,mul_neg,neg_neg,symmetric a oneIJK] at e
  have quad : (two*n)*(two*n) + D*D*norm a = D*(dot oneIJK a + two)*(two*n) := by
    have term : n * (two * (D * dot oneIJK a)) = D*dot oneIJK a * (two*n) := by
      rw [mul_comm, mul_assoc two, mul_comm two, mul_assoc, mul_comm n two]
    rw [term,add_comm (-(D*dot oneIJK a * (two*n))),←add_assoc] at e
    rw [regroup, mul_comm (two*two), add_comm, mul_add, add_mul, mul_assoc D two,
      ←mul_assoc two two, e, add_comm (D * dot oneIJK a * (two*n)), add_assoc,
      neg_add_self, add_zero]
  have pos := Nat.mul_pos q.positive q.positive
  obtain ⟨t,ht⟩ := monicRoot pos _ _ _ quad
  change two*n = D*t at ht
  rw [ht,regroup,←mul_add,regroup D] at quad
  have nz : D ≠ 0 := fun h => Nat.ne_of_gt pos (Int.ofNat.inj h)
  obtain ⟨v,hv⟩ := evenShift (cancelFactor (c := D*D)
    (fun h => nz ((OrderedScalar.domain h).elim id id)) quad)
  have en : n = D*v := cancelFactor two_pos.2
    (ht.trans ((congrArg (D*·) hv).trans (mul_left_comm _ _ _)))
  cases v with
  | ofNat b => exact ⟨b,(one_mul _).trans en⟩
  | negSucc b =>
    obtain ⟨m,hm⟩ := norm_nonneg q.num
    change n = D * -Int.ofNat (b+1) at en
    change n = Int.ofNat m at hm
    rw [mul_neg,hm] at en
    have bad : Int.ofNat (m + q.den*q.den*(b+1)) = 0 :=
      (congrArg (· + D*Int.ofNat (b+1)) en).trans (neg_add_self _)
    exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (Nat.mul_pos pos (Nat.succ_pos _)) (Nat.le_add_left _ _)) (Int.ofNat.inj bad))

-- All five four-test selections suffice and no triple does.
theorem coordinateTests (b w x y z : Bool) :
    Detects b w x y z ↔ 4 ≤ lowBit b + lowBit w + lowBit x + lowBit y + lowBit z := by
  refine ⟨minimumCoordinateTests.2 b w x y z, ?_⟩
  have h := minimumCoordinateTests.1
  have corner : Detects false true true true true := by
    intro q _ hw hx hy hz
    exact (probeIff q).mp ⟨shiftedOrigin (hw rfl) (hx rfl) (hy rfl) (hz rfl),
      hx rfl,hy rfl,hz rfl⟩
  have all : Detects true true true true true :=
    fun q f _ => h q f (fun h => nomatch h)
  cases b <;> cases w <;> cases x <;> cases y <;> cases z
  all_goals first
    | exact fun _ => all
    | exact fun _ => corner
    | exact fun _ => h
    | exact fun _ => h.rollBack
    | exact fun _ => h.rollBack.rollBack
    | exact fun _ => h.rollBack.rollBack.rollBack
    | exact fun small => False.elim ((by decide : ¬ _) small)

end FTN.Hamilton.Exact

/-! ## Which factorization follows?

Prime norm is a property of a Hurwitz element. Its norm factors in
the natural numbers. An ordered word in the elements is stronger
evidence. We check its product and prove what is invariant for *any* two
such certificates, without postulating the existence of a word.
-/
namespace FTN.Hamilton.Exact
open FTN.Arithmetic

theorem primeTwo : Prime 2 := by
  refine ⟨Nat.lt_succ_self _, ?_⟩
  intro d h
  have small := divisorBound (n := 2) (Nat.zero_lt_succ _) h
  match d with
  | 0 => obtain ⟨x,e⟩ := h; rw [Nat.zero_mul] at e; cases e
  | 1 => exact .inl rfl
  | 2 => exact .inr rfl
  | d + 3 => exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 d) small))

def HasNorm (a : H) (n : Nat) := sameScalar (squareNorm a) (nat n)
def PrimeNorm (x : Hurwitz) := ∃ p, Prime p ∧ HasNorm (value x) p

-- Start with a unit. Multiply on the right and record the newest norm first.
-- The index a of Word a ps retains the actual ordered product.
inductive Word : H → List Nat → Prop where
  | unit (a : Hurwitz) (h : HasNorm (value a) 1) : Word (value a) []
  | cons {a ps} (prior : Word a ps) (q : Hurwitz) {p : Nat} (hp : Prime p)
      (h : HasNorm (value q) p) : Word (times a (value q)) (p :: ps)

def Certificate (q : Hurwitz) (ps : List Nat) :=
  ∃ a, Word a ps ∧ same a (value q)

theorem wordNorm {a ps} (w : Word a ps) : AllPrime ps ∧ HasNorm a (Arithmetic.product ps) := by
  induction w with
  | unit _ h => exact ⟨True.intro, h⟩
  | @cons a ps _ q p hp h ih =>
    refine ⟨⟨hp,ih.1⟩, ?_⟩
    change HasNorm _ (p * Arithmetic.product ps)
    rw [Nat.mul_comm]
    exact normProduct ih.2 h

theorem orderedUniqueness {q ps qs} (a : Certificate q ps) (b : Certificate q qs) :
    ps.Perm qs ∧ ∀ p, multiplicity p ps = multiplicity p qs := by
  obtain ⟨x,wx,ex⟩ := a
  obtain ⟨y,wy,ey⟩ := b
  have hx := wordNorm wx
  have hy := wordNorm wy
  exact Arithmetic.synthesis.uniqueness ps qs hx.1 hy.1
    (normUnique (equivalence.trans ex (equivalence.symm ey)) hx.2 hy.2)

theorem exampleWord : Certificate (.integral oneIJK) [2,2] :=
  ⟨_, .cons (.cons (.unit (.integral (scalar 1)) rfl) (.integral oneI) primeTwo rfl)
    (.integral oneJ) primeTwo rfl, rfl⟩

theorem factorNorm {q : Hurwitz} {n} (h : HasNorm (value q) n) (pos : 0 < n) :
    ∃ ps, AllPrime ps ∧ HasNorm (value q) (Arithmetic.product ps) := by
  obtain ⟨ps,hp,e⟩ := Arithmetic.synthesis.existence n pos
  exact ⟨ps, hp, e.symm ▸ h⟩

structure Factors : Prop where
  axes : ∀ q, squareMinusOne q ↔ signedAxis q
  obstruction : ∀ f : N.Category → Hurwitz, (∀ x, squareMinusOne (f x)) →
    (∀ x, (value (f (N.dual x))).num = conj (value (f x)).num) → False
  parity : ∀ q, (∃ n : Nat, norm q = Int.ofNat (4*n)) ↔ ∃ x, same (grid q) (value x)
  closure : ∀ a b, ∃ c, same (times (value a) (value b)) (value c)
  integral : ∀ a, ∃ n, HasNorm (value a) n
  natural : ∀ {q : Hurwitz} {n}, HasNorm (value q) n → 0 < n →
    ∃ ps, AllPrime ps ∧ HasNorm (value q) (Arithmetic.product ps)
  primeWitnesses : PrimeNorm (.integral oneI) ∧ PrimeNorm (.integral oneJ)
  ordered : Certificate (.integral oneIJK) [2,2]
  reverseFails : ¬ same (times (value (.integral oneJ)) (value (.integral oneI)))
                        (value (.integral oneIJK))
  invariant : ∀ {q ps qs}, Certificate q ps → Certificate q qs →
    ps.Perm qs ∧ ∀ p, multiplicity p ps = multiplicity p qs

theorem factors : Factors :=
  ⟨sixAxes, noAxisReading, halfGrid, closed, hurwitzNorm, factorNorm,
   ⟨⟨2,primeTwo,rfl⟩,⟨2,primeTwo,rfl⟩⟩, exampleWord, orderedFactors.2.2.2.1, orderedUniqueness⟩
end FTN.Hamilton.Exact

/-! ## Signed chains and the limit of an associative interpretation -/
namespace FTN.Chains
open N N.Category FTN.Hamilton

inductive Chain : Category → Prop where
  | yes : Chain construct
  | no : Chain refute
  | up {x} : Chain x → Chain (pile x)
  | next {x} : Chain x → Chain (tick x)

-- A signed word in two letters. The evidence restricts evaluation to chains.
def value (A B : Q Int) : (x : Category) → Chain x → Q Int
  | construct, _ => scalar 1
  | refute, _ => scalar (-1)
  | pile x, h => mul A (value A B x (by cases h; assumption))
  | tick x, h => mul B (value A B x (by cases h; assumption))
  | parallel _ _, h => nomatch h
  | sequence _ _, h => nomatch h

variable {x y : Category}

theorem Chain.flip (h : Chain x) : Chain (dual x) := by
  induction h with
  | yes => exact .no
  | no => exact .yes
  | up _ a => exact .up a
  | next _ a => exact .next a

theorem Chain.evolve (h : Chain x) : Chain (τ x) := by
  induction h with
  | yes => exact .next .yes
  | no => exact .next .no
  | up _ a => exact .up a
  | next _ a => exact .next a

theorem Chain.apply (h : Chain x) (g : Chain y) : Chain (act x y) := by
  induction h with
  | yes => exact g
  | no => exact g.flip
  | up _ a => exact .up a
  | next _ a => exact .next a

theorem sign (q : Q Int) : scale (-1) q = neg q := by
  conv => lhs; simp only [scale, neg_mul, Scalar.one_mul]
  rfl

theorem carrySign (p q : Q Int) : mul p (neg q) = neg (mul p q) := by
  rw [← sign, scale_mul, sign]

section
variable (A B : Q Int)

theorem valueDual (h : Chain x) :
    value A B (dual x) h.flip = neg (value A B x h) := by
  induction h with
  | yes | no => rfl
  | up _ a => exact (congrArg (mul A) a).trans (carrySign A _)
  | next _ a => exact (congrArg (mul B) a).trans (carrySign B _)

theorem valueAct (h : Chain x) (g : Chain y) :
    value A B (act x y) (h.apply g) = mul (value A B x h) (value A B y g) := by
  induction h with
  | yes =>
    change value A B y g = mul (scalar 1) (value A B y g)
    rw [scalar_left]
    conv => rhs; simp only [scale, Scalar.one_mul]
  | no => exact (valueDual A B g).trans ((scalar_left (-1) _).trans (sign _)).symm
  | up _ a => exact (congrArg (mul A) a).trans (associative A _ _).symm
  | next _ a => exact (congrArg (mul B) a).trans (associative B _ _).symm

-- The tick at the head acts on the left. Evolution at the leaf acts on the right.
theorem valueEvolve (h : Chain x) :
    value A B (τ x) h.evolve = mul (value A B x h) B := by
  induction h with
  | yes => exact (right_scalar B 1).trans (scalar_left 1 B).symm
  | no => exact (right_scalar B (-1)).trans (scalar_left (-1) B).symm
  | up _ a => exact (congrArg (mul A) a).trans (associative A _ _).symm
  | next _ a => exact (congrArg (mul B) a).trans (associative B _ _).symm

theorem valueTick (h : Chain x) :
    value A B (tick x) h.next = mul B (value A B x h) := rfl

end

theorem order :
    value i j (τ (pile construct)) (Chain.up .yes).evolve = k ∧
    value i j (tick (pile construct)) (Chain.up .yes).next = neg k ∧
    value i j (τ (pile construct)) (Chain.up .yes).evolve ≠
      value i j (tick (pile construct)) (Chain.up .yes).next :=
  ⟨rfl, rfl, (noncommuting (R := Int)).2.2.1⟩

-- In the full language ∘ makes the two associations of ⊥, (∘ ⊤ ⊤), ⊤
-- evaluate to opposite leaves. Associativity therefore erases polarity.
theorem collapse {R : Type u} (m : R → R → R) (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (f : Category → R) (pres : ∀ a b, f (act a b) = m (f a) (f b)) :
    f construct = f refute ∧ ∀ r, f (dual r) = f r := by
  let t := sequence construct construct
  have eq : f construct = f refute := by
    change f (act (act refute t) construct) = f (act refute (act t construct))
    rw [pres, pres, pres, pres, assoc]
  exact ⟨eq, fun r => (pres refute r).trans
    ((congrArg (fun a => m a (f r)) eq.symm).trans (pres construct r).symm)⟩

/-! ### A faithful model in the Hurwitz integers for signed unary chains

Read ↑ and → as left multiplication by A = 1+2i and B = 1+2j.
Their common squared norm 5 detects length but cannot detect order.
To recover the first letter, look at divisibility of all four integral
coordinates by 5 after left multiplication by each conjugate. The choice
of these letters exhibits a representation. The N equations do not pick
out this particular assignment.
-/

def A : Q Int := ⟨1,2,0,0⟩
def B : Q Int := ⟨1,0,2,0⟩
def Multiple (q : Q Int) := ∃ z, q = scale 5 z
def Coprime (p q : Q Int) := ∃ a b, add (mul a p) (mul b q) = scalar 1

-- The identities are integral left Bézout certificates.
theorem letters :
    Coprime A (conj A) ∧ Coprime A (conj B) ∧
    Coprime B (conj A) ∧ Coprime B (conj B) ∧ Coprime (conj A) (conj B) :=
  ⟨⟨⟨1,-1,0,0⟩, ⟨0,-1,0,0⟩, rfl⟩, ⟨⟨1,-1,1,0⟩, ⟨0,-1,-1,0⟩, rfl⟩,
   ⟨⟨1,1,-1,0⟩, ⟨0,-1,-1,0⟩, rfl⟩, ⟨⟨1,0,-1,0⟩, ⟨0,0,-1,0⟩, rfl⟩,
   ⟨⟨1,1,1,0⟩, ⟨0,1,-1,0⟩, rfl⟩⟩

theorem Coprime.detect {p q x : Q Int} (h : Coprime p q) (a : Multiple (mul p x))
    (b : Multiple (mul q x)) : Multiple x := by
  obtain ⟨l,r,e⟩ := h
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨add (mul l u) (mul r v), ?_⟩
  have eq := congrArg (fun t => mul t x) e
  change mul (add _ _) x = mul (scalar 1) x at eq
  rw [linear, associative, associative, hu, hv, scale_mul, scale_mul, scalar_left] at eq
  simp only [scale, add, Scalar.one_mul] at eq
  refine eq.symm.trans ?_
  exact Q.eq (Scalar.mul_add _ _ _).symm (Scalar.mul_add _ _ _).symm
    (Scalar.mul_add _ _ _).symm (Scalar.mul_add _ _ _).symm

theorem fiveNotOne (z : Int) : 5*z ≠ 1 := by
  revert z
  apply Integer.signs
  · intro n h
    have e : 5*n = 1 := Int.ofNat.inj h
    exact Nat.not_succ_le_self 1 (Nat.le_trans (by decide : 2 ≤ 5)
      (Arithmetic.divisorBound (n := 1) (Nat.zero_lt_succ 0) ⟨n, e.symm⟩))
  · intro n h
    rw [mul_neg] at h
    change -(Int.ofNat (5*n)) = 1 at h
    generalize 5*n = k at h
    cases k <;> cases h

theorem signUnit {x : Q Int} (h : norm x = 1) : ¬ Multiple x := by
  rintro ⟨z,rfl⟩
  rw [Exact.scaleNorm, Scalar.mul_assoc] at h
  exact fiveNotOne _ h

theorem strip {p : Q Int} (hp : norm p = 5) (x : Q Int) :
    mul (conj p) (mul p x) = scale 5 x := by
  have e := product_conj (conj p)
  have hn : norm (conj p) = norm p := by
    have iden (a : Int) : -a * -a = a*a :=
      (neg_mul a (-a)).trans ((congrArg Neg.neg (mul_neg a a)).trans (neg_neg _))
    change (p.w * p.w + -p.x * -p.x) + (-p.y * -p.y + -p.z * -p.z) = _
    rw [iden, iden, iden]
    rfl
  rw [conj_conj, hn, hp] at e
  rw [← associative, e, scalar_left]

theorem cancelLetter {p x y : Q Int} (hp : norm p = 5) (h : mul p x = mul p y) : x = y := by
  have e := congrArg (mul (conj p)) h
  rw [strip hp, strip hp] at e
  have n : (5 : Int) ≠ 0 := by intro h; cases h
  exact Q.eq (Exact.cancelFactor n (congrArg Q.w e)) (Exact.cancelFactor n (congrArg Q.x e))
    (Exact.cancelFactor n (congrArg Q.y e)) (Exact.cancelFactor n (congrArg Q.z e))

theorem letterOnUnit {p x : Q Int} (hp : norm p = 5) (hx : norm x = 1) :
    ¬ Multiple (mul p x) := by
  rintro ⟨z, hz⟩
  have h := congrArg norm hz
  rw [multiplicative, hp, hx, Exact.scaleNorm, Scalar.mul_assoc] at h
  exact fiveNotOne (norm z) (Exact.cancelFactor (c := 5) (by intro he; cases he) h.symm)

theorem starts {x : Category} (h : Chain x) :
    ¬ Multiple (value A B x h) ∧
    (Multiple (mul (conj A) (value A B x h)) ∨ Multiple (mul (conj B) (value A B x h)) ∨
     norm (value A B x h) = 1) := by
  induction h with
  | yes | no => exact ⟨signUnit rfl, .inr (.inr rfl)⟩
  | up _ ih =>
    refine ⟨fun m => ih.1 ?_, .inl ⟨_, strip (p := A) rfl _⟩⟩
    rcases ih.2 with left | right | unit
    · exact letters.1.detect m left
    · exact letters.2.1.detect m right
    · exact False.elim (letterOnUnit (p := A) rfl unit m)
  | next _ ih =>
    refine ⟨fun m => ih.1 ?_, .inr (.inl ⟨_, strip (p := B) rfl _⟩)⟩
    rcases ih.2 with left | right | unit
    · exact letters.2.2.1.detect m left
    · exact letters.2.2.2.1.detect m right
    · exact False.elim (letterOnUnit (p := B) rfl unit m)

theorem notBoth {q r : Q Int} (m : ¬ Multiple (mul A q)) (eq : mul A q = mul B r) : False :=
  m (letters.2.2.2.2.detect ⟨q, strip (p := A) rfl q⟩
    ⟨r, (congrArg (mul (conj B)) eq).trans (strip (p := B) rfl r)⟩)

theorem nonempty {p q r : Q Int} (hp : norm p = 5) (hr : norm r = 1) (e : mul p q = r) : False := by
  have eq := congrArg norm e
  rw [multiplicative, hp, hr] at eq
  exact fiveNotOne _ eq

-- Equality of products forces the same outer letter, hence the same tail
-- by cancellation. The two signs remain different when the word runs out.
theorem faithful {x y} (hx : Chain x) (hy : Chain y)
    (e : value A B x hx = value A B y hy) : x = y := by
  induction hx generalizing y with
  | yes =>
    cases hy with
    | yes => rfl
    | no => exact False.elim (Scalar.neg_one_ne_one (congrArg Q.w e.symm))
    | up _ => exact False.elim (nonempty (p := A) rfl rfl e.symm)
    | next _ => exact False.elim (nonempty (p := B) rfl rfl e.symm)
  | no =>
    cases hy with
    | yes => exact False.elim (Scalar.neg_one_ne_one (congrArg Q.w e))
    | no => rfl
    | up _ => exact False.elim (nonempty (p := A) rfl rfl e.symm)
    | next _ => exact False.elim (nonempty (p := B) rfl rfl e.symm)
  | up h ih =>
    cases hy with
    | yes | no => exact False.elim (nonempty (p := A) rfl rfl e)
    | up k => exact congrArg pile (ih k (cancelLetter (p := A) rfl e))
    | next _ => exact False.elim (notBoth (starts (.up h)).1 e)
  | next h ih =>
    cases hy with
    | yes | no => exact False.elim (nonempty (p := B) rfl rfl e)
    | up k => exact False.elim (notBoth (starts (.up k)).1 e.symm)
    | next k => exact congrArg tick (ih k (cancelLetter (p := B) rfl e))

theorem primeLetters : Exact.PrimeNorm (.integral A) ∧ Exact.PrimeNorm (.integral B) := by
  have five : Arithmetic.Prime 5 := (Arithmetic.primeDivisor 5 (by decide)).property.1
  exact ⟨⟨5, five, rfl⟩, ⟨5, five, rfl⟩⟩

-- The same two mints witness opposite orders in the faithful encoding.
open N.Source in
theorem tickOrder :
    value A B m_tickLift (Chain.next (.up .yes)) = ⟨1,2,2,-4⟩ ∧
    value A B m_evolveLift (Chain.up (.next .yes)) = ⟨1,2,2,4⟩ := ⟨rfl,rfl⟩

structure Reading : Prop where
  primes : Exact.PrimeNorm (.integral A) ∧ Exact.PrimeNorm (.integral B)
  injective : ∀ {x y} (hx : Chain x) (hy : Chain y), value A B x hx = value A B y hy → x = y
  polarity : ∀ {x} (h : Chain x), value A B (dual x) h.flip = neg (value A B x h)
  superposition : ∀ {x y} (h : Chain x) (g : Chain y),
    value A B (act x y) (h.apply g) = mul (value A B x h) (value A B y g)
  outside : ∀ {x} (h : Chain x), value A B (tick x) h.next = mul B (value A B x h)
  inside : ∀ {x} (h : Chain x), value A B (τ x) h.evolve = mul (value A B x h) B
  boundary : ∀ f : Category → Q Int, (∀ x y, f (act x y) = mul (f x) (f y)) →
    f construct = f refute ∧ ∀ r, f (dual r) = f r

theorem reading : Reading :=
  ⟨primeLetters, faithful, valueDual A B, valueAct A B, valueTick A B, valueEvolve A B,
   collapse mul associative⟩

end FTN.Chains

/-! ## The verified model

The archived verifier compared the candidate to the specification at every
input. The stage and functor fields below require only their local rules.
The exact operations are compared by value, allowing different denominators.
Agreement means pointwise equality of observations. It says nothing about
implementation identity or all possible models of computation.
-/
namespace FTN
open N N.Category N.Source Hamilton.Exact

-- The numerator of −q + ωq over the common denominator of ωq.
def motion (ω q : H) : H :=
  ⟨Hamilton.velocity (Int.ofNat ω.den) ω.num q.num, ω.den * q.den,
    Nat.mul_pos ω.positive q.positive⟩

structure Verifier where
  functors : N.Functors
  stages : Stages.Candidate
  chu : Chu.Operations.{u}
  formCode : Nat → Bool
  liftLevel : Nat → Nat → Bool
  positive : Chu.Object.{u} → Type u
  negative : Chu.Object.{u} → Type u
  multiply : H → H → H
  squared : H → S
  velocity : H → H → H
  tower : (n : Nat) → Tower.Basis n → Tower.Basis n → Tower.Basis n

structure Checked (v : Verifier.{u}) : Prop where
  rules : N.Rules v.functors
  stage : Stages.Checked v.stages
  evidence : Chu.Checked v.chu
  codes : ∀ n, v.formCode n = true ↔ n < 6
  levels : ∀ s t, v.liftLevel s t = true ↔ s < t
  pos : ∀ x, v.positive x = x.Pos
  neg : ∀ x, v.negative x = x.Neg
  hamilton : ∀ x y, same (v.multiply x y) (times x y)
  norm : ∀ x, sameScalar (v.squared x) (squareNorm x)
  flow : ∀ ω q, ω.num.w = 0 → same (v.velocity ω q) (motion ω q)
  basis : ∀ n x y, v.tower n x y = Tower.product n x y

def reference : Verifier.{u} where
  functors := N.native
  stages := Stages.reference
  chu := Chu.reference
  formCode n := decide (n < 6)
  liftLevel s t := decide (s < t)
  positive := Chu.Object.Pos
  negative := Chu.Object.Neg
  multiply := times
  squared := squareNorm
  velocity := motion
  tower := Tower.product

theorem reference_checked : Checked reference.{u} :=
  ⟨N.localRules, Stages.reference_checked, Chu.referenceChecked,
   fun _ => ⟨of_decide_eq_true, decide_eq_true⟩,
   fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩,
   fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl⟩

structure Agreement (v w : Verifier.{u}) : Prop where
  structural : N.Agrees v.functors w.functors
  evidence : Chu.Agrees v.chu w.chu
  proofs : ∀ t c, v.stages.proof t c ↔ w.stages.proof t c
  admission : ∀ t c, v.stages.admit t c ↔ w.stages.admit t c
  source : ∀ s, v.stages.reflect s = w.stages.reflect s
  advance : ∀ s t, v.stages.advance s t = true ↔ w.stages.advance s t = true
  lift : ∀ s t, v.liftLevel s t = true ↔ w.liftLevel s t = true
  forms : ∀ n, v.formCode n = true ↔ w.formCode n = true
  positive : ∀ x, v.positive x = w.positive x
  negative : ∀ x, v.negative x = w.negative x
  product : ∀ x y, same (v.multiply x y) (w.multiply x y)
  squared : ∀ x, sameScalar (v.squared x) (w.squared x)
  velocity : ∀ ω q, ω.num.w = 0 → same (v.velocity ω q) (w.velocity ω q)
  tower : ∀ n x y, v.tower n x y = w.tower n x y

variable {v w : Verifier.{u}}

theorem agreement (a : Checked v) (b : Checked w) : Agreement v w where
  structural := N.agreeOnAll a.rules b.rules
  evidence := Chu.agreement a.evidence b.evidence
  proofs t c := (Stages.agreement a.stage t c).trans (Stages.agreement b.stage t c).symm
  admission := Stages.equivalent a.stage b.stage
  source s := (a.stage.source s).trans (b.stage.source s).symm
  advance s t := (a.stage.clock s t).trans (b.stage.clock s t).symm
  lift s t := (a.levels s t).trans (b.levels s t).symm
  forms n := (a.codes n).trans (b.codes n).symm
  positive x := (a.pos x).trans (b.pos x).symm
  negative x := (a.neg x).trans (b.neg x).symm
  product x y := equivalence.trans (a.hamilton x y) (equivalence.symm (b.hamilton x y))
  squared x := scalarTrans (a.norm x) (scalarEquivalence.symm (b.norm x))
  velocity ω q pure := equivalence.trans (a.flow ω q pure) (equivalence.symm (b.flow ω q pure))
  tower n x y := (a.basis n x y).trans (b.basis n x y).symm

-- One edge has three independent readings. The gap in an N numeral, the
-- guarded duality of evidence and the admission of a certificate coincide.
theorem threeReadings (h : Checked v) (s t : Nat) (X : Chu.Object.{u}) :
    (v.stages.admit t (v.stages.reflect s) ↔ Edge s t) ∧
    (Nonempty (Chu.Iso (Chu.dual (Chu.later s t X)) (Chu.later s t (Chu.dual X))) ↔ Edge s t) :=
  ⟨certificateEdge h.stage s t, (guardedDuality h.stage s t X).trans (certificateEdge h.stage s t)⟩

theorem excludes (h : Checked v) (X) : v.positive X → v.negative X → False := by
  rw [h.pos, h.neg]
  exact Chu.exclusion X

theorem checkedAssoc (h : Checked v) (x y z) :
    same (v.multiply (v.multiply x y) z) (v.multiply x (v.multiply y z)) := by
  have l := equivalence.trans (h.hamilton (v.multiply x y) z)
    (timesCongr (h.hamilton x y) (equivalence.refl z))
  have r := equivalence.trans (h.hamilton x (v.multiply y z))
    (timesCongr (equivalence.refl x) (h.hamilton y z))
  rw [assoc] at l
  exact equivalence.trans l (equivalence.symm r)

theorem checkedNorm (h : Checked v) (q : Hurwitz) :
    ∃ n, sameScalar (v.squared (value q)) (nat n) ∧ (0 < n →
      ∃ ps, Arithmetic.AllPrime ps ∧ Arithmetic.product ps = n) := by
  obtain ⟨n,e⟩ := hurwitzNorm q
  exact ⟨n, scalarTrans (h.norm _) e, Arithmetic.synthesis.existence n⟩

theorem checkedTower (h : Checked v) (n) :
    (Tower.Assoc (v.tower n) ∧ ¬ Tower.Comm (v.tower n)) ↔ n = 2 := by
  have a : Tower.Assoc (v.tower n) ↔ Tower.Assoc (Tower.product n) := by
    constructor <;> intro law x y z
    · have e := law x y z
      rw [h.basis,h.basis,h.basis,h.basis] at e
      exact e
    · rw [h.basis,h.basis,h.basis,h.basis]
      exact law x y z
  have b : Tower.Comm (v.tower n) ↔ Tower.Comm (Tower.product n) := by
    constructor <;> intro law x y
    · have e := law x y
      rw [h.basis,h.basis] at e
      exact e
    · rw [h.basis,h.basis]
      exact law x y
  exact (and_congr a (not_congr b)).trans (Tower.unique n)

structure Consequences (v : Verifier.{u}) : Prop where
  stages : Stages.Consequences v.stages
  edge : ∀ s t, v.stages.admit t (v.stages.reflect s) ↔ Edge s t
  successor : ∀ s c, (v.stages.admit (s+1) c ∧ ¬ v.stages.admit s c) ↔ c = v.stages.reflect s
  strictLift : ∀ s, v.liftLevel s s ≠ true
  six : v.formCode 5 = true ∧ v.formCode 6 ≠ true
  exclusion : ∀ X, v.positive X → v.negative X → False
  separation : Chu.Separation v.chu
  guarded : ∀ s t (X : Chu.Object.{u}),
    Nonempty (Chu.Iso (Chu.dual (Chu.later s t X)) (Chu.later s t (Chu.dual X))) ↔ Edge s t
  actions : ∀ r x, v.functors.evolution (v.functors.superposition r x) =
    v.functors.superposition r (v.functors.evolution x)
  noLoop : ∀ x, v.functors.evolution x ≠ x
  associative : ∀ x y z, same (v.multiply (v.multiply x y) z) (v.multiply x (v.multiply y z))
  integerNorm : ∀ q, ∃ n, sameScalar (v.squared (value q)) (nat n) ∧
    (0 < n → ∃ ps, Arithmetic.AllPrime ps ∧ Arithmetic.product ps = n)
  dimension : ∀ n, (Tower.Assoc (v.tower n) ∧ ¬ Tower.Comm (v.tower n)) ↔ n = 2

theorem consequences (h : Checked v) : Consequences v where
  stages := Stages.consequences h.stage
  edge := certificateEdge h.stage
  successor := oneNewClaim h.stage
  strictLift := fun s e => Nat.lt_irrefl _ ((h.levels s s).mp e)
  six := ⟨(h.codes 5).mpr (Nat.lt_succ_self _), fun e => Nat.lt_irrefl _ ((h.codes 6).mp e)⟩
  exclusion := excludes h
  separation := Chu.separation h.evidence
  guarded s t X := (threeReadings h s t X).2
  actions := by
    intro r x
    rw [h.rules.evolution, h.rules.superposition, h.rules.superposition, h.rules.evolution]
    exact actCommutes _ _
  noLoop := fun x e => noFixedPoint x ((h.rules.evolution x).symm.trans e)
  associative := checkedAssoc h
  integerNorm := checkedNorm h
  dimension := checkedTower h

end FTN

/-! ## A single advance separates the three algebraic thresholds

Here the numeral is a doubling index. A stage number and a dimension have
different meanings. They share the same successor and strict comparison.
-/
namespace FTN.Tower
open Hamilton (Scalar OrderedScalar Positive)
open N N.Source

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

theorem commutatorToAssociator (n : Nat) (x y : (level R n).V) :
    let s := level R n
    let e := right s (identityVec R n)
    let m := (double s).prod
    m (m (left s x) (left s y)) e = m (left s x) (m (left s y) e) ↔
      s.prod x y = s.prod y x := by
  dsimp only
  obtain ⟨l,r⟩ := turn (level R n) (identityVec R n) (fun x => (unitVec n x).1) x y
  rw [l, r]
  exact ⟨fun h => congrArg Prod.snd h, congrArg (right (level R n))⟩

-- Applying the same N mint at any origin slides all three indices by one.
theorem slide (n : Nat) :
    act m_lastLevels (numeral n) =
      Category.parallel (numeral (n+1)) (Category.parallel (numeral (n+2)) (numeral (n+3))) ∧
    τ (act m_lastLevels (numeral n)) = act m_firstFailures (numeral n) :=
  ⟨rfl, (actCommutes _ _).trans (congrArg (act m_lastLevels) (successor n))⟩

theorem crossing {P : Prop} {s t : Nat} (h : P ↔ t ≤ s) :
    ¬ P ↔ Edge s t :=
  (not_congr h).trans (Nat.not_le.trans (positiveGap s t).symm)

variable [OrderedScalar R]

structure Thresholds (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R]
    [Scalar R] [OrderedScalar R] : Prop where
  coordinates : Hamilton.Geometry R
  doubling : Laws R
  lastComm : ∀ n, Comm (level R n).prod ↔ n ≤ height m_commutesThrough
  lastAssoc : ∀ n, Assoc (level R n).prod ↔ n ≤ height m_associatesThrough
  lastNorm : ∀ n, Composition (level R n) ↔ n ≤ height m_normThrough
  losses : ∀ n,
    (¬ Comm (level R n).prod ↔ Edge (height m_commutesThrough) n) ∧
    (¬ Assoc (level R n).prod ↔ Edge (height m_associatesThrough) n) ∧
    (¬ Composition (level R n) ↔ Edge (height m_normThrough) n)
  orderToGrouping : ∀ n, Assoc (level R (n+1)).prod ↔ Comm (level R n).prod
  groupingToNorm : ∀ n, Composition (level R (n+1)) ↔ Assoc (level R n).prod
  decay : ∀ n γ ω q, real n ω = 0 → Positive γ → q ≠ (level R n).z →
    Positive (-rate n γ ω q)
  singledOut : ∀ n, Ceiling R n ↔ n = height m_associatesThrough
  variation : ∀ (γ : R) (ω q : Hamilton.Q R) (t : R), Hamilton.norm
      (Hamilton.add q (Hamilton.scale t (Hamilton.velocity γ ω q))) =
    Hamilton.norm q + (t * Hamilton.rate γ ω q + (t*t) * Hamilton.norm (Hamilton.velocity γ ω q))

theorem thresholds (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R]
    [Scalar R] [OrderedScalar R] : Thresholds R where
  coordinates := Hamilton.geometry
  doubling := synthesis R
  lastComm := commutativeLevels R
  lastAssoc := associativeLevels R
  lastNorm := compositionLevels R
  losses n := ⟨crossing (commutativeLevels R n), crossing (associativeLevels R n),
    crossing (compositionLevels R n)⟩
  orderToGrouping n := (associativeLevels R (n+1)).trans
    (Nat.succ_le_succ_iff.trans (commutativeLevels R n).symm)
  groupingToNorm n := (compositionLevels R (n+1)).trans
    (Nat.succ_le_succ_iff.trans (associativeLevels R n).symm)
  decay := contracts
  singledOut := ceiling R
  variation := Hamilton.energy

end FTN.Tower

/-! ## The N construction

The root combines the constructions defined in `N.Source`. The equations
check witnesses against independently defined operations. The open laws
range over arbitrary inputs even though the file itself is finite.
-/
namespace FTN
open N N.Category N.Source

structure Construction (root : Category) : Prop where
  assembled : root = parallel m_structure (parallel m_logical
    (parallel m_staged (parallel m_arithmetic m_algebra)))
  forms : m_structure = parallel m_forms (parallel m_symmetries (parallel m_before m_after))
  heads : m_forms = parallel (parallel construct refute)
    (parallel (parallel (pile construct) (tick construct))
              (parallel (parallel construct construct) (sequence construct construct)))
  symmetry : m_symmetries = parallel (parallel m_liftDual m_dualLift)
    (parallel (parallel m_stepDual m_dualStep) (parallel m_copyNext m_evolvedCopy))
  unary : ∀ x, act m_I x = x ∧ act m_no x = dual x ∧
    act m_step x = tick x ∧ act m_lift x = pile x
  binary : ∀ x, act m_copy x = parallel x x ∧ act m_roundTrip x = x ∧
    act m_storedIdentity x = x ∧ act (τ m_I) x ≠ act (τ m_storedIdentity) x
  observation : m_before = parallel construct construct ∧ m_after = parallel (numeral 1) (numeral 2)
  order : Chains.value Chains.A Chains.B m_tickLift (.next (.up .yes)) = ⟨1,2,2,-4⟩ ∧
    Chains.value Chains.A Chains.B m_evolveLift (.up (.next .yes)) = ⟨1,2,2,4⟩
  grouping : m_groupLeft = construct ∧ m_groupRight = refute
  logic : m_logical = parallel m_polarity (parallel m_frontier m_evolution)
  branches : m_polarity = parallel (parallel (sequence refute refute)
    (parallel (pile refute) (tick refute))) (parallel (parallel construct construct)
    (parallel refute refute))
  boolean : ∀ x y, act (Geometry.leaf x) (Geometry.leaf y) = Geometry.leaf (x == y)
  twoRows : m_frontier = parallel (parallel m_bits (dual m_bits)) (parallel refute refute) ∧
    m_bits = parallel construct refute ∧ m_fixedPoints = parallel refute refute
  diagonal : m_evolution = parallel (parallel m_rowP m_rowQ) m_byInput ∧
    dual m_p = m_p ∧ m_byPolarity = m_rowP ∧ m_byEvolution = m_byInput ∧
    m_byEvolution ≠ m_rowP ∧ m_byEvolution ≠ m_rowQ
  stages : m_staged = parallel m_stageOrder (parallel m_reflections
    (parallel (parallel m_hotel m_roomPair) m_seals))
  endpoints : m_stageOrder = m_viaT ∧ m_reflections = parallel (parallel «m_s₀» m_t)
    (parallel m_nextCertificate (parallel m_movedInput m_thenCertificate))
  certificates : m_seals = parallel (parallel (numeral 8) (numeral 9))
                           (parallel (numeral 9) (numeral 10))
  next : ∀ s, act m_firstEdge (numeral s) = parallel (numeral s) (numeral (s+1)) ∧
    τ (act m_firstEdge (numeral s)) = act m_firstEdge (numeral (s+1))
  hotel : m_hotel = parallel construct (tick construct) ∧
    m_newGuest = numeral (Stages.hotel.f (.inl ())) ∧
    ∀ s, act m_oldGuest (numeral s) = numeral (Stages.hotel.f (.inr s))
  product : m_arithmetic = parallel (parallel (numeral (2*3)) (numeral (3*2)))
      (parallel (numeral (2+2*3)) (numeral (2+3*2))) ∧
    ∀ x, act m_timesSix x = parallel (act (numeral 6) x) (act (numeral 6) x)
  algebra : m_algebra = parallel (parallel (parallel m_hamiltonSigns m_orderMatters)
    (parallel m_hurwitz m_towerDefects)) (parallel m_lastLevels m_firstFailures)
  thresholds : m_lastLevels = parallel (numeral 1) (parallel (numeral 2) (numeral 3)) ∧
    m_firstFailures = m_laterLevels ∧ m_firstFailures =
      parallel (numeral 2) (parallel (numeral 3) (numeral 4))
  slide : ∀ n, τ (act m_lastLevels (numeral n)) = act m_firstFailures (numeral n)
  signs : m_hamiltonSigns = Geometry.four
    (fun a b => Geometry.four (fun c d => Geometry.leaf (!(Geometry.twist a b c d)))) ∧
    m_orderMatters = parallel (Geometry.encode (Tower.product 2 Tower.i Tower.j))
                             (Geometry.encode (Tower.product 2 Tower.j Tower.i))
  hurwitz : m_hurwitz = parallel (parallel m_onePlusI m_onePlusJ)
    (parallel (parallel m_factorsIJ m_factorsJI) (parallel m_normProduct (parallel m_normIJ m_normJI))) ∧
    m_onePlusI = parallel (Geometry.encode (Geometry.unit false false)) (Geometry.encode Tower.i) ∧
    m_onePlusJ = parallel (Geometry.encode (Geometry.unit false false)) (Geometry.encode Tower.j) ∧
    Geometry.represents m_factorsIJ (Hamilton.mul Hamilton.oneI Hamilton.oneJ) ∧
    Geometry.represents m_factorsJI (Hamilton.mul Hamilton.oneJ Hamilton.oneI) ∧
    m_normProduct = numeral 4 ∧ m_normIJ = numeral 4 ∧ m_normJI = numeral 4
  tower : m_towerDefects = parallel (parallel m_octLeft m_octRight)
      (parallel (parallel (tick m_octLeft) (tick m_octRight)) (parallel m_bits (dual m_bits))) ∧
    m_octLeft = pile (Geometry.encode (Tower.product 2 Tower.i Tower.j)) ∧
    m_octRight = pile (Geometry.encode (Tower.product 2 Tower.j Tower.i)) ∧
    m_octLeft ≠ m_octRight

theorem construction : Construction m_FTN where
  assembled := rfl
  forms := rfl
  heads := rfl
  symmetry := rfl
  unary x := ⟨rfl, rfl, rfl, rfl⟩
  binary x := ⟨rfl, involution x, rfl, distinguish x⟩
  observation := ⟨rfl, rfl⟩
  order := Chains.tickOrder
  grouping := ⟨rfl, rfl⟩
  logic := rfl
  branches := rfl
  boolean := booleanReading
  twoRows := ⟨rfl, rfl, rfl⟩
  diagonal := ⟨rfl, diagonalExample⟩
  stages := rfl
  endpoints := ⟨rfl, rfl⟩
  certificates := rfl
  next s := ⟨(tickReading s).1, (tickReading s).2.1⟩
  hotel := ⟨rfl, rfl, fun s => (tickReading s).2.2.1⟩
  product := ⟨rfl, fun _ => rfl⟩
  algebra := rfl
  thresholds := ⟨rfl, rfl, rfl⟩
  slide n := (Tower.slide n).2
  signs := Geometry.table
  hurwitz := by
    obtain ⟨i,j,ij,ji,x,y,z⟩ := Geometry.factors
    exact ⟨rfl,i,j,ij,ji,x,y,z⟩
  tower := ⟨rfl, rfl, rfl, Geometry.oct.2⟩

end FTN

/-! ## Evidence for each structural form

The six heads and the six operations on polarized evidence have separate
types. Each code decodes to a head with its actual operands. The left
inverse establishes injectivity and the right inverse establishes coverage.
-/
namespace FTN
open N N.Category N.Source

def encode : Form → Nat
  | .construct => 0
  | .refute => 1
  | .pile => 2
  | .tick => 3
  | .parallel => 4
  | .sequence => 5

def head : Category → Form
  | construct => .construct
  | refute => .refute
  | pile _ => .pile
  | tick _ => .tick
  | parallel _ _ => .parallel
  | sequence _ _ => .sequence

def sample : Form → Category
  | .construct => m_I
  | .refute => m_no
  | .pile => m_lift
  | .tick => m_step
  | .parallel => m_copy
  | .sequence => m_storedIdentity

def decode : Nat → Option Form
  | 0 => some .construct
  | 1 => some .refute
  | 2 => some .pile
  | 3 => some .tick
  | 4 => some .parallel
  | 5 => some .sequence
  | _ => none

theorem readHead (f : Form) : head (sample f) = f ∧ decode (encode f) = some f := by
  cases f <;> exact ⟨rfl, rfl⟩

theorem decoded (n : Nat) : n < 6 ↔ ∃ f, encode f = n := by
  constructor
  · intro h
    match n with
    | 0 => exact ⟨.construct,rfl⟩
    | 1 => exact ⟨.refute,rfl⟩
    | 2 => exact ⟨.pile,rfl⟩
    | 3 => exact ⟨.tick,rfl⟩
    | 4 => exact ⟨.parallel,rfl⟩
    | 5 => exact ⟨.sequence,rfl⟩
    | n + 6 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 6 n) h)
  · rintro ⟨f,rfl⟩
    cases f <;> decide

def Operands : Form → Type
  | .construct | .refute => Unit
  | .pile | .tick => Category
  | .parallel | .sequence => Category × Category

def assemble : (f : Form) → Operands f → Category
  | .construct, _ => construct
  | .refute, _ => refute
  | .pile, x => pile x
  | .tick, x => tick x
  | .parallel, (x,y) => parallel x y
  | .sequence, (x,y) => sequence x y

def operands : (x : Category) → Operands (head x)
  | construct | refute => ()
  | pile x | tick x => x
  | parallel x y | sequence x y => (x,y)

theorem reconstruct (x : Category) : assemble (head x) (operands x) = x := by cases x <;> rfl

theorem codeEvidence {v : Verifier.{u}} (h : Checked v) (n) :
    v.formCode n = true ↔ ∃ x, encode (head x) = n ∧ assemble (head x) (operands x) = x := by
  refine ((h.codes n).trans (decoded n)).trans ⟨?_, ?_⟩
  · rintro ⟨f,rfl⟩
    exact ⟨sample f, congrArg encode (readHead f).1, reconstruct _⟩
  · rintro ⟨x,e,_⟩
    exact ⟨head x,e⟩

def liftPositive {X : Chu.Object.{u}} (x : X.Pos) : (Chu.lift X).Pos := (X.Pos,x)
def liftNegative {X : Chu.Object.{u}} (r : X.Neg) : (Chu.lift X).Neg := (X.Neg,r)

-- The original guards can also be tested against a bad candidate. In
-- particular a static flow fails already at ω = 0 and q = 1.
namespace Checks
open Hamilton.Exact
variable {v : Verifier.{u}}

def unit : H := value (.integral (Hamilton.scalar 1))
def zero : H := value (.integral (Hamilton.scalar 0))

theorem rejectsStationary (h : Checked v) : ¬ same (v.velocity zero unit) zero := by
  intro stop
  have e := equivalence.trans (equivalence.symm (h.flow zero unit rfl)) stop
  have : Int.negSucc 0 = Int.ofNat 0 := congrArg Hamilton.Q.w e
  cases this

theorem rejectsOctAssoc (h : Checked v) : ¬ Tower.Assoc (v.tower 3) := by
  intro a
  have back : Tower.Assoc (Tower.product 3) := by
    intro x y z
    have e := a x y z
    rw [h.basis,h.basis,h.basis,h.basis] at e
    exact e
  exact Tower.exclude Tower.octonion back

theorem ordered (h : Checked v) :
    let a := value (.integral Hamilton.oneI)
    let b := value (.integral Hamilton.oneJ)
    let c := value (.integral Hamilton.oneIJK)
    Arithmetic.Prime 2 ∧ sameScalar (v.squared a) (nat 2) ∧
      sameScalar (v.squared b) (nat 2) ∧ same (v.multiply a b) c ∧ ¬ same (v.multiply b a) c := by
  obtain ⟨hx,hy,xy,yx,_⟩ := orderedFactors
  exact ⟨primeTwo, scalarTrans (h.norm _) hx, scalarTrans (h.norm _) hy,
    equivalence.trans (h.hamilton _ _) xy,
    fun e => yx (equivalence.trans (equivalence.symm (h.hamilton _ _)) e)⟩

theorem positiveNorm (h : Checked v) (q : Hurwitz) (n : Nat)
    (candidate : sameScalar (v.squared (value q)) (nat n)) (pos : 0 < n) :
    ∃ ps, Arithmetic.AllPrime ps ∧ Arithmetic.product ps = n ∧
      HasNorm (value q) (Arithmetic.product ps) := by
  have norm := scalarTrans (scalarEquivalence.symm (h.norm _)) candidate
  obtain ⟨ps, hp, e⟩ := factorNorm (q := q) norm pos
  exact ⟨ps, hp, normUnique (equivalence.refl _) e norm, e⟩

theorem rejectsZeroDivisors (h : Checked v) (a b : H)
    (e : same (v.multiply a b) zero) : a.num = Hamilton.scalar 0 ∨ b.num = Hamilton.scalar 0 := by
  have z := equivalence.trans (equivalence.symm (h.hamilton a b)) e
  have scaled : ∀ x : Hamilton.Q Int, Hamilton.scale 1 x = x :=
    fun x => Hamilton.Q.eq (Hamilton.Scalar.one_mul _) (Hamilton.Scalar.one_mul _)
      (Hamilton.Scalar.one_mul _) (Hamilton.Scalar.one_mul _)
  apply rationalDomain
  exact (scaled _).symm.trans (z.trans (Hamilton.Q.eq (Hamilton.mul_zero _) (Hamilton.mul_zero _)
    (Hamilton.mul_zero _) (Hamilton.mul_zero _)))

end Checks
end FTN

/-! ## Synthesis

There are two quantifiers to keep separate. We exhibit one checked verifier
and derive the consequences for every checked verifier. Certification at a
later stage concerns its source's judgments. Lean verifies this construction
from outside. This is a relative theorem about the displayed claim language,
with no rule admitting arbitrary propositions about Lean itself.
-/
namespace FTN
open N N.Source Hamilton.Exact

structure Verified (v : Verifier.{u}) : Prop where
  model : Consequences v
  evidence : ∀ n, v.formCode n = true ↔
    ∃ x, encode (head x) = n ∧ assemble (head x) (operands x) = x
  ordered :
    let a := value (.integral Hamilton.oneI)
    let b := value (.integral Hamilton.oneJ)
    let c := value (.integral Hamilton.oneIJK)
    Arithmetic.Prime 2 ∧ sameScalar (v.squared a) (nat 2) ∧
      sameScalar (v.squared b) (nat 2) ∧ same (v.multiply a b) c ∧ ¬ same (v.multiply b a) c
  factors : ∀ q n, sameScalar (v.squared (value q)) (nat n) → 0 < n →
    ∃ ps, Arithmetic.AllPrime ps ∧ Arithmetic.product ps = n ∧
      HasNorm (value q) (Arithmetic.product ps)
  domain : ∀ a b, same (v.multiply a b) Checks.zero →
    a.num = Hamilton.scalar 0 ∨ b.num = Hamilton.scalar 0
  motion : ¬ same (v.velocity Checks.zero Checks.unit) Checks.zero
  octonions : ¬ Tower.Assoc (v.tower 3)
  seals : v.stages.admit (height m_provedAt) (v.stages.reflect (height m_checkedAt)) ∧
    v.stages.admit (height m_reflectedAt) (v.stages.reflect (height m_provedAt))

theorem verified {v : Verifier.{u}} (h : Checked v) : Verified v :=
  ⟨consequences h, codeEvidence h, Checks.ordered h, Checks.positiveNorm h,
   Checks.rejectsZeroDivisors h, Checks.rejectsStationary h, Checks.rejectsOctAssoc h,
   (Stages.allLater h.stage _ _).mpr (Nat.lt_succ_self 8),
   (Stages.allLater h.stage _ _).mpr (Nat.lt_succ_self 9)⟩

structure Fundamental (root : Category) : Prop where
  source : Construction root
  realization : ∃ v : Verifier.{u}, Checked v ∧ Verified v
  general : ∀ v : Verifier.{u}, Checked v → Verified v
  agreement : ∀ v w : Verifier.{u}, Checked v → Checked w → Agreement v w
  forms : ∀ use, (∀ x, Built use x) ↔ Complete use
  symbols : ∀ u, Spans u ↔ Sufficient u
  decomposition : ∀ u, UniqueDecomposition u ↔ (∀ k, u (.form k) = true) ∧
    u .polarity = false ∧ u .evolution = false ∧ u .superposition = false
  distribution : ∀ s, Distributes s ↔ s = .polarity ∨ s = .evolution ∨ s = .superposition
  chains : Chains.Reading
  actions : ∀ F : Category → Category, (∃ r, ∀ x, act r x = F x) ↔
    ∀ x, act (F .construct) x = F x
  externalEvolution : ¬ ∃ r, ∀ x, act r x = τ x
  polarity : ∀ x, dual (dual x) = x
  evolution : ∀ x, height (τ x) = (height x).succ
  symmetric : ∀ x, τ (dual x) = dual (τ x)
  interaction : ∀ r x, τ (act r x) = act r (τ x)
  strict : ∀ r x, act (τ r) x ≠ act r x
  observe : ∀ r s, sameAction r s ↔ act r .construct = act s .construct
  distinct : ¬ (∀ r s, sameAction r s → sameAction (τ r) (τ s))
  stage : ∀ x a b, advance (b+a+1) x ≠ x
  boolean : ∀ {A : Type u} (f : A → A → Bool), ¬ Covers f
  escape : ∀ {A : Type u} (f : A → A → Category), ¬ Covers f
  diagonal : ∀ d, ¬ (∀ x, act d x = act x (τ x))
  polar : Chu.Laws.{u}
  arithmetic : Arithmetic.Laws
  collapse : ∀ check : Nat → Bool, (¬ ¬ ∀ n : Nat, check n = true) → ∀ n, check n = true
  finite : ∀ n, ¬ Nonempty (Stages.Iso (Unit ⊕ Stages.Rooms n) (Stages.Rooms n))
  infinite : Nonempty (Stages.Iso (Unit ⊕ Nat) Nat)
  geometry : ∀ (R : Type) [Zero R] [One R] [Add R] [Mul R] [Neg R]
    [Hamilton.Scalar R] [Hamilton.OrderedScalar R], Tower.Thresholds R
  instanceInt : Tower.Thresholds Int
  hurwitz : Hamilton.Exact.Factors
  rationalProduct : ∀ a b, squareNorm (times a b) = product (squareNorm a) (squareNorm b)
  soundButUnguarded : (∀ t c, Stages.early t c → Stages.Truth Stages.early c) ∧
    (∀ s, Stages.unguarded.admit s (Stages.unguarded.reflect s)) ∧ ¬ Stages.Checked Stages.unguarded

theorem ftn : Fundamental.{u} m_FTN where
  source := construction
  realization := ⟨reference, reference_checked, verified reference_checked⟩
  general _ := verified
  agreement _ _ := FTN.agreement
  forms := basis
  symbols := uniformBasis
  decomposition := structuralBasis
  distribution := exactlyFunctors
  chains := Chains.reading
  actions := actionCriterion
  externalEvolution := evolutionOutside
  polarity := involution
  evolution := progress
  symmetric := dualCommutes
  interaction := actCommutes
  strict := observedProgress
  observe := oneObservation
  distinct := evolutionSeparates
  stage := noReturn
  boolean := Stages.escape
  escape := notPointSurjective
  diagonal := noDiagonalMint
  polar := Chu.laws
  arithmetic := Arithmetic.synthesis
  collapse := Stages.collapse
  finite n := fun h => h.elim (Stages.finite_no_hotel n)
  infinite := ⟨Stages.hotel⟩
  geometry R := Tower.thresholds R
  instanceInt := Tower.thresholds Int
  hurwitz := Hamilton.Exact.factors
  rationalProduct := composition
  soundButUnguarded := ⟨Stages.earlySound, Stages.earlySelf, Stages.rejectUnguarded⟩

end FTN

/-! ## From order of interaction to a transverse plane

In d4e7889:world_model/lib/photon.n, lines 68–79, the first transverse
direction is half the commutator of a pure direction with a pure vector.
Here the two products arise by reading a root tick and leaf evolution of
the same N chain. Their difference belongs to the quaternion interpretation.
It uses no additional operation in the N source.
-/
namespace ToN.Motion
open N N.Category N.Source FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def cross (p q : Q R) : Q R :=
  ⟨0, p.y*q.z + -(p.z*q.y), p.z*q.x + -(p.x*q.z), p.x*q.y + -(p.y*q.x)⟩

theorem component (a b x y : R) :
    ((a+b)+(x + -y)) + -((b+a)+(y + -x)) = two*(x + -y) := by
  rw [neg_add (b+a), interchange, add_comm b a, add_neg, zero_add, neg_add, neg_neg,
      add_comm (-y) x, two, add_mul, one_mul]

def delta (p q : Q R) := add (mul p q) (neg (mul q p))

theorem commuteDiff (p q : Q R) : delta p q = scale two (cross p q) := by
  apply Q.eq <;> dsimp only [delta, mul, neg, add, scale, cross]
  · rw [mul_comm q.w p.w, mul_comm q.x p.x, mul_comm q.y p.y, mul_comm q.z p.z, add_neg, mul_zero]
  · rw [mul_comm q.w p.x, mul_comm q.x p.w, mul_comm q.y p.z, mul_comm q.z p.y]
    exact component _ _ _ _
  · rw [interchange (p.w*q.y), interchange (q.w*p.y), mul_comm q.w p.y, mul_comm q.y p.w,
        mul_comm q.x p.z, mul_comm q.z p.x, add_comm (-(p.x*q.z)), add_comm (-(p.z*q.x))]
    exact component _ _ _ _
  · rw [mul_comm q.w p.z, mul_comm q.z p.w, mul_comm q.x p.y, mul_comm q.y p.x,
        add_comm (-(p.y*q.x)), add_comm (-(p.x*q.y)), interchange (p.w*q.z), interchange (p.z*q.w)]
    exact component _ _ _ _

theorem transverse (a b : Q Int) {c : Category} (h : Chain c) :
    add (value a b (tick c) h.next) (neg (value a b (τ c) h.evolve)) =
    scale 2 (cross b (value a b c h)) := by
  rw [valueTick a b h, valueEvolve a b h]
  exact commuteDiff _ _

-- The faithful chain representation has B = 1 + 2j. The scalar
-- disappears in the difference. Only the i,k plane remains.
theorem specializeB (q : Q Int) :
    delta B q = ⟨0, 4*q.z, 0, -(4*q.x)⟩ := by
  rw [commuteDiff]
  apply Q.eq <;> dsimp only [B, cross, scale]
  · rw [mul_zero]
  · rw [zero_mul,neg_zero, add_zero, ← mul_assoc]; rfl
  · rw [zero_mul,zero_mul,neg_zero,zero_add,mul_zero]
  · rw [zero_mul, zero_add, mul_neg, ← mul_assoc]; rfl

theorem twice (q : Q Int) :
    delta B (delta B q) = scale (-16) ⟨0,q.x,0,q.z⟩ := by
  rw [specializeB, specializeB]
  apply Q.eq <;> dsimp only [scale]
  · rw [mul_zero]
  · rw [mul_neg, ← mul_assoc, neg_mul]; rfl
  · rw [mul_zero]
  · rw [← mul_assoc, neg_mul]; rfl

-- These two N inputs already give independent directions in that plane.
theorem twoInputs :
    delta B (value A B m_lift (.up .yes)) = ⟨0,0,0,-8⟩ ∧
    delta B (value A B m_evolveLift (Chain.up .yes).evolve) = ⟨0,16,0,-8⟩ :=
  ⟨rfl,rfl⟩

-- Look directly at the two N trees, without referring to coordinates.
def TicksOnly : Category → Prop
  | construct | refute => True
  | tick x => TicksOnly x
  | pile _ | parallel _ _ | sequence _ _ => False

theorem coincide (x) : tick x = τ x ↔ TicksOnly x := by
  induction x with
  | construct | refute => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | tick x h => exact ⟨fun e => h.mp (tick.inj e),fun t => congrArg tick (h.mpr t)⟩
  | pile | parallel | sequence => exact ⟨fun e => Category.noConfusion e,False.elim⟩

theorem zeroDifference (p q : Q R) : add p (neg q) = scalar 0 ↔ p = q := by
  have diff (a b : R) (h : a + -b = 0) : a = b :=
    cancel (((add_comm _ _).trans h).trans (neg_add_self b).symm)
  constructor
  · intro e
    exact Q.eq (diff _ _ (congrArg Q.w e)) (diff _ _ (congrArg Q.x e))
      (diff _ _ (congrArg Q.y e)) (diff _ _ (congrArg Q.z e))
  · rintro rfl
    apply Q.eq <;> exact add_neg _

-- Every faithful reading into integer quaternions detects exactly the
-- same distinction, even when a different pair of letters is chosen.
def Faithful (a b : Q Int) :=
  ∀ {x y} (hx : Chain x) (hy : Chain y), value a b x hx = value a b y hy → x = y

theorem detects {a b} (inj : Faithful a b) {x} (h : Chain x) :
    delta b (value a b x h) = scalar 0 ↔ TicksOnly x := by
  unfold delta
  refine (zeroDifference _ _).trans (Iff.trans ?_ (coincide x))
  rw [← valueTick a b h, ← valueEvolve a b h]
  constructor
  · exact inj h.next h.evolve
  · intro e
    have congruent {u v} (p : Chain u) (q : Chain v) (eq : u = v) :
        value a b u p = value a b v q := by cases eq; rfl
    exact congruent h.next h.evolve e

-- The branch laws and indivisibility identify the step, independently of
-- the reading. Its difference from a root tick recovers a geometric test.
theorem rootAndLeaf {g} (forward : Forward g) (atom : Indivisible g)
    {a b} (inj : Faithful a b) {x} (h : Chain x) :
    ∃ k : Chain (g x),
      add (value a b (tick x) h.next) (neg (value a b (g x) k)) =
        scale 2 (cross b (value a b x h)) ∧
      (scale 2 (cross b (value a b x h)) = scalar 0 ↔ TicksOnly x) := by
  rw [(fundamentalEvolution forward.1).mp ⟨forward.2,atom⟩ x]
  exact ⟨h.evolve,transverse a b h, (commuteDiff b _ ▸ detects inj h :
    scale 2 (cross b (value a b x h)) = scalar 0 ↔ TicksOnly x)⟩

end ToN.Motion

/-! ### Exchanging the two ends of a signed chain

Reverse the unary constructors, keeping the sign. This operation on trees
is independent of any choice of coordinates or serialization.
-/
namespace FTN.Chains
open N N.Category FTN.Hamilton FTN.Hamilton.Scalar

def reflect : (x : Category) → Chain x → { y // Chain y }
  | construct, _ => ⟨construct, .yes⟩
  | refute, _ => ⟨refute, .no⟩
  | pile x, h =>
    let y := reflect x (by cases h; assumption)
    ⟨act y.val (pile construct), y.property.apply (.up .yes)⟩
  | tick x, h =>
    let y := reflect x (by cases h; assumption)
    ⟨act y.val (tick construct), y.property.apply (.next .yes)⟩
  | parallel _ _, h => nomatch h
  | sequence _ _, h => nomatch h

variable {x y : Category}

-- The mirror fixes 1, i and j, and reverses k.
def mirror {R : Type} [Neg R] (p : Q R) : Q R := ⟨p.w,p.x,p.y,-p.z⟩

theorem mirrorProduct {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]
    (p q : Q R) :
    mirror (mul p q) = mul (mirror q) (mirror p) := by
  apply Q.eq
  all_goals
    conv => lhs; simp only [mirror, mul, neg_add, neg_neg, add_assoc, add_left_comm, add_comm, mul_comm]
    conv => rhs; simp only [mirror, mul, mul_neg, neg_neg, add_assoc, add_left_comm, add_comm, mul_comm]

theorem mirrorValue (h : Chain x) :
    value A B (reflect x h).val (reflect x h).property = mirror (value A B x h) := by
  induction h with
  | yes | no => rfl
  | @up x h ih =>
    exact (valueAct A B (reflect x h).property (Chain.up .yes)).trans
      ((congrArg (fun q => mul q A) ih).trans (mirrorProduct A _).symm)
  | @next x h ih =>
    exact (valueAct A B (reflect x h).property (Chain.next .yes)).trans
      ((congrArg (fun q => mul q B) ih).trans (mirrorProduct B _).symm)

theorem reflectTwice (h : Chain x) :
    (reflect (reflect x h).val (reflect x h).property).val = x := by
  apply faithful _ h
  rw [mirrorValue,mirrorValue]
  exact Q.eq rfl rfl rfl (neg_neg _)

theorem reflectProduct (h : Chain x) (g : Chain y) :
    (reflect (act x y) (h.apply g)).val = act (reflect y g).val (reflect x h).val := by
  apply faithful _ ((reflect y g).property.apply (reflect x h).property)
  rw [mirrorValue, valueAct A B h g,
    valueAct A B (reflect y g).property (reflect x h).property,
    mirrorValue g,mirrorValue h,mirrorProduct]

theorem reflectStep (h : Chain x) :
    (reflect (tick x) h.next).val = τ (reflect x h).val ∧
    (reflect (τ x) h.evolve).val = tick (reflect x h).val := by
  constructor
  · apply faithful _ (reflect x h).property.evolve
    rw [mirrorValue,valueTick A B h,valueEvolve A B (reflect x h).property,mirrorValue h,mirrorProduct]
    rfl
  · apply faithful _ (reflect x h).property.next
    rw [mirrorValue,valueEvolve A B h,valueTick A B (reflect x h).property,mirrorValue h,mirrorProduct]
    rfl

end FTN.Chains


/-! ### The mirror plane is forced by the two letters

Take the actual difference of the two orders as the normal. The reflection
law below clears the squared length of that normal, so it needs no division.
-/
namespace ToN.Motion
open N N.Category FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar

private theorem rightRadial (a b : Q Int) : dot (mul a b) a = norm a * b.w := by
  have h := product_conj (conj a)
  rw [conj_conj] at h
  have e : norm (conj a) = norm a := by
    conv => lhs; simp only [norm,dot,conj,mul_neg,neg_mul,neg_neg]
    rfl
  rw [adjoint,h,e,symmetric,dot_conj]
  exact congrArg Q.w (scalar_left (norm a) (conj b))

theorem normal (a b : Q Int) :
    (delta a b).w = 0 ∧ dot (delta a b) a = 0 ∧ dot (delta a b) b = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [commuteDiff]; exact mul_zero _
  · rw [delta,← sign,dot_add,dot_scale,neg_mul,one_mul,radial,rightRadial,add_neg]
  · rw [delta,← sign,dot_add,dot_scale,neg_mul,one_mul,radial,rightRadial,add_neg]

private theorem transposeNormal (n p : Q Int) (pure : n.w = 0) :
    mul n (conj p) = add (mul p n) (scalar (two * dot n p)) := by
  have pol : add (mul n (conj p)) (mul p (conj n)) = scalar (two * dot n p) := by
    have r := reverse n (conj p)
    rw [conj_conj] at r
    rw [← r,dot_conj]
    unfold add scalar conj two
    dsimp only
    rw [add_neg,add_neg,add_neg,add_mul,one_mul]
  have hn : conj n = neg n := Q.eq (by rw [conj,neg]; dsimp; rw [pure,neg_zero]) rfl rfl rfl
  rw [hn,carrySign] at pol
  have sub (a b : Int) : b + (a + -b) = a := by
    rw [add_left_comm,add_neg,add_zero]
  rw [← pol]
  exact Q.eq (sub _ _).symm (sub _ _).symm (sub _ _).symm (sub _ _).symm

theorem reflectedProduct (a b : Q Int) {x} (h : Chain x) :
    mul (delta a b) (conj (value a b x h)) =
    mul (value a b (reflect x h).val (reflect x h).property) (delta a b) := by
  obtain ⟨p,u,v⟩ := normal a b
  have step (q : Q Int) (d : dot (delta a b) q = 0) :
      mul (delta a b) (conj q) = mul q (delta a b) := by
    rw [transposeNormal _ _ p,d,mul_zero]
    exact Q.eq (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  induction h with
  | yes => exact (right_scalar _ 1).trans (scalar_left _ _).symm
  | no => exact (right_scalar _ (-1)).trans (scalar_left _ _).symm
  | @up x h ih =>
    let y := reflect x h
    change mul _ (conj (mul a (value a b x h))) =
      mul (value a b _ (y.property.apply (Chain.up .yes))) _
    rw [reverse,← associative,ih,associative,step a u,valueAct a b y.property (Chain.up .yes),associative]
    have unit : value a b (pile construct) (.up .yes) = a := by
      change mul a (scalar 1) = a
      rw [right_scalar]; exact Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
    rw [unit]
  | @next x h ih =>
    let y := reflect x h
    change mul _ (conj (mul b (value a b x h))) =
      mul (value a b _ (y.property.apply (Chain.next .yes))) _
    rw [reverse,← associative,ih,associative,step b v,valueAct a b y.property (Chain.next .yes),associative]
    have unit : value a b (tick construct) (.next .yes) = b := by
      change mul b (scalar 1) = b
      rw [right_scalar]; exact Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
    rw [unit]

theorem reflectionPlane (a b : Q Int) {x} (h : Chain x) :
    let n := delta a b
    let q := value a b x h
    let r := value a b (reflect x h).val (reflect x h).property
    scale (norm n) r = add (scale (norm n) q) (scale (-(two * dot n q)) n) := by
  let n := delta a b
  have pure : n.w = 0 := (normal a b).1
  have bar : conj n = neg n := Q.eq (by change n.w = -n.w; rw [pure, neg_zero]) rfl rfl rfl
  have e := congrArg (fun p => mul p (conj n)) (reflectedProduct a b h).symm
  change mul (mul _ n) (conj n) = mul (mul n _) (conj n) at e
  rw [transposeNormal _ _ pure,linear,associative,associative,product_conj,
      right_scalar,right_scalar,scalar_left,bar] at e
  have s (t : Int) : scale t (neg n) = scale (-t) n := by
    apply Q.eq <;> dsimp only [scale,neg] <;> rw [mul_neg,neg_mul]
  rw [s] at e
  exact e

-- Faithfulness rules out a vanishing normal. In every such reading,
-- exactly the chains unchanged by reversal live in the mirror plane.
theorem faithfulNormal {a b : Q Int} (inj : Faithful a b) :
    delta a b ≠ scalar 0 := by
  intro e
  have step : ∀ p : Q Int, mul p (scalar 1) = p := by
    intro p
    rw [right_scalar]; exact Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  have eq : value a b (pile (tick construct)) (.up (.next .yes)) =
      value a b (tick (pile construct)) (.next (.up .yes)) := by
    change mul a (mul b (scalar 1)) = mul b (mul a (scalar 1))
    rw [step,step]
    exact (zeroDifference _ _).mp e
  exact Category.noConfusion (inj (.up (.next .yes)) (.next (.up .yes)) eq)

theorem fixedPlane {a b : Q Int} (inj : Faithful a b) {x} (h : Chain x) :
    (reflect x h).val = x ↔ dot (delta a b) (value a b x h) = 0 := by
  let n := delta a b
  let q := value a b x h
  let r := value a b _ (reflect x h).property
  have e : mul r n = add (mul q n) (scalar (two * dot n q)) :=
    (reflectedProduct a b h).symm.trans (transposeNormal n q (normal a b).1)
  have nz : n ≠ scalar 0 := faithfulNormal inj
  constructor
  · intro fixed
    have same : r = q := by
      have c {u v} (d : Chain u) (f : Chain v) (g : u = v) :
          value a b u d = value a b v f := by cases g; rfl
      exact c _ _ fixed
    rw [same] at e
    have t : 0 = two * dot n q :=
      cancel ((add_zero (mul q n).w).trans (congrArg Q.w e))
    exact (OrderedScalar.domain t.symm).resolve_left two_pos.2
  · intro p
    change dot n q = 0 at p
    rw [p, mul_zero] at e
    have eq : mul r n = mul q n :=
      e.trans (Q.eq (add_zero _) (add_zero _) (add_zero _) (add_zero _))
    apply inj (reflect x h).property h
    refine (zeroDifference r q).mp ((noZeroDivisors _ n ?_).resolve_right nz)
    rw [linear,← sign,homogeneous,sign]
    exact (zeroDifference _ _).mpr eq

end ToN.Motion

/-! ## Four profiles of persistent structure

The old Particle in b9f3245:stdlib/ToN.bend is a nested history of four
kinds of shell ending at Birth. In 699e140 a signed leaf carries that
history. The archival code gives no identification with today’s four shared forms.

Here is a different question. What can be detected by a yes/no test that
ignores evolution, reads superposition as presence on either side and
can see either branch of a parallel? At a fork we require the two child
answers to determine the answer. These are explicit observation laws.
They do not require a particular number of features or any particle names.
-/
namespace N.Content
open Category

structure Test (p : Category → Bool) : Prop where
  time : ∀ x, p (τ x) = p x
  interaction : ∀ x y, p (act x y) = (p x || p y)
  visible : ∀ x y, (p x || p y) = true → p (parallel x y) = true
  localFork : ∀ x y u v, p x = p u → p y = p v → p (parallel x y) = p (parallel u v)

-- The first bit records any pile. The second records any parallel.
abbrev Profile := Bool × Bool
def join (p q : Profile) : Profile := (p.1 || q.1, p.2 || q.2)

def content : Category → Profile
  | construct | refute => (false,false)
  | tick x => content x
  | pile x => (true, (content x).2)
  | parallel x y => ((content x).1 || (content y).1, true)
  | sequence x y => join (content x) (content y)

theorem flip (x) : content (dual x) = content x := by
  induction x with
  | construct | refute => rfl
  | tick _ h => exact h
  | pile _ h => exact congrArg (fun c => (true,c.2)) h
  | parallel x y h k =>
    change ((content (dual x)).1 || (content (dual y)).1,true) = _
    rw [h,k]; rfl
  | sequence x y h k =>
    change join (content (dual y)) (content (dual x)) = join (content x) (content y)
    rw [h,k]; exact Prod.ext (Bool.or_comm _ _) (Bool.or_comm _ _)

theorem time (x) : content (τ x) = content x := by
  induction x with
  | construct | refute => rfl
  | tick _ h => exact h
  | pile _ h => exact congrArg (fun c => (true,c.2)) h
  | parallel x y h k =>
    change ((content (τ x)).1 || (content (τ y)).1,true) = _
    rw [h,k]; rfl
  | sequence x y h k =>
    change join (content (τ x)) (content (τ y)) = join (content x) (content y)
    rw [h,k]

theorem combine (x y) : content (act x y) = join (content x) (content y) := by
  induction x generalizing y with
  | construct => rfl
  | refute => exact flip y
  | tick _ h => exact h y
  | pile _ h => exact congrArg (fun c => (true,c.2)) (h y)
  | parallel a b l r =>
    change ((content (act a y)).1 || (content (act b y)).1,true) = _
    rw [l,r]
    have merge : ∀ x y z : Bool, ((x || z) || (y || z)) = ((x || y) || z) := by decide
    exact Prod.ext (merge _ _ _) rfl
  | sequence a b l r =>
    change content (act a (act b y)) = _
    rw [l,r]
    exact Prod.ext (Bool.or_assoc _ _ _).symm (Bool.or_assoc _ _ _).symm

theorem first : Test (fun x => (content x).1) :=
  ⟨fun x => congrArg Prod.fst (time x), fun x y => congrArg Prod.fst (combine x y),
   fun _ _ => id, fun a b c d h k => by
    change ((content a).1 || (content b).1) = ((content c).1 || (content d).1)
    rw [h,k]⟩

theorem second : Test (fun x => (content x).2) :=
  ⟨fun x => congrArg Prod.snd (time x), fun x y => congrArg Prod.snd (combine x y),
   fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

def sample (bits : Profile) : Category :=
  let x := if bits.2 then parallel construct construct else construct
  if bits.1 then pile x else x

theorem realizes (bits) : content (sample bits) = bits := by
  rcases bits with ⟨a,b⟩
  cases a <;> cases b <;> rfl

variable {p : Category → Bool}

-- No value is fixed in advance, even at the two leaves.
theorem Test.leaves (h : Test p) : p refute = p construct :=
  (Bool.or_self _).symm.trans (h.interaction refute refute).symm

theorem Test.fork (h : Test p) (x y) :
    p (parallel x y) = (p (parallel construct construct) || (p x || p y)) := by
  have l (z) : p z = (p construct || p z) := h.interaction construct z
  cases t : (p x || p y) with
  | true => exact (h.visible x y t).trans (Bool.or_true _).symm
  | false =>
    have z : ∀ a b : Bool, (a || b) = false → a = false ∧ b = false := by decide
    obtain ⟨u,v⟩ := z _ _ t
    have w := l x
    rw [u] at w
    have f : p construct = false := (z _ _ w.symm).1
    exact (h.localFork x y construct construct (u.trans f.symm) (v.trans f.symm)).trans
      (Bool.or_false _).symm

theorem Test.step (h : Test p) (x) : p (tick x) = p x := by
  have e : p (tick x) = (p (τ construct) || p x) := h.interaction (tick construct) x
  rw [e,h.time]
  exact (h.interaction construct x).symm

theorem Test.sequence (h : Test p) (x y) : p (Category.sequence x y) = (p x || p y) := by
  have r (a) : p (act a construct) = p a :=
    (h.interaction a construct).trans ((Bool.or_comm _ _).trans (h.interaction construct a).symm)
  exact (r (Category.sequence x y)).symm.trans ((h.interaction x (act y construct)).trans
    (congrArg (fun b => p x || b) (r y)))

-- The reading at ⊤, ↑ ⊤ and ∥ ⊤ ⊤ determines every answer.
def read (p : Category → Bool) (c : Profile) : Bool :=
  p construct || (c.1 && p (pile construct)) || (c.2 && p (parallel construct construct))

theorem Test.forced (h : Test p) (x) : p x = read p (content x) := by
  have base : read p (false,false) = p construct :=
    (Bool.or_false _).trans (Bool.or_false _)
  induction x with
  | construct => exact base.symm
  | refute => exact h.leaves.trans base.symm
  | tick x t => exact (h.step x).trans t
  | pile x t =>
    have e : p (pile x) = (p (pile construct) || p x) := h.interaction (pile construct) x
    rw [e,t]
    have l : ∀ a b d u v : Bool,
      (b || (a || u && b || v && d)) = (a || (true && b) || v && d) := by decide
    exact l _ _ _ _ _
  | parallel x y l r =>
    rw [h.fork,l,r]
    have e : ∀ a b d u v s t : Bool,
      (d || ((a || u && b || v && d) || (a || s && b || t && d))) =
      (a || (u || s) && b || true && d) := by decide
    exact e _ _ _ _ _ _ _
  | sequence x y l r =>
    rw [h.sequence,l,r]
    have e : ∀ a b d u v s t : Bool,
      ((a || u && b || v && d) || (a || s && b || t && d)) =
      (a || (u || s) && b || (v || t) && d) := by decide
    exact e _ _ _ _ _ _ _

-- The two witnesses distinguish every pair of different profiles.
theorem distinguishIff (x y) : (∀ p, Test p → p x = p y) ↔ content x = content y := by
  constructor
  · intro h
    exact Prod.ext (h _ first) (h _ second)
  · intro e p h
    exact (h.forced x).trans ((congrArg (read p) e).trans (h.forced y).symm)

end N.Content

/-! ### A possible implementation of shells, with the history retained

Use each of the four profiles as a shell label. Start with a single
tick to mark its boundary, then optionally make a parallel copy and
optionally pile. These are ordinary N expressions. A bare tick keeps
an empty shell distinct from the absence of a shell. This choice of
encoding is a witness of possibility, not a physical identification.
-/
namespace N.Content.History
open Category

def wrap : Profile → Category → Category
  | (false,false), x => tick x
  | (true,false), x => pile (tick x)
  | (false,true), x => parallel (tick x) (tick x)
  | (true,true), x => pile (parallel (tick x) (tick x))

def encode (s : Bool) : List Profile → Category
  | [] => if s then construct else refute
  | c :: xs => wrap c (encode s xs)

theorem peel {a b x y} (h : wrap a x = wrap b y) : a = b ∧ x = y := by
  rcases b with ⟨c,d⟩
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact ⟨rfl,tick.inj h⟩
          | exact ⟨rfl,tick.inj (pile.inj h)⟩
          | exact ⟨rfl,tick.inj (parallel.inj h).1⟩
          | exact ⟨rfl,tick.inj (parallel.inj (pile.inj h)).1⟩
          | exact Category.noConfusion h
          | exact Category.noConfusion (pile.inj h)

theorem recover {s t xs ys} (h : encode s xs = encode t ys) :
    s = t ∧ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases s <;> cases t <;> first | exact ⟨rfl,rfl⟩ | exact Category.noConfusion h
    | cons p _ =>
      rcases p with ⟨a,b⟩
      cases s <;> cases a <;> cases b <;> exact Category.noConfusion h
  | cons p xs ih =>
    cases ys with
    | nil =>
      rcases p with ⟨a,b⟩
      cases t <;> cases a <;> cases b <;> exact Category.noConfusion h
    | cons q ys =>
      obtain ⟨rfl,e⟩ := peel (a := p) (b := q) h
      obtain ⟨u,v⟩ := ih e
      exact ⟨u,congrArg (List.cons _) v⟩

theorem advance (s xs) : τ (encode s xs) = encode s (xs ++ [(false,false)]) := by
  induction xs with
  | nil => cases s <;> rfl
  | cons p xs ih =>
    have e := congrArg (wrap p) ih
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> exact e

theorem invert (s xs) : dual (encode s xs) = encode (!s) xs := by
  induction xs with
  | nil => cases s <;> rfl
  | cons p xs ih =>
    have e := congrArg (wrap p) ih
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> exact e

theorem interact (s t xs ys) :
    act (encode s xs) (encode t ys) = encode (s == t) (xs ++ ys) := by
  induction xs with
  | nil =>
    cases s <;> cases t <;> first | rfl | exact invert _ _
  | cons p xs ih =>
    have e := congrArg (wrap p) ih
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> exact e

def summary : List Profile → Profile
  | [] => (false,false)
  | p :: xs => join p (summary xs)

theorem observe (s xs) : content (encode s xs) = summary xs := by
  have step (p x) : content (wrap p x) = join p (content x) := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> first | rfl | exact Prod.ext (Bool.or_self _) rfl
  induction xs with
  | nil => cases s <;> rfl
  | cons p xs ih => exact (step p _).trans (congrArg (join p) ih)

-- The terminal sign and shell order are recoverable from the tree.
-- The four-way observation deliberately discards them.
theorem sameTests (s t xs ys) :
    (∀ p, Test p → p (encode s xs) = p (encode t ys)) ↔ summary xs = summary ys := by
  refine (distinguishIff _ _).trans ?_
  rw [observe,observe]

theorem birthAndEmpty (s) :
    encode s [] ≠ τ (encode s []) ∧
    ∀ p, Test p → p (encode s []) = p (τ (encode s [])) :=
  ⟨fun h => noFixedPoint _ h.symm, fun _ h => (h.time _).symm⟩

end N.Content.History

/-! ### Can a finite supply of particles take the place of structural rules?

Allow every N operation except making a new sequence. Even this larger
menu cannot generate all trees from any finite list of closed inputs.
-/
namespace N.Macros
open Category

def withoutSequence : Alphabet
  | .form .sequence => false
  | .form .construct | .form .refute | .form .pile | .form .tick
  | .form .parallel | .superposition | .polarity | .evolution => true

theorem seqsTime (x) : seqs (τ x) = seqs x := by
  induction x with
  | construct | refute => rfl
  | pile _ h | tick _ h | parallel _ _ h _ => exact h
  | sequence _ _ h k => exact congrArg Nat.succ (congr (congrArg Nat.add h) k)

theorem bounded {ι : Type} {f : (ι → Category) → Category}
    (e : Express withoutSequence f) (x : ι → Category) (b : Nat)
    (h : ∀ i, seqs (x i) ≤ b) : seqs (f x) ≤ b :=
  e.preserves (fun a _ => seqs a ≤ b)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => id) (fun _ => id)
    (fun _ p _ => p) (fun bad => Bool.noConfusion bad)
    (fun _ p => by rw [seqsFlip]; exact p) (fun _ p => by rw [seqsTime]; exact p)
    (fun _ _ p => by rw [seqsApply]; exact p) (x := x) (y := x) h

def series : Nat → Category
  | 0 => construct
  | n + 1 => sequence (series n) construct

theorem finiteSeeds (seeds : List Category) :
    ∃ y, ∀ {ι : Type} (f : (ι → Category) → Category), Express withoutSequence f →
      ∀ x, (∀ i, x i ∈ seeds) → f x ≠ y := by
  have limit : ∃ b, ∀ x ∈ seeds, seqs x ≤ b := by
    induction seeds with
    | nil => exact ⟨0,fun _ h => nomatch h⟩
    | cons a l ih =>
      obtain ⟨b,h⟩ := ih
      refine ⟨seqs a + b,?_⟩
      intro x t
      cases t with
      | head => exact Nat.le_add_right _ _
      | tail _ p => exact Nat.le_trans (h x p) (Nat.le_add_left _ _)
  have count (n) : seqs (series n) = n := by
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg Nat.succ ih
  obtain ⟨b,h⟩ := limit
  refine ⟨series b.succ,?_⟩
  intro ι f e x used eq
  have p := bounded e x b (fun i => h _ (used i))
  rw [eq,count] at p
  exact Nat.not_succ_le_self _ p

end N.Macros

/-! ### Which sign change commutes with every action?

Require an involution to preserve both branch constructors and commute
with every left action. There are exactly two choices, counting the
identity. The one that moves leaves keeps sequence order.
-/
namespace N.Spin
open Category Content

def changeSign (x : Category) := graft x refute

def Central (g : Category → Category) :=
  Preserves (unary g) ∧ (∀ r x, g (act r x) = act r (g x)) ∧ ∀ x, g (g x) = x

theorem classification (g) : Central g ↔
    (∀ x, g x = x) ∨ (∀ x, g x = changeSign x) := by
  constructor
  · rintro ⟨p,c,i⟩
    have eq := (uniformChanges g).mp ⟨p,c⟩
    have u := (eq (g construct)).symm.trans (i construct)
    generalize g construct = b at u eq
    cases b with
    | construct => exact .inl (fun x => (eq x).trans (graftUnit x))
    | refute => exact .inr eq
    | _ => exact Category.noConfusion u
  · intro law
    have e : ∀ x, g x = graft x (g construct) := by
      intro x
      rcases law with h|h
      · rw [h,h,graftUnit]
      · rw [h,h]; rfl
    obtain ⟨p,c⟩ := (uniformChanges g).mpr e
    refine ⟨p,c,fun x => ?_⟩
    rcases law with h|h
    · rw [h,h]
    · rw [h,h]; exact signChangeTwice x

theorem central : Central changeSign := (classification _).mpr (.inr fun _ => rfl)

def sign : Category → Bool
  | construct => true
  | refute => false
  | tick x | pile x | parallel x _ | sequence x _ => sign x

theorem oppositeSign (x) : sign (changeSign x) = !sign x := by
  induction x with
  | construct | refute => rfl
  | tick _ h | pile _ h | parallel _ _ h _ | sequence _ _ h _ => exact h

theorem preservesContent (x) : content (changeSign x) = content x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg (fun c => (true,c.2)) h
  | tick _ h => exact h
  | parallel x y l r =>
    change ((content (changeSign x)).1 || (content (changeSign y)).1,true) = _
    rw [l,r]; rfl
  | sequence x y l r =>
    change join (content (changeSign x)) (content (changeSign y)) = _
    rw [l,r]; rfl

-- Polarity agrees on signed chains but reverses sequence order.
-- In every single profile it fixes some tree.
theorem fixedInEveryProfile (b) : ∃ x, content x = b ∧ dual x = x := by
  let t := sample b
  refine ⟨sequence t (dual t),?_,?_⟩
  · change join (content t) (content (dual t)) = b
    rw [Content.flip,realizes]
    exact Prod.ext (Bool.or_self _) (Bool.or_self _)
  · exact congrArg (fun z => sequence z (dual t)) (involution t)

theorem polarityNotCentral : ¬ Central dual := by
  intro e
  rcases (classification _).mp e with f|f
  · exact Category.noConfusion (f construct)
  · have t := f (sequence construct refute)
    exact Category.noConfusion (sequence.inj t).1

theorem signBeyondVocabulary : ¬ Writable changeSign := signChangeOutside

end N.Spin

/-! ### Antipodal pairs in the Hurwitz unit shell

The four integral pairs are the coordinate axes. In each of the eight
half-integral pairs use the representative with positive scalar part.
-/
namespace FTN.Hamilton.Exact.Units
open Scalar OrderedScalar

abbrev Pair := (Bool × Bool) ⊕ (Bool × Bool × Bool)

def shiftBit (s : Bool) : Int := if s then 0 else -1

def point : Pair → Bool → Hurwitz
  | .inl (false,false), s => .integral (scalar (if s then 1 else -1))
  | .inl (false,true), s => .integral (if s then i else neg i)
  | .inl (true,false), s => .integral (if s then j else neg j)
  | .inl (true,true), s => .integral (if s then k else neg k)
  | .inr (a,b,c), s =>
    .half ⟨shiftBit s, shiftBit (a == s), shiftBit (b == s), shiftBit (c == s)⟩

theorem unit (p s) : HasNorm (value (point p s)) 1 := by
  rcases p with ⟨a,b⟩|⟨a,b,c⟩
  · cases a <;> cases b <;> cases s <;> rfl
  · cases a <;> cases b <;> cases c <;> cases s <;> rfl

theorem antipode (p s) : value (point p (!s)) = opposite (value (point p s)) := by
  rcases p with ⟨a,b⟩|⟨a,b,c⟩
  · cases a <;> cases b <;> cases s <;> rfl
  · cases a <;> cases b <;> cases c <;> cases s <;> rfl

private def twice (p s) :=
  let q := (value (point p s)).num
  match p with
  | .inl _ => scale two q
  | .inr _ => q

private theorem onGrid (p s) : same (grid (twice p s)) (value (point p s)) := by
  rcases p with ⟨a,b⟩|⟨a,b,c⟩
  · cases a <;> cases b <;> cases s <;> rfl
  · rfl

private def decode (v : Q Int) : Pair × Bool :=
  if (v.w == 1 || v.w == -1) then
    (.inr (v.x == v.w, v.y == v.w, v.z == v.w), v.w == 1)
  else if v.w != 0 then (.inl (false,false), v.w == 2)
  else if v.x != 0 then (.inl (false,true), v.x == 2)
  else if v.y != 0 then (.inl (true,false), v.y == 2)
  else (.inl (true,true), v.z == 2)

private theorem roundTrip (p s) : decode (twice p s) = (p,s) := by
  rcases p with ⟨a,b⟩|⟨a,b,c⟩
  · cases a <;> cases b <;> cases s <;> rfl
  · cases a <;> cases b <;> cases c <;> cases s <;> rfl

theorem unique {p q s t} (e : same (value (point p s)) (value (point q t))) :
    p = q ∧ s = t := by
  have h := equivalence.trans (onGrid p s) (equivalence.trans e (equivalence.symm (onGrid q t)))
  have nz : (2 : Int) ≠ 0 := fun h => nomatch h
  have d : twice p s = twice q t :=
    Q.eq (cancelFactor nz (congrArg Q.w h)) (cancelFactor nz (congrArg Q.x h))
      (cancelFactor nz (congrArg Q.y h)) (cancelFactor nz (congrArg Q.z h))
  have r := (roundTrip p s).symm.trans ((congrArg decode d).trans (roundTrip q t))
  exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩

private theorem halfSign {a : Int} (e : odd a * odd a = 1) :
    ∃ s, a = shiftBit s := by
  have inj {x y : Int} (h : odd x = odd y) : x = y := by
    unfold odd at h
    rw [add_comm ((1+1)*x) 1, add_comm ((1+1)*y) 1] at h
    exact cancelFactor two_pos.2 (cancel h)
  rcases intUnit e with u|u
  · exact ⟨true,inj u⟩
  · exact ⟨false,inj u⟩

theorem exhaustive (x : Hurwitz) (h : HasNorm (value x) 1) : ∃ p s, x = point p s := by
  let v := value x
  have e : norm v.num = Int.ofNat (v.den*v.den) :=
    (one_mul _).symm.trans (h.trans (mul_one _))
  cases x with
  | integral a =>
    change (a.w*a.w + a.x*a.x) + (a.y*a.y + a.z*a.z) = 1 at e
    rcases splitUnit (sum (sq_nonneg _) (sq_nonneg _)) (sum (sq_nonneg _) (sq_nonneg _)) e with p|p
    · obtain ⟨y,z⟩ := pair_zero p.2
      rcases splitUnit (sq_nonneg _) (sq_nonneg _) p.1 with q|q
      · have x := (domain q.2).elim id id
        rcases intUnit q.1 with w|w
        · exact ⟨.inl (false,false),true,congrArg Hurwitz.integral (Q.eq w x y z)⟩
        · exact ⟨.inl (false,false),false,congrArg Hurwitz.integral (Q.eq w x y z)⟩
      · have w := (domain q.1).elim id id
        rcases intUnit q.2 with x|x
        · exact ⟨.inl (false,true),true,congrArg Hurwitz.integral (Q.eq w x y z)⟩
        · exact ⟨.inl (false,true),false,congrArg Hurwitz.integral (Q.eq w x y z)⟩
    · obtain ⟨w,x⟩ := pair_zero p.1
      rcases splitUnit (sq_nonneg _) (sq_nonneg _) p.2 with q|q
      · have z := (domain q.2).elim id id
        rcases intUnit q.1 with y|y
        · exact ⟨.inl (true,false),true,congrArg Hurwitz.integral (Q.eq w x y z)⟩
        · exact ⟨.inl (true,false),false,congrArg Hurwitz.integral (Q.eq w x y z)⟩
      · have y := (domain q.1).elim id id
        rcases intUnit q.2 with z|z
        · exact ⟨.inl (true,true),true,congrArg Hurwitz.integral (Q.eq w x y z)⟩
        · exact ⟨.inl (true,true),false,congrArg Hurwitz.integral (Q.eq w x y z)⟩
  | half a =>
    obtain ⟨w,hw⟩ := oddSquare a.w
    obtain ⟨x,hx⟩ := oddSquare a.x
    obtain ⟨y,hy⟩ := oddSquare a.y
    obtain ⟨z,hz⟩ := oddSquare a.z
    change odd a.w * odd a.w + odd a.x * odd a.x +
      (odd a.y * odd a.y + odd a.z * odd a.z) = 4 at e
    rw [hw,hx,hy,hz] at e
    have sum4 : (4*w+1 + (4*x+1)) + (4*y+1 + (4*z+1)) = 4 := Int.ofNat.inj e
    have reorder (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
      rw [Nat.add_assoc, Nat.add_left_comm b, ← Nat.add_assoc]
    rw [reorder (4*w) 1, reorder (4*y) 1, reorder (4*w+4*x)] at sum4
    have s : (4*w+4*x)+(4*y+4*z) = 0 :=
      Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj sum4)))
    have split {i j : Nat} (h : i+j = 0) := And.intro (Nat.eq_zero_of_add_eq_zero_right h)
      (Nat.eq_zero_of_add_eq_zero_left h)
    obtain ⟨wx,yz⟩ := split s
    obtain ⟨w0,x0⟩ := split wx
    obtain ⟨y0,z0⟩ := split yz
    rw [w0] at hw
    rw [x0] at hx
    rw [y0] at hy
    rw [z0] at hz
    obtain ⟨t,r⟩ := halfSign hw
    have encode {v : Int} (k : odd v * odd v = 1) : ∃ b : Bool, v = shiftBit (b == t) := by
      obtain ⟨b,hb⟩ := halfSign k
      refine ⟨b == t,hb.trans ?_⟩
      cases b <;> cases t <;> rfl
    obtain ⟨a1,u⟩ := encode hx
    obtain ⟨a2,v⟩ := encode hy
    obtain ⟨a3,j⟩ := encode hz
    exact ⟨.inr (a1,a2,a3),t,congrArg Hurwitz.half (Q.eq r u v j)⟩

-- Functions on the 24 units. Each parity takes one free coefficient
-- per pair. Both parities use the very same pairs.
def extend (oddParity : Bool) (a : Pair → Int) (p : Pair) (s : Bool) :=
  if s then a p else if oddParity then -(a p) else a p

theorem sectors (oddParity : Bool) (f : Pair → Bool → Int) :
    (∀ p s, f p (!s) = if oddParity then -(f p s) else f p s) ↔
    (∀ p s, f p s = extend oddParity (fun r => f r true) p s) := by
  constructor
  · intro h p s
    cases s
    · exact h p true
    · rfl
  · intro h p s
    cases s
    · have e := h p false
      cases oddParity
      · exact e.symm
      · exact (neg_neg _).symm.trans (congrArg Neg.neg e.symm)
    · exact h p false

end FTN.Hamilton.Exact.Units

/-! ### Compass of Time and the two actions of a unit

The geometric Compass in b869902:ToN/Kernel/Time.lean is a product
identity on two pure quaternions. The vector and spinor transformations
in d4e7889:world_model/lib/discrete_quantum_numbers.n act on different
arguments of the same product. Keep squared norm separate from energy.
-/
namespace ToN.Compass
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Hamilton.Axes ToN.Motion

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

theorem geometric (p q : Q R) (hp : p.w = 0) (hq : q.w = 0) :
    mul p q = add (scalar (-(dot p q))) (cross p q) ∧
    delta p q = scale two (cross p q) := by
  refine ⟨?_,commuteDiff _ _⟩
  apply Q.eq
  all_goals
    conv => lhs; simp only [mul,hp,hq,zero_mul,mul_zero,zero_add,add_zero]
    conv => rhs; simp only [add,scalar,cross,dot,hp,hq,zero_mul,mul_zero,zero_add,add_zero,neg_add]
  rw [add_comm]

private theorem conjugateProduct (u : Q R) : mul (conj u) u = scalar (norm u) := by
  have h := product_conj (conj u)
  have e : norm (conj u) = norm u := by
    conv => lhs; simp only [norm,dot,conj,neg_mul,mul_neg,neg_neg]
    rfl
  rw [conj_conj,e] at h
  exact h

-- Numerator form of (u v u*) (u q) = u (v q) for a unit u.
-- The factor on the right clears the denominator for Hurwitz units.
theorem covariance (u v q : Q R) :
    mul (turn u v) (mul u q) = scale (norm u) (mul u (mul v q)) := by
  have h := conjugateProduct u
  rw [turn,associative,← associative (conj u),h,scalar_left,scale_mul,associative]

theorem noRadialContribution (v q : Q R) (hv : v.w = 0) (γ : R) :
    dot (mul v q) q = 0 ∧ rate γ v q = rate γ (scalar 0) q := by
  constructor
  · rw [radial,hv,mul_zero]
  · exact (split _ _ _ hv).trans (split _ _ _ rfl).symm

end

-- Antipodes induce identical vector actions and opposite spinor actions.
theorem antipodalActions (u v q : Q Int) :
    turn (neg u) v = turn u v ∧ mul (neg u) q = neg (mul u q) := by
  have left (x : Q Int) : mul (neg u) x = neg (mul u x) := by
    rw [← FTN.Chains.sign,homogeneous,FTN.Chains.sign]
  refine ⟨?_,left q⟩
  rw [turn,turn,left,show conj (neg u) = neg (conj u) from rfl,FTN.Chains.carrySign,
    ← FTN.Chains.sign (mul u v),homogeneous,FTN.Chains.sign]
  exact Q.eq (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _)

theorem centralAction (v q : Q Int) :
    turn (scalar (-1)) v = v ∧ mul (scalar (-1)) q = neg q := by
  refine ⟨?_,(scalar_left _ _).trans (FTN.Chains.sign q)⟩
  have c : conj (scalar (-1 : Int)) = scalar (-1) := rfl
  rw [turn,c,scalar_left,right_scalar,FTN.Chains.sign,FTN.Chains.sign]
  exact Q.eq (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _)

theorem spinFlip (q : Q Int) : neg q = q ↔ q = scalar 0 := by
  have zero {t : Int} (e : -t = t) : t = 0 :=
    (OrderedScalar.domain (a := two) (b := t) (by
      rw [two,add_mul,one_mul]
      exact (congrArg (fun x => x + t) e.symm).trans (neg_add_self _) )).resolve_left two_pos.2
  constructor
  · intro e
    exact Q.eq (zero (congrArg Q.w e)) (zero (congrArg Q.x e))
      (zero (congrArg Q.y e)) (zero (congrArg Q.z e))
  · rintro rfl; rfl

-- In this specific interaction, coexistence is sufficient for a
-- nonzero angular term. The radial test cannot see it.
theorem coupled (v q : Q Int) :
    mul v q ≠ scalar 0 ↔ v ≠ scalar 0 ∧ q ≠ scalar 0 := by
  constructor
  · intro h
    constructor
    · rintro rfl; apply h; rw [scalar_left]
      exact Q.eq (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
    · rintro rfl; apply h; rw [right_scalar]
      exact Q.eq (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
  · exact fun ⟨a,b⟩ e => (noZeroDivisors _ _ e).elim a b

open FTN.Chains N N.Category

theorem tickScale {x} (h : Chain x) :
    norm (value A B (τ x) h.evolve) = norm (value A B x h) * 5 := by
  rw [valueEvolve A B h,multiplicative]
  rfl

theorem notDecreasing :
    ¬ ∀ x (h : Chain x), norm (value A B (τ x) h.evolve) ≤ norm (value A B x h) := by
  intro le
  have bad : ¬ (5 : Int) ≤ 1 := by decide
  exact bad (le construct .yes)

end ToN.Compass

/-! ### What would identify the two single shells?

Use the presence of a vector and a spinor as the two observations. Their
values may carry more information than their presence. These are explicit
conditions on an interpretation, not postulates about measured particles.
-/
namespace ToN.Shell
open N N.Category N.Content FTN.Hamilton FTN.Hamilton.Axes

abbrev State := Q Int × Q Int
def support (z : State) : Profile := (!decide (norm z.1 = 0), !decide (norm z.2 = 0))
def centralSign (z : State) : State := (z.1,neg z.2)

def orient (swap : Bool) (p : Profile) : Profile := if swap then p.swap else p

structure Reading (f : Category → State) : Prop where
  pure : ∀ x, (f x).1.w = 0
  vectorTest : Test (fun x => (support (f x)).1)
  spinorTest : Test (fun x => (support (f x)).2)
  separates : ∀ x y, support (f x) = support (f y) → content x = content y
  central : ∀ x, f (Spin.changeSign x) = centralSign (f x)

-- Two distinct single shells must reach 10 and 01 in some order.
private def checkBits (a b c d e f : Bool) (u v : Bool) :=
  (a || u && c || v && e,b || u && d || v && f)

private theorem table : ∀ a b c d e f : Bool,
    let obs := checkBits a b c d e f
    obs false false ≠ obs true false → obs false false ≠ obs false true →
    obs true false ≠ obs false true → obs true false ≠ obs true true →
    obs false true ≠ obs true true →
    (a,b) = (false,false) ∧ ((c,d) = (true,false) ∧ (e,f) = (false,true) ∨
      (c,d) = (false,true) ∧ (e,f) = (true,false)) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

variable {f : Category → State}

theorem orientations (h : Reading f) :
    ∃ swap, ∀ x, support (f x) = orient swap (content x) := by
  let p := fun x => (support (f x)).1
  let q := fun x => (support (f x)).2
  let a := construct
  let b := pile a
  let c := parallel a a
  let d := pile c
  have obs (x) : support (f x) = (Content.read p (content x),Content.read q (content x)) :=
    Prod.ext (h.vectorTest.forced x) (h.spinorTest.forced x)
  have sep (x y) (ne : content x ≠ content y) :=
    fun e => ne (h.separates x y ((obs x).trans (Eq.trans e (obs y).symm)))
  have t := table (p a) (q a) (p b) (q b) (p c) (q c)
    (sep a b (by decide)) (sep a c (by decide)) (sep b c (by decide))
    (sep b d (by decide)) (sep c d (by decide))
  obtain ⟨e,r⟩ := t
  have step (x) : support (f x) =
      ((p a || (content x).1 && p b || (content x).2 && p c),
       (q a || (content x).1 && q b || (content x).2 && q c)) := obs x
  rcases r with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨false,fun x => ?_⟩
    rw [step,(Prod.mk.inj e).1,(Prod.mk.inj e).2,(Prod.mk.inj u).1,(Prod.mk.inj u).2,
      (Prod.mk.inj v).1,(Prod.mk.inj v).2]
    rcases content x with ⟨l,r⟩
    cases l <;> cases r <;> rfl
  · refine ⟨true,fun x => ?_⟩
    rw [step,(Prod.mk.inj e).1,(Prod.mk.inj e).2,(Prod.mk.inj u).1,(Prod.mk.inj u).2,
      (Prod.mk.inj v).1,(Prod.mk.inj v).2]
    rcases content x with ⟨l,r⟩
    cases l <;> cases r <;> rfl

-- Realize both orientations, using just one axis and one signed scalar.
-- This witnesses the observation laws only.
def exampleState (p : Profile) (s : Bool) : State :=
  (if p.1 then i else scalar 0, if p.2 then scalar (if s then 1 else -1) else scalar 0)

def exampleReading (swap : Bool) (x : Category) :=
  exampleState (orient swap (content x)) (Spin.sign x)

private theorem ofSupport (swap : Bool) (e : ∀ x, support (f x) = orient swap (content x))
    (v : ∀ x, (f x).1.w = 0) (s : ∀ x, f (Spin.changeSign x) = centralSign (f x)) :
    Reading f := by
  have transfer {p q} (eq : ∀ x, p x = q x) (h : Test q) : Test p := by
    constructor
    · intro x; rw [eq,eq,h.time]
    · intro x y; rw [eq,eq,eq,h.interaction]
    · intro x y hxy; rw [eq,eq] at hxy; rw [eq]; exact h.visible _ _ hxy
    · intro x y u v h₁ h₂; rw [eq,eq] at h₁ h₂ ⊢; exact h.localFork _ _ _ _ h₁ h₂
  refine ⟨v,?_,?_,?_,s⟩
  · apply transfer (fun x => congrArg Prod.fst (e x))
    cases swap
    · exact first
    · exact second
  · apply transfer (fun x => congrArg Prod.snd (e x))
    cases swap
    · exact second
    · exact first
  · intro x y eq
    rw [e,e] at eq
    cases swap
    · exact eq
    · exact congrArg Prod.swap eq

theorem examples (swap : Bool) : Reading (exampleReading swap) ∧
    ∀ x, support (exampleReading swap x) = orient swap (content x) := by
  have obs (p s) : support (exampleState p s) = p := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> cases s <;> rfl
  have e (x) : support (exampleReading swap x) = orient swap (content x) := obs _ _
  refine ⟨ofSupport swap e ?_ ?_,e⟩
  · intro x
    unfold exampleReading exampleState
    split <;> rfl
  · intro x
    rw [exampleReading,Spin.preservesContent,Spin.oppositeSign,exampleReading]
    generalize orient swap (content x) = p
    rcases p with ⟨a,b⟩
    cases b <;> cases Spin.sign x <;> rfl

private theorem present (q : Q Int) : (!decide (norm q = 0)) = true ↔ q ≠ scalar 0 := by
  have b : ∀ t : Bool, (!t) = true ↔ t ≠ true := by decide
  exact (b _).trans ⟨fun h e => h (decide_eq_true ((definite _).mpr e)),
    fun h e => h ((definite _).mp (of_decide_eq_true e))⟩

-- The nonzero product test is independent of how the singles are named.
theorem mixed (h : Reading f) (x) :
    (mul (f x).1 (f x).2 ≠ scalar 0 ↔ content x = (true,true)) ∧
    dot (mul (f x).1 (f x).2) (f x).2 = 0 := by
  refine ⟨(Compass.coupled _ _).trans ?_,(Compass.noRadialContribution _ _ (h.pure x) 0).1⟩
  have both : (f x).1 ≠ scalar 0 ∧ (f x).2 ≠ scalar 0 ↔ support (f x) = (true,true) :=
    ⟨fun ⟨a,b⟩ => Prod.ext ((present _).mpr a) ((present _).mpr b),
     fun e => ⟨(present _).mp (congrArg Prod.fst e),(present _).mp (congrArg Prod.snd e)⟩⟩
  obtain ⟨swap,obs⟩ := orientations h
  refine both.trans ?_
  rw [obs]
  cases swap
  · exact Iff.rfl
  · exact ⟨fun e => congrArg Prod.swap e,fun e => congrArg Prod.swap e⟩

theorem visibleSign (z : State) : centralSign z = z ↔ (support z).2 = false := by
  have e : (support z).2 = false ↔ norm z.2 = 0 := by
    change (!decide (norm z.2 = 0)) = false ↔ _
    have b : ∀ t : Bool, (!t) = false ↔ t = true := by decide
    exact (b _).trans ⟨of_decide_eq_true,decide_eq_true⟩
  constructor
  · intro h
    exact e.mpr ((definite _).mpr ((Compass.spinFlip _).mp (congrArg Prod.snd h)))
  · intro h
    exact Prod.ext rfl ((Compass.spinFlip _).mpr ((definite _).mp (e.mp h)))

theorem polarityFails (h : Reading f) :
    ¬ ∀ x, f (dual x) = centralSign (f x) := by
  intro equiv
  obtain ⟨swap,obs⟩ := orientations h
  obtain ⟨x,p,d⟩ := Spin.fixedInEveryProfile (true,true)
  have flip := equiv x
  rw [d] at flip
  have zero := (visibleSign _).mp flip.symm
  rw [obs,p] at zero
  cases swap <;> cases zero

-- A single sign-sensitive observation suffices to fix the dictionary.
theorem choose (h : Reading f) :
    (f (pile refute) ≠ f (pile construct)) ↔
    (∀ x, support (f x) = (content x).swap) := by
  have s : f (pile refute) = centralSign (f (pile construct)) := h.central (pile construct)
  rw [s]
  constructor
  · intro ne
    obtain ⟨swap,obs⟩ := orientations h
    cases swap
    · exact False.elim (ne ((visibleSign _).mpr (by rw [obs]; rfl)))
    · exact obs
  · intro obs e
    have z := (visibleSign _).mp e
    rw [obs] at z
    cases z

open FTN.Chains ToN.Motion

theorem chainSign {x} (h : Chain x) : Spin.changeSign x = dual x := by
  induction h with
  | yes | no => rfl
  | up _ ih => exact congrArg pile ih
  | next _ ih => exact congrArg tick ih

theorem signedMotion (a b : Q Int) {x} (h : Chain x) :
    delta b (value a b (dual x) h.flip) = neg (delta b (value a b x h)) := by
  rw [valueDual a b h,delta,delta,carrySign,(Compass.antipodalActions _ b b).2]
  apply Q.eq <;> exact (neg_add _ _).symm

-- Retention means the old signed displacement can be recovered from
-- the new state. Neither component is assigned to it in advance.
def Retains (f : Category → State) (a b : Q Int) :=
  ∃ recover : State → Q Int, ∀ x (h : Chain x), recover (f x) = delta b (value a b x h)

theorem forcedByMotion (h : Reading f) {a b} (faith : Faithful a b) (r : Retains f a b) :
    ∀ x, support (f x) = (content x).swap := by
  apply (choose h).mp
  obtain ⟨recover,get⟩ := r
  intro eq
  have k : Chain (pile construct) := .up .yes
  have same : neg (delta b (value a b _ k)) = delta b (value a b _ k) :=
    (signedMotion a b k).symm.trans
      ((get _ k.flip).symm.trans ((congrArg recover eq).trans (get _ k)))
  exact (detects faith k).mp ((Compass.spinFlip _).mp same)

-- The condition is realizable. On chains retain the full signed difference.
-- Off chains use a witness of the support and sign laws only.
@[instance_reducible] private def chainDec : (x : Category) → Decidable (Chain x)
  | construct => isTrue .yes
  | refute => isTrue .no
  | pile x => match chainDec x with
    | isTrue h => isTrue (.up h)
    | isFalse h => isFalse (fun e => by cases e; exact h (by assumption))
  | tick x => match chainDec x with
    | isTrue h => isTrue (.next h)
    | isFalse h => isFalse (fun e => by cases e; exact h (by assumption))
  | parallel _ _ | sequence _ _ => isFalse (fun e => by cases e)

attribute [local instance] chainDec

def motionState (a b : Q Int) (x : Category) : State :=
  if h : Chain x then (scalar 0,delta b (value a b x h)) else exampleReading true x

theorem compatible {a b} (faith : Faithful a b) :
    Reading (motionState a b) ∧ Retains (motionState a b) a b := by
  have chain (x) (h : Chain x) :
      motionState a b x = (scalar 0,delta b (value a b x h)) := by
    unfold motionState; rw [dite_eq_left h]
  have rest (x) (h : ¬ Chain x) : motionState a b x = exampleReading true x := by
    unfold motionState; rw [dite_eq_right h]
  have obs (x) : support (motionState a b x) = orient true (content x) := by
    by_cases h : Chain x
    · rw [chain x h]
      have par : (content x).2 = false := by
        induction h with
        | yes | no => rfl
        | up _ ih | next _ ih => exact ih
      have ticks : TicksOnly x ↔ (content x).1 = false := by
        induction h with
        | yes | no => exact ⟨fun _ => rfl,fun _ => trivial⟩
        | up => exact ⟨False.elim,fun e => by cases e⟩
        | next _ ih => exact ih par
      refine Prod.ext par.symm ?_
      have e := (visibleSign (scalar 0,delta b (value a b x h))).symm
      have bEq : ∀ u v : Bool, (u = false ↔ v = false) → u = v := by decide
      apply bEq
      refine e.trans (Iff.trans ?_ ((detects faith h).trans ticks))
      exact ⟨fun g => (Compass.spinFlip _).mp (congrArg Prod.snd g),
        fun g => Prod.ext rfl ((Compass.spinFlip _).mpr g)⟩
    · rw [rest x h]; exact (examples true).2 x
  refine ⟨ofSupport true obs ?_ ?_,Prod.snd,fun x h => congrArg Prod.snd (chain x h)⟩
  · intro x
    by_cases h : Chain x
    · rw [chain x h]; rfl
    · rw [rest x h]; exact (examples true).1.pure x
  · intro x
    by_cases h : Chain x
    · rw [chainSign h,chain _ h.flip,chain x h]
      exact Prod.ext rfl (signedMotion a b h)
    · have out : ¬ Chain (Spin.changeSign x) := by
        intro c
        have e := c.flip
        rw [← chainSign c,Spin.central.2.2] at e
        exact h e
      rw [rest _ out,rest x h]
      exact (examples true).1.central x

theorem concrete : Reading (motionState A B) ∧ Retains (motionState A B) A B :=
  compatible faithful

theorem oppositeMotions :
    delta B (value A B (pile construct) (.up .yes)) = ⟨0,0,0,-8⟩ ∧
    delta B (value A B (pile refute) (.up .no)) = ⟨0,0,0,8⟩ := ⟨rfl,rfl⟩

end ToN.Shell

/-! ### Rotate the two ends of a tick independently

With equal axes this is the old difference between root and leaf.
A change of frame on just one side changes that side's axis. Write
u for the numerator of a unit and multiply through by its denominator
cubed, so the half-integral units require no rounding.
-/
namespace ToN.Compass
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Hamilton.Axes ToN.Motion

def difference (l r q : Q Int) := add (mul l q) (neg (mul q r))

theorem commonAxis (b q) : difference b b q = delta b q := rfl

private theorem subScale (n : Int) (p q : Q Int) :
    add (scale n p) (neg (scale n q)) = scale n (add p (neg q)) := by
  apply Q.eq <;> dsimp only [scale,neg,add] <;> rw [mul_add,mul_neg]

theorem twoEnds (u l r q : Q Int) :
    difference (turn u l) (scale (norm u) r) (mul u q) =
      scale (norm u) (mul u (difference l r q)) ∧
    difference (scale (norm u) l) (turn u r) (mul q (conj u)) =
      scale (norm u) (mul (difference l r q) (conj u)) := by
  constructor
  · rw [difference,covariance,scale_mul,associative,subScale,difference,right_linear,
      FTN.Chains.carrySign]
  · have p := conjugateProduct u
    have a : mul (mul q (conj u)) (turn u r) = scale (norm u) (mul (mul q r) (conj u)) := by
      rw [turn,associative,← associative (conj u),← associative (conj u),p,scalar_left,
        homogeneous,scale_mul,← associative]
    rw [difference,a,homogeneous,← associative,subScale,difference,linear,
      (antipodalActions _ q (conj u)).2]

-- A unit's denominator squared is just the squared norm of its numerator.
open FTN.Hamilton.Exact in
theorem hurwitzActions (p : Units.Pair) (s : Bool) (l r q : Q Int) :
    let u := value (Units.point p s)
    let n := Int.ofNat (u.den * u.den)
    difference (turn u.num l) (scale n r) (mul u.num q) =
      scale n (mul u.num (difference l r q)) ∧
    difference (scale n l) (turn u.num r) (mul q (conj u.num)) =
      scale n (mul (difference l r q) (conj u.num)) := by
  let u := value (Units.point p s)
  have h : (1 : Int) * norm u.num = Int.ofNat (u.den * u.den) * 1 := Units.unit p s
  rw [one_mul,mul_one] at h
  dsimp only
  rw [← h]
  exact twoEnds u.num l r q

-- Keeping one common axis under a one-sided change of frame would fail
-- even for the integral unit i and the empty positive chain.
theorem lockedAxisFails :
    delta (turn i FTN.Chains.B) (mul i (scalar 1)) ≠
      mul i (delta FTN.Chains.B (scalar 1)) := by
  intro e
  have z : (4 : Int) = 0 := congrArg Q.z e
  cases z

end ToN.Compass

/-! ### What is irreducible, a feature or a step?

487ee27:stdlib/ToN.bend stores two bits per Step. In b9f3245 it has
four named constructors instead. Only the shape is imported here.
The present bits come from Content.Test. Fix the allowed operations
before asking for a smallest vocabulary.
-/
namespace N.Content.History
open Category

abbrev vacant : Profile := (false,false)
abbrev spin : Profile := (true,false)
abbrev field : Profile := (false,true)
abbrev joint : Profile := (true,true)

-- A snapshot has two independent features. Empty input is free.
inductive Snapshot (given : Profile → Prop) : Profile → Prop
  | empty : Snapshot given vacant
  | feature {p} : given p → Snapshot given p
  | merge {p q} : Snapshot given p → Snapshot given q → Snapshot given (join p q)

theorem snapshotBasis (given) : (∀ p, Snapshot given p) ↔ given spin ∧ given field := by
  have single : ∀ p q c : Profile, (c = spin ∨ c = field) →
      join p q = c → p = c ∨ q = c := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e (rfl|rfl) <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
  have need {p} (h : Snapshot given p) : p = spin ∨ p = field → given p := by
    induction h with
    | empty => rintro (h|h) <;> cases h
    | feature f => exact fun _ => f
    | merge a b l r =>
      intro h
      rcases single _ _ _ h rfl with e|e
      · exact e ▸ l (e.symm ▸ h)
      · exact e ▸ r (e.symm ▸ h)
  constructor
  · intro all
    exact ⟨need (all spin) (.inl rfl),need (all field) (.inr rfl)⟩
  · rintro ⟨s,f⟩ ⟨a,b⟩
    cases a <;> cases b
    · exact .empty
    · exact .feature f
    · exact .feature s
    · exact .merge (.feature s) (.feature f)

-- At the other extreme a library only supplies *finished* histories.
-- Its public operations are exactly τ and ⊙, in History.advance and
-- History.interact. Even a seed with a very long history is allowed.
inductive Assemble (given : Bool → List Profile → Prop) : Bool → List Profile → Prop
  | seed {s xs} : given s xs → Assemble given s xs
  | wait {s xs} : Assemble given s xs → Assemble given s (xs ++ [vacant])
  | use {s t xs ys} : Assemble given s xs → Assemble given t ys →
      Assemble given (s == t) (xs ++ ys)

variable {given : Bool → List Profile → Prop}

theorem Assemble.needsSign {s xs} (h : Assemble given s xs) :
    xs = [] → s = false → given false [] := by
  induction h with
  | seed e => rintro rfl rfl; exact e
  | @wait _ xs => cases xs <;> intro e <;> cases e
  | @use s t xs ys _ _ l r =>
    cases xs with
    | cons => intro e; cases e
    | nil =>
      intro eq
      change ys = [] at eq
      cases s <;> cases t <;> intro h <;> first | exact l rfl rfl | exact r eq rfl | cases h

theorem Assemble.needsShell {s xs} (h : Assemble given s xs) (p : Profile) (ne : p ≠ vacant) :
    xs = [p] → ∃ t, given t [p] := by
  induction h with
  | seed e => rintro rfl; exact ⟨_,e⟩
  | @wait s xs =>
    cases xs with
    | nil => intro eq; exact False.elim (ne (List.cons.inj eq).1.symm)
    | cons a xs =>
      cases xs <;> intro e <;> cases e
  | @use s t xs ys _ _ l r =>
    cases xs with
    | nil => exact r
    | cons a xs =>
      cases xs with
      | nil => intro eq; exact l (congrArg (fun w => [w]) (List.cons.inj eq).1)
      | cons => intro e; cases e

theorem finishedBasis (given) : (∀ s xs, Assemble given s xs) ↔
    given false [] ∧ (∀ p, p ≠ vacant → ∃ s, given s [p]) := by
  constructor
  · intro all
    exact ⟨(all false []).needsSign rfl rfl,
      fun p ne => (all true [p]).needsShell p ne rfl⟩
  · rintro ⟨sgn,letters⟩ s xs
    have minus : Assemble given false [] := .seed sgn
    have plus : Assemble given true [] := .use minus minus
    have one (p) : Assemble given true [p] := by
      by_cases e : p = vacant
      · cases e; exact .wait plus
      obtain ⟨b,k⟩ := letters p e
      cases b
      · exact .use minus (.seed k)
      · exact .seed k
    induction xs with
    | nil => cases s; exact minus; exact plus
    | cons a xs ih => cases s <;> exact .use (one a) ih

end N.Content.History

/-! ### Construct the shell before closing it with a tick -/
namespace N.Content.History
open Category

inductive Build (stock : Category → Prop) : Category → Prop
  | take {x} : stock x → Build stock x
  | wait {x} : Build stock x → Build stock (τ x)
  | use {x y} : Build stock x → Build stock y → Build stock (act x y)

def library (given : Bool → List Profile → Prop) (x : Category) :=
  ∃ s xs, given s xs ∧ x = encode s xs

-- The list calculation is exact for actual N expressions.
theorem finishedIff (given s xs) :
    Build (library given) (encode s xs) ↔ Assemble given s xs := by
  have complete {x} (h : Build (library given) x) :
      ∃ t ys, Assemble given t ys ∧ x = encode t ys := by
    induction h with
    | take a => obtain ⟨t,ys,k,e⟩ := a; exact ⟨_,_,.seed k,e⟩
    | wait _ ih => obtain ⟨t,ys,k,rfl⟩ := ih; exact ⟨_,_,.wait k,advance t ys⟩
    | use _ _ l r =>
      obtain ⟨u,us,h₁,rfl⟩ := l
      obtain ⟨v,vs,h₂,rfl⟩ := r
      exact ⟨_,_,.use h₁ h₂,interact u v us vs⟩
  constructor
  · intro h
    obtain ⟨_,_,k,e⟩ := complete h
    obtain ⟨rfl,rfl⟩ := recover e
    exact k
  · intro h
    induction h with
    | seed k => exact .take ⟨_,_,k,rfl⟩
    | @wait t ys _ ih =>
      rw [← show τ (encode t ys) = encode t (ys ++ [vacant]) from advance t ys]
      exact .wait ih
    | use _ _ l r => rw [← interact]; exact .use l r

def Complete (stock : Category → Prop) := ∀ s xs, Build stock (encode s xs)

theorem exactLibrary (given) : Complete (library given) ↔
    given false [] ∧ (∀ p, p ≠ vacant → ∃ s, given s [p]) :=
  Iff.trans ⟨fun h s xs => (finishedIff _ _ _).mp (h s xs),
    fun h s xs => (finishedIff _ _ _).mpr (h s xs)⟩ (finishedBasis given)

-- Any stock, including arbitrary trees, needs three different origins.
theorem origins {stock} (h : Complete stock) :
    ∀ p, p ≠ joint → ∃ x, stock x ∧ content x = p := by
  intro p ne
  have source (u v) : join u v = p → u = p ∨ v = p := by
    revert ne
    rcases p with ⟨a,b⟩
    rcases u with ⟨c,d⟩
    rcases v with ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  have step {y} (k : Build stock y) : content y = p → ∃ x, stock x ∧ content x = p := by
    induction k with
    | take a => exact fun e => ⟨_,a,e⟩
    | wait _ ih => rw [time]; exact ih
    | use _ _ l r => rw [combine]; exact fun e => (source _ _ e).elim l r
  apply step (h true [p])
  rw [observe]
  exact Prod.ext (Bool.or_false _) (Bool.or_false _)

-- The negative sign, an untimed lift and an untimed copy suffice.
-- This is minimum even among arbitrary constants, by origins.
def loose (x : Category) :=
  x = refute ∨ x = pile construct ∨ x = parallel construct construct

theorem looseComplete : Complete loose := by
  have minus : Build loose refute := .take (.inl rfl)
  have plus : Build loose construct := .use minus minus
  have up : Build loose (pile construct) := .take (.inr (.inl rfl))
  have fork : Build loose (parallel construct construct) := .take (.inr (.inr rfl))
  have rest : Build loose (tick construct) := .wait plus
  intro s xs
  induction xs with
  | nil => cases s; exact minus; exact plus
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b
    · exact .use rest ih
    · exact .use fork (.use rest ih)
    · exact .use up (.use rest ih)
    · exact .use up (.use fork (.use rest ih))

-- Within a finished history evolution itself is right action by a vacuum.
theorem vacuumRight (s xs) :
    act (encode s xs) (encode true [vacant]) = τ (encode s xs) := by
  rw [interact,advance]
  cases s <;> rfl

-- A collision for the observer, not for the Unfolder.
theorem simultaneous (s t) :
    let earlier := act (encode s [spin]) (encode t [field])
    let together := encode (s == t) [joint]
    content earlier = content together ∧ earlier ≠ together ∧
      height earlier = 2 ∧ height together = 1 := by
  cases s <;> cases t <;> exact ⟨rfl,(fun e => by cases e),rfl,rfl⟩

end N.Content.History

/-! ### What if superposition is the only operation?

Remove the external clock. Four constants suffice, but they are a sign,
a tick and the two untimed features. The action cannot create a new tick
or discard an existing feature. This gives a lower bound for any stock
of finite N trees.
-/
namespace N.Content.History
open Category Vocabulary

inductive Apply (stock : Category → Prop) : Category → Prop
  | take {x} : stock x → Apply stock x
  | use {x y} : Apply stock x → Apply stock y → Apply stock (act x y)

def four (x : Category) := loose x ∨ x = tick construct

theorem fourSuffice (s xs) : Apply four (encode s xs) := by
  have minus : Apply four refute := .take (.inl (.inl rfl))
  have plus : Apply four construct := .use minus minus
  have up : Apply four (pile construct) := .take (.inl (.inr (.inl rfl)))
  have fork : Apply four (parallel construct construct) := .take (.inl (.inr (.inr rfl)))
  have rest : Apply four (tick construct) := .take (.inr rfl)
  induction xs with
  | nil => cases s; exact minus; exact plus
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b
    · exact .use rest ih
    · exact .use fork (.use rest ih)
    · exact .use up (.use rest ih)
    · exact .use up (.use fork (.use rest ih))

private theorem quiet (x) : Unticked x ∨ ¬Unticked x := by
  induction x with
  | construct | refute => exact .inl trivial
  | tick => exact .inr id
  | pile _ ih => exact ih
  | parallel _ _ l r | sequence _ _ l r =>
    rcases l with a|a
    · rcases r with b|b
      · exact .inl ⟨a,b⟩
      · exact .inr (fun h => b h.2)
    · exact .inr (fun h => a h.1)

-- These four requirements on the source are pairwise disjoint.
theorem fourNeeded {stock} (h : ∀ s xs, Apply stock (encode s xs)) :
    (∃ x, stock x ∧ content x = vacant ∧ Unticked x) ∧
    (∃ x, stock x ∧ content x = vacant ∧ ¬Unticked x) ∧
    (∃ x, stock x ∧ content x = spin) ∧ (∃ x, stock x ∧ content x = field) := by
  have clear {a b} (e : content (act a b) = vacant) :
      content a = vacant ∧ content b = vacant := by
    rw [combine] at e
    have f : ∀ i j k l : Bool, join (i,j) (k,l) = vacant →
        (i,j) = vacant ∧ (k,l) = vacant := by decide
    exact f _ _ _ _ e
  have seed {x} (m : Apply stock x) : Signs x → content x = vacant →
      ∃ a, stock a ∧ content a = vacant ∧ Unticked a := by
    have empty {a} (sg : Signs a) : Unticked a := by
      induction a with
      | construct | refute => trivial
      | sequence _ _ l r => exact ⟨l sg.1,r sg.2⟩
      | _ => exact False.elim sg
    induction m with
    | take k => exact fun sg e => ⟨_,k,e,empty sg⟩
    | use _ _ l _ => exact fun sg e => l (signsAct sg).1 (clear e).1
  have clock {x} (m : Apply stock x) : content x = vacant → ¬Unticked x →
      ∃ a, stock a ∧ content a = vacant ∧ ¬Unticked a := by
    induction m with
    | take k => exact fun e t => ⟨_,k,e,t⟩
    | @use a b _ _ l r =>
      intro e t
      rcases quiet a with p|p
      · exact r (clear e).2 (fun q => t (p.apply q))
      · exact l (clear e).1 p
  have comp : Complete stock := by
    intro s xs
    have convert {a} (m : Apply stock a) : Build stock a := by
      induction m with
      | take k => exact .take k
      | use _ _ l r => exact .use l r
    exact convert (h s xs)
  exact ⟨seed (h false []) trivial rfl,clock (h true [vacant]) rfl id,
    origins comp spin (by decide),origins comp field (by decide)⟩

-- In this fragment every fork repeats the same input. The two clocks
-- and these four constants do not recover arbitrary independent branches.
def uniformFork : Category → Prop
  | construct | refute => True
  | pile x | tick x => uniformFork x
  | parallel x y => x = y ∧ uniformFork x
  | sequence _ _ => False

theorem fragment {x} (h : Build four x) : uniformFork x := by
  have sign {a} (u : uniformFork a) : uniformFork (dual a) := by
    induction a with
    | construct | refute => trivial
    | tick _ l | pile _ l => exact l u
    | parallel _ _ l _ => exact ⟨congrArg dual u.1,l u.2⟩
    | sequence => exact False.elim u
  have action {a b} (u : uniformFork a) (v : uniformFork b) : uniformFork (act a b) := by
    induction a with
    | construct => exact v
    | refute => exact sign v
    | pile _ l | tick _ l => exact l u
    | parallel _ _ l _ => exact ⟨congrArg (fun x => act x b) u.1,l u.2⟩
    | sequence => exact False.elim u
  induction h with
  | take k => rcases k with (rfl|rfl|rfl)|rfl <;> first | trivial | exact ⟨rfl,trivial⟩
  | use _ _ l r => exact action l r
  | @wait a k ih =>
    clear k
    induction a with
    | construct | refute => trivial
    | tick _ l | pile _ l => exact l ih
    | parallel _ _ l _ => exact ⟨congrArg τ ih.1,l ih.2⟩
    | sequence => exact False.elim ih

theorem fragmentIff (x) : Apply four x ↔ uniformFork x := by
  constructor
  · intro h
    apply fragment
    induction h with
    | take k => exact .take k
    | use _ _ l r => exact .use l r
  intro h
  have minus : Apply four refute := .take (.inl (.inl rfl))
  induction x with
  | construct => exact .use minus minus
  | refute => exact minus
  | tick _ l => exact .use (.take (.inr rfl)) (l h)
  | pile _ l => exact .use (.take (.inl (.inr (.inl rfl)))) (l h)
  | parallel a b l _ =>
    rw [← h.1]
    exact .use (.take (.inl (.inr (.inr rfl)))) (l h.2)
  | sequence => exact False.elim h

theorem tradeClock (x) : Apply four x ↔ Build loose x := by
  constructor
  · intro h
    induction h with
    | use _ _ l r => exact .use l r
    | take k =>
      rcases k with a|rfl
      · exact .take a
      · have minus : Build loose refute := .take (.inl rfl)
        exact .wait (.use minus minus)
  · intro h
    apply (fragmentIff x).mpr
    apply fragment
    induction h with
    | take k => exact .take (.inl k)
    | wait _ ih => exact .wait ih
    | use _ _ l r => exact .use l r

theorem independentBranches : ¬Build four (parallel construct refute) :=
  fun h => Category.noConfusion (fragment h).1

end N.Content.History

/-! ### A compass from possible continuations

A prefix stands for all of its possible results under superposition.
Allow *any* tree as the argument, including sequences. Persistence means
each result still possible later was already possible earlier. We ask
which individual edges are needed to give exactly this comparison.
-/
namespace N.Content.History
open Category FTN.Transport

abbrev Record := List Profile
theorem appendEmpty (xs : Record) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem associate (xs ys zs : Record) : xs ++ ys ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem lengthSum {xs ys : Record} : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

def possible (xs : Record) (z : Category) := ∃ x, act (encode true xs) x = z
def refines (xs ys : Record) := ∀ z, possible ys z → possible xs z

theorem wrapAction (p x y) : act (wrap p x) y = wrap p (act x y) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

theorem irrespective (xs z) :
    (∃ x, act (encode false xs) x = z) ↔ possible xs z := by
  have eq (x) : act (encode false xs) x = act (encode true xs) (dual x) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      rw [encode,encode,wrapAction,wrapAction,ih]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨dual x,(eq x).symm⟩
  · rintro ⟨x,rfl⟩; exact ⟨dual x,by rw [eq,involution]⟩

theorem appendAction (xs ys : Record) (x) :
    act (encode true (xs ++ ys)) x = act (encode true xs) (act (encode true ys) x) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change act (wrap p (encode true (xs ++ ys))) x =
        act (wrap p (encode true xs)) (act (encode true ys) x)
    rw [wrapAction,wrapAction,ih]

-- Test inclusion with a single terminal. A mismatching shell cannot
-- be hidden by choosing an exotic argument.
theorem continuation (xs ys : Record) :
    refines xs ys ↔ ∃ zs, ys = xs ++ zs := by
  constructor
  · intro f
    have here : possible ys (encode true ys) :=
      ⟨construct,(interact true true ys []).trans (congrArg (encode true) (appendEmpty _))⟩
    obtain ⟨u,eq⟩ := f _ here
    clear f here
    induction xs generalizing ys with
    | nil => exact ⟨ys,rfl⟩
    | cons p xs ih =>
      rw [encode,wrapAction] at eq
      cases ys with
      | nil =>
        rcases p with ⟨a,b⟩; cases a <;> cases b <;> cases eq
      | cons q ys =>
        obtain ⟨rfl,e⟩ := peel eq
        obtain ⟨zs,rfl⟩ := ih ys e
        exact ⟨zs,rfl⟩
  · rintro ⟨zs,rfl⟩ _ ⟨u,rfl⟩
    exact ⟨_,(appendAction xs zs u).symm⟩

-- The step rule follows from inclusion, without first specifying a clock.
def commitShell (xs ys : Record) := ∃ p, ys = xs ++ [p]

theorem reachShell (xs ys) : Reach commitShell xs ys ↔ refines xs ys := by
  constructor
  · intro path
    induction path with
    | here => exact fun _ h => h
    | @step y z _ step ih =>
      obtain ⟨p,rfl⟩ := step
      exact fun _ h => ih _ ((continuation y _).mpr ⟨[p],rfl⟩ _ h)
  · intro h
    obtain ⟨zs,rfl⟩ := (continuation xs ys).mp h
    clear h
    induction zs generalizing xs with
    | nil => rw [appendEmpty]; exact .here
    | cons p zs ih =>
      have start : Reach commitShell xs (xs ++ [p]) := .step .here ⟨p,rfl⟩
      have t := start.trans (ih (xs ++ [p]))
      rw [associate] at t
      exact t

theorem rank {xs ys} (r : refines xs ys) :
    xs = ys ∨ xs.length < ys.length := by
  obtain ⟨zs,rfl⟩ := (continuation xs ys).mp r
  cases zs with
  | nil => exact .inl (appendEmpty _).symm
  | cons p zs =>
    right
    rw [lengthSum,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_add_right _ _)

theorem covers (xs ys) : commitShell xs ys → Cover commitShell xs ys := by
  rintro ⟨p,rfl⟩
  have step : (xs ++ [p]).length = xs.length + 1 := lengthSum
  refine ⟨.step .here ⟨p,rfl⟩,fun e => Nat.succ_ne_self _
    (step.symm.trans (congrArg List.length e.symm)),?_⟩
  intro zs l r
  rcases rank ((reachShell _ _).mp l) with e|lt
  · exact .inl e.symm
  rcases rank ((reachShell _ _).mp r) with e|gt
  · exact .inr e
  · rw [step] at gt
    exact False.elim (Nat.not_le_of_gt gt lt)

theorem leastShell {R : Record → Record → Prop}
    (h : ∀ a b, Reach R a b ↔ refines a b) : Least R commitShell := by
  have same : Presents R commitShell := fun x y => (h x y).trans (reachShell x y).symm
  exact ⟨same,fun _ t x y edge =>
    (covers x y edge).forced (fun a b => (same a b).symm.trans (t a b))⟩

-- A single rule with four possible arguments. The successor is unique
-- once the argument is fixed, and every presentation must include all four.
theorem compulsory {R : Record → Record → Prop}
    (h : ∀ a b, Reach R a b ↔ refines a b) (xs) (p : Profile) : R xs (xs ++ [p]) :=
  (leastShell h).2 R (fun _ _ => Iff.rfl) _ _ ⟨p,rfl⟩

theorem progressIsNotEnough :
    [spin].length < [field,field].length ∧ ¬ refines [spin] [field,field] := by
  refine ⟨by decide,fun e => ?_⟩
  obtain ⟨zs,eq⟩ := (continuation _ _).mp e
  cases eq

end N.Content.History

/-! ### Which uniform operation respects every settled bit?

Allow a common continuation to be substituted at the leaves of an arbitrary
tree, retaining sequences. Any yes/no question about the resulting tree
has either one or two possible answers. Require that a settled question
cannot reopen. No branch law, clock, cost function or unit of time enters
this requirement.
-/
namespace N.Futures
open Category

def openBit (a : Category) (p : Category → Bool) :=
  ∃ x y, p (graft a x) ≠ p (graft a y)

def before (a b : Category) := ∀ p, openBit b p → openBit a p

private def matchesTree : Category → Category → Bool
  | construct => fun
    | construct => true
    | refute | pile _ | tick _ | parallel _ _ | sequence _ _ => false
  | refute => fun
    | refute => true
    | construct | pile _ | tick _ | parallel _ _ | sequence _ _ => false
  | pile a => fun
    | pile c => matchesTree a c
    | construct | refute | tick _ | parallel _ _ | sequence _ _ => false
  | tick a => fun
    | tick c => matchesTree a c
    | construct | refute | pile _ | parallel _ _ | sequence _ _ => false
  | parallel a b => fun
    | parallel c d => matchesTree a c && matchesTree b d
    | construct | refute | pile _ | tick _ | sequence _ _ => false
  | sequence a b => fun
    | sequence c d => matchesTree a c && matchesTree b d
    | construct | refute | pile _ | tick _ | parallel _ _ => false

private theorem self (x) : matchesTree x x = true := by
  have bothTrue {a b : Bool} (e : a = true) (h : b = true) : (a && b) = true := by
    rw [e,h]; rfl
  induction x with
  | construct | refute => rfl
  | pile _ h | tick _ h => exact h
  | parallel _ _ l r | sequence _ _ l r => exact bothTrue l r

private theorem hit {a b} (e : matchesTree a b = true) : a = b := by
  induction a generalizing b with
  | construct | refute => cases b <;> first | rfl | cases e
  | pile x ih => cases b <;> first | cases e | exact congrArg pile (ih e)
  | tick x ih => cases b <;> first | cases e | exact congrArg tick (ih e)
  | parallel x y l r | sequence x y l r =>
    cases b <;> try cases e
    have pair : ∀ u v : Bool, (u && v) = true → u = true ∧ v = true := by decide
    rename_i c d
    change (matchesTree x c && matchesTree y d) = true at e
    obtain ⟨u,v⟩ := pair _ _ e
    first | exact paired parallel (l u) (r v) | exact paired sequence (l u) (r v)

-- The two completions are distinct even for a self-dual tree.
private theorem openHere (b) : openBit b (matchesTree b) := by
  refine ⟨construct,refute,fun e => ?_⟩
  rw [graftUnit,self] at e
  exact Category.noConfusion (Vocabulary.graftCancel b ((graftUnit b).trans (hit e.symm)))

-- One computable question per target suffices.
theorem extension (a b) : before a b ↔ ∃ c, b = graft a c := by
  constructor
  · intro h
    obtain ⟨x,y,ne⟩ := h _ (openHere b)
    cases u : matchesTree b (graft a x) with
    | true => exact ⟨x,hit u⟩
    | false =>
      cases v : matchesTree b (graft a y) with
      | true => exact ⟨y,hit v⟩
      | false => exact (ne (u.trans v.symm)).elim
  · rintro ⟨c,rfl⟩ p ⟨x,y,ne⟩
    rw [graftAssoc,graftAssoc] at ne
    exact ⟨_,_,ne⟩

def Causal (f : Category → Category) := ∀ x, before x (f x)

-- Two probes suffice even though the continuation may initially depend on x.
private def fork := parallel construct construct
private def pair := sequence fork (pile construct)

theorem probes {f} (h : Definable f) :
    (before pair (f pair) ∧ before fork (f fork)) ↔ ∃ n, ∀ x, f x = advance n x := by
  constructor
  · rintro ⟨s,p⟩
    obtain ⟨a,e⟩ := (extension _ _).mp s
    obtain ⟨b,d⟩ := (extension _ _).mp p
    have hs : seqHead (f pair) := e.symm ▸ (show seqHead (graft pair a) from trivial)
    have hp : ¬seqHead (f fork) := d.symm ▸ (show ¬seqHead (graft fork b) from id)
    obtain ⟨_,n,o|o⟩ := Express.tracks h (x := fun _ => pair) (y := fun _ => fork)
      (fun _ m => m.1) hs hp
    · exact ⟨n,fun x => o (fun _ => x)⟩
    · have w : dual (advance n pair) = graft pair a := (o (fun _ => pair)).symm.trans e
      rw [← graftAdvance] at w
      exact Category.noConfusion (sequence.inj w).1
  · rintro ⟨n,e⟩
    have t (x) := (extension x (f x)).mpr ⟨_,(e x).trans (graftAdvance x n).symm⟩
    exact ⟨t pair,t fork⟩

theorem powers {f} (h : Definable f) : Causal f ↔ ∃ n, ∀ x, f x = advance n x := by
  constructor
  · intro c
    exact (probes h).mp ⟨c pair,c fork⟩
  · rintro ⟨n,e⟩ x
    exact (extension _ _).mpr ⟨_,(e x).trans (graftAdvance x n).symm⟩

theorem branches {f} (h : Definable f) : Causal f ↔ Preserves (unary f) :=
  (powers h).trans (forwardPowers h).symm

-- Every factor must satisfy the same observation law.
def Elementary (f : Category → Category) :=
  Definable f ∧ Causal f ∧ ¬ Identity f ∧
  ∀ a b, Definable a → Causal a → Definable b → Causal b →
    (∀ x, f x = a (b x)) → Identity a ∨ Identity b

theorem oneStep {f} (h : Definable f) : Elementary f ↔ ∀ x, f x = τ x := by
  refine Iff.trans ?_ (fundamentalEvolution h)
  constructor
  · rintro ⟨_,c,ne,atom⟩
    exact ⟨(branches h).mp c,ne,fun a b p q =>
      atom a b p.1 ((branches p.1).mpr p.2) q.1 ((branches q.1).mpr q.2)⟩
  · rintro ⟨p,ne,atom⟩
    exact ⟨h,(branches h).mpr p,ne,fun a b da ca db cb =>
      atom a b ⟨da,(branches da).mp ca⟩ ⟨db,(branches db).mp cb⟩⟩

theorem strict (x) : before x (τ x) ∧ ¬before (τ x) x := by
  refine ⟨(extension _ _).mpr ⟨_,(graftStep x).symm⟩,fun e => ?_⟩
  obtain ⟨c,b⟩ := (extension _ _).mp e
  rw [← graftStep,graftAssoc] at b
  exact Category.noConfusion (Vocabulary.graftCancel x ((graftUnit x).trans b))

-- Causal comparison restricted to finished histories is exactly the
-- comparison by available results under the existing N superposition.
open N.Content.History

theorem onHistories (xs ys : Record) :
    before (encode true xs) (encode true ys) ↔ refines xs ys := by
  have plain (zs : Record) : Plain (encode true zs) := by
    induction zs with
    | nil => trivial
    | cons p zs ih =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> first | exact ih | exact And.intro ih ih
  refine (extension _ _).trans ?_
  constructor
  · rintro ⟨c,e⟩ z ⟨u,rfl⟩
    refine ⟨graft c u,?_⟩
    rw [← graftPlain (plain xs),← graftPlain (plain ys),← graftAssoc,← e]
  · intro h
    obtain ⟨zs,rfl⟩ := (continuation _ _).mp h
    exact ⟨encode true zs,((graftPlain (plain xs) _).trans (interact true true xs zs)).symm⟩

theorem minimalRule {R : Record → Record → Prop}
    (h : ∀ a b, FTN.Transport.Reach R a b ↔ before (encode true a) (encode true b)) :
    FTN.Transport.Least R commitShell :=
  leastShell fun a b => (h a b).trans (onHistories a b)

-- The other end of the clock reopens a question even on the smallest pile.
theorem headFails : ¬ before (pile construct) (tick (pile construct)) := by
  intro e
  obtain ⟨x,k⟩ := (extension _ _).mp e
  cases k

end N.Futures

/-! ### Information in a complete shell history

Fix an arbitrary earlier history. How many yes/no measurements distinguish
all continuations with n more shells? The probes may inspect the entire
unfolded tree. In particular they need not be presence tests. -/
namespace N.Content.History.Bits
open N.Category FTN.Stages FTN.Erasure

def Fits (domain : Category → Prop) (k : Nat) :=
  ∃ probe : Rooms k → Category → Bool,
    ∀ x y, domain x → domain y → (∀ i, probe i x = probe i y) → x = y

private theorem code {domain : Category → Prop} {m : Nat}
    (put : (Rooms m → Bool) → Category) (get : Category → Rooms m → Bool)
    (valid : ∀ b, domain (put b)) (full : ∀ b i, get (put b) i = b i)
    (exactRead : ∀ x y, domain x → domain y → (∀ i, get x i = get y i) → x = y) (k : Nat) : Fits domain k ↔ m ≤ k := by
  obtain ⟨p,w,sep,back⟩ := binaryTable m
  constructor
  · rintro ⟨test,h⟩
    let f (r : Rooms (2^m)) := put (fun i => p i r)
    have fit : 2^m ≤ 2^k := by
      apply (binaryMinimum _ _).mp
      refine ⟨fun i r => test i (f r),fun x y eq => sep x y fun i => ?_⟩
      have t : f x = f y := h _ _ (valid _) (valid _) eq
      exact (full (fun j => p j x) i).symm.trans
        ((congrArg (fun z => get z i) t).trans (full (fun j => p j y) i))
    apply Nat.le_of_not_gt
    intro lt
    have more : 2^k < 2^(k+1) := by
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    exact Nat.not_le_of_lt more (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt) fit)
  · intro le
    obtain ⟨test,h⟩ := (binaryMinimum (2^m) k).mpr (Nat.pow_le_pow_right (by decide) le)
    refine ⟨fun i x => test i (w (get x)),fun x y hx hy eq => ?_⟩
    have e : w (get x) = w (get y) := h _ _ eq
    have agree (i) : get x i = get y i :=
      (back _ _).symm.trans ((congrArg (p i) e).trans (back _ _))
    exact exactRead x y hx hy agree

-- none retains both signs. some s restricts to a fixed sign.
def signBits : Option Bool → Nat
  | none => 1
  | some _ => 0

def matchesSign (fixed : Option Bool) (s : Bool) : Prop :=
  match fixed with
  | none => True
  | some t => s = t

def after (prior : List Profile) (fixed : Option Bool) (n : Nat) (x : Category) :=
  ∃ s xs, matchesSign fixed s ∧ xs.length = n ∧ x = encode s (prior ++ xs)

private def untick : Category → Category
  | tick x => x
  | refute | construct | pile _ | parallel _ _ | sequence _ _ => construct

private def uncopy : Category → Bool × Category
  | parallel x _ => (true,untick x)
  | tick x => (false,x)
  | refute | construct | pile _ | sequence _ _ => (false,construct)

private def unpack : Category → Profile × Category
  | pile x => ((true,(uncopy x).1),(uncopy x).2)
  | tick x => ((false,false),x)
  | parallel x _ => ((false,true),untick x)
  | refute | construct | sequence _ _ => ((false,false),construct)

private theorem unpackWrap (p x) : unpack (wrap p x) = (p,x) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

private def stack : List Profile → Category → Category
  | [], x => x
  | p :: ps, x => wrap p (stack ps x)

private def strip : List Profile → Category → Category
  | [], x => x
  | _ :: ps, x => strip ps (unpack x).2

private theorem stackEncode (prior s xs) :
    stack prior (encode s xs) = encode s (prior ++ xs) := by
  induction prior with
  | nil => rfl
  | cons p ps ih => exact congrArg (wrap p) ih

private theorem stripStack (prior x) : strip prior (stack prior x) = x := by
  induction prior with
  | nil => rfl
  | cons p ps ih =>
    rw [stack,strip,unpackWrap]
    exact ih

private def width (fixed : Option Bool) : Nat → Nat
  | 0 => signBits fixed
  | n+1 => width fixed n + 2

private def put (fixed : Option Bool) : (n : Nat) → (Rooms (width fixed n) → Bool) → Category
  | 0, b => match fixed with
    | none => encode (b (.inl ())) []
    | some s => encode s []
  | n+1, b => wrap (b (.inl ()),b (.inr (.inl ())))
      (put fixed n (fun i => b (.inr (.inr i))))

private def get (fixed : Option Bool) : (n : Nat) → Category → Rooms (width fixed n) → Bool
  | 0, x, _ => N.Spin.sign x
  | n+1, x, i => match i with
    | .inl _ => (unpack x).1.1
    | .inr (.inl _) => (unpack x).1.2
    | .inr (.inr j) => get fixed n (unpack x).2 j

private theorem valid (fixed n b) : after [] fixed n (put fixed n b) := by
  induction n with
  | zero =>
    cases fixed with
    | none => exact ⟨b (.inl ()),[],trivial,rfl,rfl⟩
    | some s => exact ⟨s,[],rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,xs,hs,len,h⟩ := ih (fun i => b (.inr (.inr i)))
    let p := (b (.inl ()),b (.inr (.inl ())))
    exact ⟨s,p :: xs,hs,congrArg Nat.succ len,congrArg (wrap p) h⟩

private theorem full (fixed n b i) : get fixed n (put fixed n b) i = b i := by
  induction n with
  | zero =>
    cases fixed with
    | none =>
      rcases i with ⟨⟨⟩⟩|e
      · change get none 0 (encode (b (.inl ())) []) (.inl ()) = b (.inl ())
        cases h : b (.inl ()) <;> rfl
      · exact nomatch e
    | some _ => exact nomatch i
  | succ n ih =>
    rcases i with ⟨⟨⟩⟩|⟨⟨⟩⟩|i
    · rw [put,get,unpackWrap]
    · rw [put,get,unpackWrap]
    · rw [put,get,unpackWrap]; exact ih _ i

private theorem exactRead (fixed n s t xs ys) (hs : matchesSign fixed s) (ht : matchesSign fixed t)
    (hx : xs.length = n) (hy : ys.length = n)
    (eq : ∀ i, get fixed n (encode s xs) i = get fixed n (encode t ys) i) :
    encode s xs = encode t ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> try contradiction
    cases fixed with
    | none =>
      have e := eq (.inl ())
      cases s <;> cases t <;> first | rfl | cases e
    | some u =>
      have e : s = t := Eq.trans hs (Eq.symm ht)
      rw [e]
  | succ n ih =>
    cases xs <;> cases ys <;> try contradiction
    rename_i p xs q ys
    have e : p = q := by
      have a := eq (.inl ())
      have b := eq (.inr (.inl ()))
      simp only [encode,get,unpackWrap] at a b
      exact Prod.ext a b
    refine (congrArg (fun r => wrap r (encode s xs)) e).trans
      (congrArg (wrap q) (ih xs ys (Nat.succ.inj hx) (Nat.succ.inj hy) ?_))
    intro i
    have a := eq (.inr (.inr i))
    simp only [encode,get,unpackWrap] at a
    exact a

theorem capacity (prior fixed n k) :
    Fits (after prior fixed n) k ↔ 2*n + signBits fixed ≤ k := by
  have w : width fixed n = 2*n + signBits fixed := by
    induction n with
    | zero => exact (Nat.zero_add _).symm
    | succ n ih =>
      rw [width,ih,Nat.mul_succ,Nat.add_assoc,Nat.add_comm (signBits fixed),← Nat.add_assoc]
  rw [← w]
  refine code (fun b => stack prior (put fixed n b)) (fun x => get fixed n (strip prior x))
    ?_ ?_ ?_ k
  · intro b
    obtain ⟨s,xs,hs,len,h⟩ := valid fixed n b
    exact ⟨s,xs,hs,len,(congrArg (stack prior) h).trans (stackEncode prior s xs)⟩
  · intro b i
    rw [stripStack]
    exact full fixed n b i
  · rintro x y ⟨s,xs,hs,hx,rfl⟩ ⟨t,ys,ht,hy,rfl⟩ eq
    rw [← stackEncode,← stackEncode]
    apply congrArg (stack prior)
    apply exactRead fixed n s t xs ys hs ht hx hy
    intro i
    have e := eq i
    rw [← stackEncode,← stackEncode,stripStack,stripStack] at e
    exact e

theorem fixedSign (prior s n k) :
    Fits (after prior (some s) n) k ↔ 2*n ≤ k := capacity prior (some s) n k

theorem freeSign (prior n k) :
    Fits (after prior none n) k ↔ 2*n+1 ≤ k := capacity prior none n k

end N.Content.History.Bits

/-! ### What is erased by a known interaction?

Compare the full output of a fixed left action with its four-way reading.
The archived Compass (738f3c9:ToN/Kernel/Time.lean 999–1030) defines flow
by one scalar potential. Here the order comes from the existence of decoders.
-/
namespace N.Content.Compass
open Category FTN.Erasure

-- Undo the last tick on every leaf, preserving earlier ticks.
private def backTick (x y : Category) := match x with
  | construct => construct
  | refute => refute
  | tick _ | pile _ | sequence _ _ | parallel _ _ => tick y

private def back : Category → Category
  | construct => construct
  | refute => refute
  | pile x => pile (back x)
  | parallel x y => parallel (back x) (back y)
  | sequence x y => sequence (back x) (back y)
  | tick x => backTick x (back x)

theorem recoverTime : Recoverable τ id := by
  refine ⟨back,fun x => ?_⟩
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | parallel _ _ h k => exact paired parallel h k
  | sequence _ _ h k => exact paired sequence h k
  | tick x h =>
    have g : back (tick (τ x)) = tick (back (τ x)) := by cases x <;> rfl
    exact g.trans (congrArg tick h)

theorem cancelAction (a : Category) {x y} (e : act a x = act a y) : x = y := by
  induction a generalizing x y with
  | construct => exact e
  | refute => exact (involution x).symm.trans ((congrArg dual e).trans (involution y))
  | pile _ ih => exact ih (pile.inj e)
  | tick _ ih => exact ih (tick.inj e)
  | parallel _ _ ih _ => exact ih (parallel.inj e).1
  | sequence _ _ l r => exact r (l e)

def view (a x : Category) := content (act a x)
def flow (a b : Category) := Recoverable (view a) (view b)

-- The observation after b is computable from the observation after a
-- precisely when every feature imposed by a is also imposed by b.
theorem decoder (a b) : flow a b ↔ join (content a) (content b) = content b := by
  have zero (r) : view r construct = content r := by
    rw [view,combine]; exact Prod.ext (Bool.or_false _) (Bool.or_false _)
  constructor
  · rintro ⟨read,h⟩
    have e : view a construct = view a a := by
      rw [zero,view,combine]; exact Prod.ext (Bool.or_self _).symm (Bool.or_self _).symm
    have g := (h a).symm.trans ((congrArg read e.symm).trans (h construct))
    rw [zero,view,combine] at g
    exact (Prod.ext (Bool.or_comm _ _) (Bool.or_comm _ _)).trans g
  · intro e
    refine ⟨fun p => join (content b) p,fun x => ?_⟩
    rw [view,view,combine,combine]
    have order (u v w : Profile) : join v (join u w) = join (join u v) w := by
      have bit : ∀ i j k : Bool, (j || (i || k)) = ((i || j) || k) := by decide
      exact Prod.ext (bit _ _ _) (bit _ _ _)
    exact (order _ _ _).trans (congrArg (fun u => join u (content x)) e)

-- Equivalently, b can be reached by one interaction at the level of profiles.
theorem reach (a b) : flow a b ↔ ∃ r, content (act a r) = content b := by
  refine (decoder _ _).trans ⟨fun h => ⟨b,(combine a b).trans h⟩,?_⟩
  rintro ⟨r,h⟩
  rw [← h,combine]
  have bit : ∀ i j : Bool, (i || (i || j)) = (i || j) := by decide
  exact Prod.ext (bit _ _) (bit _ _)

-- All the persistence tests together give the same preorder. The two
-- coordinate tests suffice, and a single totally ordered scale cannot.
theorem potentials (a b) :
    flow a b ↔ ∀ p, Test p → p a = true → p b = true := by
  constructor
  · intro f p h e
    obtain ⟨r,k⟩ := (reach _ _).mp f
    rw [← (distinguishIff _ _).mpr k p h,h.interaction,e]
    rfl
  · intro m
    have bit : ∀ i j : Bool, (i = true → j = true) → (i || j) = j := by decide
    exact (decoder _ _).mpr (Prod.ext (bit _ _ (m _ first)) (bit _ _ (m _ second)))

theorem twoScales (a b) :
    flow a b ↔ ((content a).1 = true → (content b).1 = true) ∧
               ((content a).2 = true → (content b).2 = true) := by
  refine (decoder a b).trans ?_
  have bit : ∀ i j : Bool, (i || j) = j ↔ (i = true → j = true) := by decide
  exact ⟨fun h => ⟨(bit _ _).mp (congrArg Prod.fst h),(bit _ _).mp (congrArg Prod.snd h)⟩,
    fun h => Prod.ext ((bit _ _).mpr h.1) ((bit _ _).mpr h.2)⟩

theorem noSingleScale {S : Type} (le : S → S → Prop) (total : ∀ i j, le i j ∨ le j i)
    (φ : Category → S) : ¬ ∀ a b, flow a b ↔ le (φ a) (φ b) := by
  intro law
  let a := pile construct
  let b := parallel construct construct
  rcases total (φ a) (φ b) with l | r
  · exact Bool.noConfusion ((potentials a b).mp ((law a b).mpr l) _ first rfl)
  · exact Bool.noConfusion ((potentials b a).mp ((law b a).mpr r) _ second rfl)

-- Count original profiles, not trees. Each set bit overwrites a bit of
-- the input profile. All nonempty fibers have exactly the same size.
def bits (p : Profile) := p.1.toNat + p.2.toNat
def erased (a : Category) := bits (content a)

def fiber (p x : Profile) : Nat :=
  let hit y := (join p x == join p y).toNat
  hit (false,false) + hit (true,false) + hit (false,true) + hit (true,true)

theorem ambiguity (a x : Category) :
    fiber (content a) (content x) = 2 ^ erased a := by
  have count : ∀ i j k l : Bool, fiber (i,j) (k,l) = 2 ^ bits (i,j) := by decide
  exact count _ _ _ _

-- The order fixes the number of erased bits without choosing a potential.
-- A step erases another bit only for a feature that was still observable.
def extra (a b : Category) :=
  bits (!(content a).1 && (content b).1, !(content a).2 && (content b).2)

theorem balance (a b) : erased (act a b) = erased a + extra a b := by
  rw [erased,combine]
  have law : ∀ i j k l : Bool,
      bits (join (i,j) (k,l)) = bits (i,j) + bits (!i && k,!j && l) := by decide
  exact law _ _ _ _

theorem irreversible (a b) :
    flow a (act a b) ∧ (¬ flow (act a b) a ↔ erased a < erased (act a b)) := by
  refine ⟨(reach _ _).mpr ⟨b,rfl⟩,?_⟩
  have test : ∀ i j k l : Bool, join (join (i,j) (k,l)) (i,j) ≠ (i,j) ↔
      bits (i,j) < bits (join (i,j) (k,l)) := by decide
  refine Iff.trans (not_congr (decoder _ _)) ?_
  rw [erased,erased,combine]
  exact test _ _ _ _

-- A tick strictly advances time, even with no observable erasure.
theorem advancement (a) :
    height (τ a) = (height a).succ ∧ erased (τ a) = erased a ∧ flow a (τ a) ∧ flow (τ a) a := by
  have e : join (content a) (content a) = content a := Prod.ext (Bool.or_self _) (Bool.or_self _)
  exact ⟨progress _,congrArg bits (time a),
    (decoder _ _).mpr (by rw [time]; exact e),(decoder _ _).mpr (by rw [time]; exact e)⟩

-- Conversely, the feature imposed by a pile erases a bit at unchanged height.
theorem erasureWithoutTick :
    ∃ a b, height a = height b ∧ erased a < erased b ∧ flow a b ∧ ¬ flow b a :=
  ⟨construct,pile construct,rfl,by decide,(decoder _ _).mpr rfl,
    fun h => Bool.noConfusion ((potentials _ _).mp h _ first rfl)⟩

-- On shell histories, combining with a known history is lossless.
-- The observation of its output can still lose both input features.
theorem histories (s : Bool) (xs : List Profile) :
    (∀ t u ys zs, act (History.encode s xs) (History.encode t ys) =
                   act (History.encode s xs) (History.encode u zs) → t = u ∧ ys = zs) ∧
    (∀ t ys, view (History.encode s xs) (History.encode t ys) =
      join (History.summary xs) (History.summary ys)) ∧
    erased (History.encode s xs) = bits (History.summary xs) := by
  refine ⟨fun _ _ _ _ e => History.recover (cancelAction _ e),?_,congrArg bits (History.observe _ _)⟩
  intro t ys
  rw [view,combine,History.observe,History.observe]

end N.Content.Compass

namespace N.Content.Compass
open FTN.Stages

-- The exact extra storage needed to recover an arbitrary input profile.
-- Allow any binary questions, including ones mixing the two coordinates.
def Restores (p : Profile) (k : Nat) :=
  ∃ ask : Rooms k → Profile → Bool,
    ∀ x y, join p x = join p y → (∀ i, ask i x = ask i y) → x = y

theorem minimum (p : Profile) (k : Nat) : Restores p k ↔ bits p ≤ k := by
  cases k with
  | zero =>
    constructor
    · rintro ⟨ask,h⟩
      have e : p = (false,false) := h _ _
        (Prod.ext ((Bool.or_self _).trans (Bool.or_false _).symm)
          ((Bool.or_self _).trans (Bool.or_false _).symm)) (fun i => nomatch i)
      rw [e]; exact Nat.le_refl _
    · intro h
      have e : ∀ a b : Bool, bits (a,b) ≤ 0 → (a,b) = (false,false) := by decide
      have zero : p = (false,false) := e _ _ h
      rw [zero]
      exact ⟨(fun i => nomatch i),fun _ _ eq _ => eq⟩
  | succ k =>
    cases k with
    | zero =>
      constructor
      · rintro ⟨ask,h⟩
        have no : p ≠ (true,true) := by
          intro e
          rw [e] at h
          let bit := ask (.inl ())
          have inj (x y) (eq : bit x = bit y) : x = y := by
            apply h x y rfl
            rintro (⟨⟩|i)
            · exact eq
            · exact nomatch i
          have pigeon : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
          rcases pigeon (bit (false,false)) (bit (true,false)) (bit (false,true)) with g|g|g
          · exact Bool.noConfusion (congrArg Prod.fst (inj _ _ g))
          · exact Bool.noConfusion (congrArg Prod.snd (inj _ _ g))
          · exact Bool.noConfusion (congrArg Prod.fst (inj _ _ g))
        have small : ∀ a b : Bool, (a,b) ≠ (true,true) → bits (a,b) ≤ 1 := by decide
        exact small _ _ no
      · intro h
        refine ⟨fun _ x => if p.1 then x.1 else x.2,fun x y eq c => ?_⟩
        have one : ∀ a b i j m n : Bool, bits (a,b) ≤ 1 →
            join (a,b) (i,j) = join (a,b) (m,n) →
            (if a then i else j) = (if a then m else n) → (i,j) = (m,n) := by decide
        exact one _ _ _ _ _ _ h eq (c (.inl ()))
    | succ k =>
      have pair : ∀ a b : Bool, bits (a,b) ≤ 2 := by decide
      refine ⟨fun _ => Nat.le_trans (pair _ _) (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.zero_le _))),fun _ => ?_⟩
      exact ⟨fun i => Sum.elim (fun _ => Prod.fst) (fun _ => Prod.snd) i,
        fun _ _ _ eq => Prod.ext (eq (.inl ())) (eq (.inr (.inl ())))⟩

end N.Content.Compass

/-! ### Two ends of the structural clock

A translation at one end commutes with substitution at the other end.
No restriction to expressions, signs or even single-branch trees is built
into that condition. Test the translation on the positive empty state and
on its own output. How much tick count does the second application add?
-/
namespace ToN.Clock
open N N.Category N.Content FTN

def width : Category → Nat
  | construct | refute => 1
  | pile x | tick x => width x
  | parallel x y | sequence x y => width x + width y

theorem wide (x) : 0 < width x := by
  induction x with
  | construct | refute => exact Nat.zero_lt_succ _
  | pile _ h | tick _ h => exact h
  | parallel a b h _ | sequence a b h _ => exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem dualCost (x) : ticks (dual x) = ticks x := by
  induction x with
  | construct | refute => rfl
  | tick _ h => exact congrArg Nat.succ h
  | pile _ h => exact h
  | parallel _ _ p q => exact (congr (congrArg (fun (u v : Nat) => u+v) p) q).trans rfl
  | sequence _ _ p q => exact (congr (congrArg (fun (u v : Nat) => u+v) q) p).trans (Nat.add_comm _ _)

theorem cost (x y) : ticks (graft x y) = ticks x + ticks y * width x := by
  induction x with
  | construct => exact ((Nat.zero_add _).trans (Nat.mul_one _)).symm
  | refute => exact (dualCost y).trans ((Nat.zero_add _).trans (Nat.mul_one _)).symm
  | pile _ h => exact h
  | tick a h => exact (congrArg Nat.succ h).trans (Nat.succ_add _ _).symm
  | parallel a b p q | sequence a b p q =>
    refine (congr (congrArg (fun (u v : Nat) => u+v) p) q).trans ?_
    change _ = ticks a + ticks b + ticks y * (width a + width b)
    rw [Nat.mul_add, Nat.add_add_add_comm]

-- Left and right translations. Right translations are exactly the
-- branch-preserving maps commuting with all superpositions.
def Left (f : Category → Category) :=
  ∀ x y, f (graft x y) = graft (f x) y

def Right (f : Category → Category) :=
  ∀ x y, f (graft x y) = graft x (f y)

variable {f : Category → Category}

theorem leftIff : Left f ↔ ∀ x, f x = graft (f construct) x := by
  constructor
  · exact fun h x => h construct x
  · intro e x y; rw [e,e x,graftAssoc]

theorem rightIff : Right f ↔ ∀ x, f x = graft x (f construct) := by
  constructor
  · intro h x; exact (congrArg f (graftUnit x).symm).trans (h x construct)
  · intro e x y; rw [e,e y,graftAssoc]

theorem rightAction : Right f ↔
    Preserves (unary f) ∧ ∀ r x, f (act r x) = act r (f x) :=
  rightIff.trans (uniformChanges f).symm

theorem center : Left f ∧ Right f ↔ Identity f := by
  constructor
  · rintro ⟨l,r⟩
    have commute (x) := ((leftIff.mp l) x).symm.trans ((rightIff.mp r) x)
    have unit : f construct = construct := by
      generalize f construct = b at commute ⊢
      cases b with
      | construct => rfl
      | refute => exact Category.noConfusion (sequence.inj (commute (sequence construct refute))).1
      | tick _ => exact Category.noConfusion (commute (pile construct))
      | _ => exact Category.noConfusion (commute (tick construct))
    intro x; rw [leftIff.mp l,unit]; rfl
  · intro e
    constructor <;> intro x y <;> rw [e,e]

theorem repeated (h : Left f ∨ Right f) :
    ticks (f (f construct)) = ticks (f construct) + ticks (f construct) * width (f construct) := by
  have e : f (f construct) = graft (f construct) (f construct) :=
    h.elim (fun l => leftIff.mp l _) (fun r => rightIff.mp r _)
  exact (congrArg ticks e).trans (cost _ _)

theorem linear (h : Left f ∨ Right f) (pos : 0 < ticks (f construct)) :
    ticks (f (f construct)) = ticks (f construct) + ticks (f construct) ↔
      width (f construct) = 1 := by
  rw [repeated h]
  constructor
  · intro e; exact Arithmetic.mulCancel pos ((Arithmetic.addCancel e).trans (Nat.mul_one _).symm)
  · intro e; rw [e,Nat.mul_one]

-- Empty content alone still permits a sequence of empty states. Width
-- one rules it out. The sign fixes the orientation of the remaining leaf.
theorem vacuum (x : Category) (w : width x = 1) (e : content x = (false,false))
    (p : Spin.sign x = true) : x = numeral (ticks x) := by
  induction x with
  | construct => rfl
  | refute => cases p
  | tick _ h => exact congrArg tick (h w e p)
  | pile _ _ => cases e
  | parallel a b _ _ | sequence a b _ _ =>
    have two : 1+1 ≤ width a + width b := Nat.add_le_add (wide a) (wide b)
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans two (Nat.le_of_eq w)))

-- A calibrated translation preserves the positive empty profile at birth,
-- registers a nonzero tick count and doubles that count in two steps.
def Calibrated (f : Category → Category) :=
  let x := f construct
  content x = (false,false) ∧ Spin.sign x = true ∧ 0 < ticks x ∧
    ticks (f x) = ticks x + ticks x

private theorem bare (n) : content (numeral n) = (false,false) ∧
    Spin.sign (numeral n) = true ∧ ticks (numeral n) = n ∧ width (numeral n) = 1 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n h => exact ⟨h.1,h.2.1,congrArg Nat.succ h.2.2.1,h.2.2.2⟩

theorem seed (h : Left f ∨ Right f) :
    Calibrated f ↔ ∃ n, 0 < n ∧ f construct = numeral n := by
  constructor
  · rintro ⟨e,p,t,d⟩
    exact ⟨_,t,vacuum _ ((linear h t).mp d) e p⟩
  · rintro ⟨n,t,e⟩
    obtain ⟨a,b,c,d⟩ := bare n
    rw [← e] at a b c d
    have pos := Nat.lt_of_lt_of_eq t c.symm
    exact ⟨a,b,pos,(linear h pos).mpr d⟩

-- On the left the same amount goes around the root. On the right it
-- reaches each leaf. No assumption of expressibility in N is needed.
theorem head : Left f ∧ Calibrated f ↔
    ∃ n, 0 < n ∧ ∀ x, f x = act (numeral n) x := by
  have plain (n) : Plain (numeral n) := by
    induction n with
    | zero => trivial
    | succ _ h => exact h
  constructor
  · rintro ⟨h,c⟩
    obtain ⟨n,p,e⟩ := (seed (.inl h)).mp c
    exact ⟨n,p,fun x => (leftIff.mp h x).trans
      ((congrArg (fun b => graft b x) e).trans (graftPlain (plain n) x))⟩
  · rintro ⟨n,p,e⟩
    have eq : f construct = numeral n :=
      (e _).trans ((graftPlain (plain n) _).symm.trans (graftUnit _))
    have h : Left f := leftIff.mpr (fun x => by rw [e,eq,graftPlain (plain n)])
    exact ⟨h,(seed (.inl h)).mpr ⟨n,p,eq⟩⟩

theorem leaf : Right f ∧ Calibrated f ↔
    ∃ n, 0 < n ∧ ∀ x, f x = advance n x := by
  have numeralEq (n) : advance n construct = numeral n :=
    (duration n 0).trans (congrArg numeral (Nat.zero_add _))
  constructor
  · rintro ⟨h,c⟩
    obtain ⟨n,p,e⟩ := (seed (.inr h)).mp c
    exact ⟨n,p,fun x => by rw [rightIff.mp h,e,← numeralEq,graftAdvance]⟩
  · rintro ⟨n,p,e⟩
    have h : Right f := rightIff.mpr (fun x => by rw [e,e construct,graftAdvance])
    exact ⟨h,(seed (.inr h)).mpr ⟨n,p,(e _).trans (numeralEq _)⟩⟩

/-! ### What motion does a branch distinguish? -/

def run (l r : Nat) (x : Category) := act (numeral l) (advance r x)

theorem compose (a b c d x) :
    run a b (run c d x) = run (a+c) (b+d) x := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    change advance b (act (numeral c) (advance d x)) = act (numeral c) (advance (b+d) x)
    induction b with
    | zero => rw [Nat.zero_add]; rfl
    | succ b ih =>
      rw [Nat.succ_add]
      exact (congrArg τ ih).trans (actCommutes _ _)
  | succ a ih =>
    rw [Nat.succ_add]; exact congrArg tick ih

theorem depth (l r x) : height (run l r x) = height x + r + l := by
  induction l with
  | zero => exact elapsed r x
  | succ _ ih => exact congrArg Nat.succ ih

theorem count (l r x) : ticks (run l r x) = ticks x + r * width x + l := by
  induction l with
  | zero =>
    have eq : advance r construct = numeral r :=
      (duration r 0).trans (congrArg numeral (Nat.zero_add _))
    change ticks (advance r x) = ticks x + r * width x
    rw [← graftAdvance, cost,eq,(bare r).2.2.1]
  | succ _ ih => exact congrArg Nat.succ ih

-- Read the budget on two shells. A fork doubles just the contribution
-- from the leaves. Height by itself sees only the sum, even at a fork.
theorem separate {a b c d}
    (simple : ticks (run a b construct) = ticks (run c d construct))
    (fork : ticks (run a b (parallel construct construct)) =
            ticks (run c d (parallel construct construct))) :
    a = c ∧ b = d := by
  rw [count,count] at simple fork
  change 0 + b*1 + a = 0 + d*1 + c at simple
  change 0 + b*2 + a = 0 + d*2 + c at fork
  rw [Nat.zero_add,Nat.zero_add,Nat.mul_one,Nat.mul_one] at simple
  rw [Nat.zero_add,Nat.zero_add,Nat.mul_two,Nat.mul_two,Nat.add_right_comm b b a,
    Nat.add_right_comm d d c,simple] at fork
  have p := Arithmetic.addCancel fork
  rw [p] at simple
  exact ⟨Arithmetic.addCancel simple,p⟩

-- Generate a motion by composing calibrated translations in either order.
inductive Travel : (Category → Category) → Prop where
  | still {f : Category → Category} : Identity f → Travel f
  | move {f : Category → Category} : (Left f ∨ Right f) → Calibrated f → Travel f
  | after {f g h : Category → Category} : Travel g → Travel h → (∀ x, f x = g (h x)) → Travel f

theorem generated : Travel f ↔ ∃ a b, ∀ x, f x = run a b x := by
  constructor
  · intro e
    induction e with
    | still h => exact ⟨0,0,h⟩
    | move h c =>
      rcases h with h|h
      · obtain ⟨n,_,eq⟩ := head.mp ⟨h,c⟩
        exact ⟨n,0,eq⟩
      · obtain ⟨n,_,eq⟩ := leaf.mp ⟨h,c⟩
        exact ⟨0,n,eq⟩
    | after _ _ e p q =>
      obtain ⟨a,b,u⟩ := p
      obtain ⟨c,d,v⟩ := q
      exact ⟨a+c,b+d,fun x => by rw [e,u,v,compose]⟩
  · rintro ⟨a,b,e⟩
    have l : Travel (act (numeral a)) := by
      cases a with
      | zero => exact .still (fun _ => rfl)
      | succ n =>
        have h := (head (f := act (numeral n.succ))).mpr ⟨_,Nat.zero_lt_succ n,fun _ => rfl⟩
        exact .move (.inl h.1) h.2
    have r : Travel (advance b) := by
      cases b with
      | zero => exact .still (fun _ => rfl)
      | succ n =>
        have h := (leaf (f := advance n.succ)).mpr ⟨_,Nat.zero_lt_succ n,fun _ => rfl⟩
        exact .move (.inr h.1) h.2
    exact .after l r e

def Atom (f : Category → Category) :=
  Travel f ∧ ¬ Identity f ∧ ∀ g h, Travel g → Travel h →
    (∀ x, f x = g (h x)) → Identity g ∨ Identity h

private theorem unitStep (p : (∀ x, f x = tick x) ∨ (∀ x, f x = τ x)) : Atom f := by
  have step : height (f construct) = 1 := by
    rcases p with h|h <;> rw [h] <;> rfl
  refine ⟨generated.mpr ?_,fun h => Nat.noConfusion
    (step.symm.trans (congrArg height (h construct))),?_⟩
  · rcases p with h|h
    · exact ⟨1,0,h⟩
    · exact ⟨0,1,h⟩
  · intro g h i j e
    obtain ⟨a,b,u⟩ := generated.mp i
    obtain ⟨c,d,v⟩ := generated.mp j
    rw [e,u,v,depth,depth] at step
    have small (p q : Nat) (e : p+q = 1) : p = 0 ∨ q = 0 := by
      cases p with
      | zero => exact .inl rfl
      | succ n =>
        rw [Nat.succ_add] at e
        right
        exact Nat.eq_zero_of_le_zero
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (Nat.succ.inj e)))
    have noCost {p q : Nat} {t : Category → Category}
        (w : ∀ x, t x = run p q x) (z : q+p = 0) : Identity t := by
      cases p with
      | zero =>
        change q = 0 at z
        cases z
        exact w
      | succ _ => cases z
    change 0 + d + c + b + a = 1 at step
    rw [Nat.zero_add,Nat.add_assoc (d+c) b a] at step
    exact (small _ _ step).elim (fun z => .inr (noCost v z)) (fun z => .inl (noCost u z))

theorem atoms : Atom f ↔ (∀ x, f x = tick x) ∨ (∀ x, f x = τ x) := by
  refine ⟨?_,unitStep⟩
  rintro ⟨h,ne,atom⟩
  obtain ⟨a,b,u⟩ := generated.mp h
  have runAll (n m) : Travel (run n m) := generated.mpr ⟨n,m,fun _ => rfl⟩
  cases a with
  | succ a =>
    rcases atom tick (run a b) (runAll 1 0) (runAll a b) u with id|id
    · exact False.elim (noFixedPoint construct (id construct))
    · exact .inl (fun x => (u x).trans (congrArg tick (id x)))
  | zero =>
    cases b with
    | zero => exact False.elim (ne u)
    | succ b =>
      rcases atom τ (run 0 b) (runAll 0 1) (runAll 0 b) u with id|id
      · exact False.elim (noFixedPoint construct (id construct))
      · exact .inr (fun x => (u x).trans (congrArg τ (id x)))

end ToN.Clock

/-! ### The incidence of a vector is measurable by the two clocks

On a shell history every vector-bearing shell doubles the number of
leaves reached by one leaf tick. This counts copies in the unfolded
tree. A known copied subtree need not add independent information.
-/
namespace ToN.Clock
open N N.Category N.Content N.Content.History

def vectorCount : List Profile → Nat
  | [] => 0
  | p :: xs => vectorCount xs + p.2.toNat

theorem historyWidth (s xs) : width (encode s xs) = 2 ^ vectorCount xs := by
  induction xs with
  | nil => cases s <;> rfl
  | cons p xs ih =>
    have double : width (encode s xs) + width (encode s xs) = 2 ^ (vectorCount xs + 1) := by
      rw [ih,Nat.pow_succ,Nat.mul_two]
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> first | exact ih | exact double

-- One measurement before and after τ recovers the exact number of vector
-- shells up to taking a base-two logarithm. A head tick always adds one.
theorem historyCost (s xs) :
    ticks (τ (encode s xs)) = ticks (encode s xs) + 2 ^ vectorCount xs ∧
    ticks (tick (encode s xs)) = ticks (encode s xs) + 1 := by
  have h := count 0 1 (encode s xs)
  rw [historyWidth,Nat.one_mul] at h
  exact ⟨h,rfl⟩

theorem historyInteraction (s t xs ys) :
    width (act (encode s xs) (encode t ys)) = width (encode s xs) * width (encode t ys) := by
  have sum : vectorCount (xs ++ ys) = vectorCount ys + vectorCount xs := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      change vectorCount (xs ++ ys) + p.2.toNat = vectorCount ys + (vectorCount xs + p.2.toNat)
      rw [ih,Nat.add_assoc]
  have add (a b : Nat) : 2 ^ (a+b) = 2 ^ a * 2 ^ b := by
    induction b with
    | zero => exact (Nat.mul_one _).symm
    | succ b ih => rw [Nat.add_succ,Nat.pow_succ,ih,FTN.Arithmetic.mulAssoc,Nat.pow_succ]
  rw [interact,historyWidth,historyWidth,historyWidth,sum,Nat.add_comm,add]

end ToN.Clock

/-! ### Selecting a direction with one observation

Among motions generated by the two clocks it suffices to test a single
pile on the positive leaf. The two possible positions for a motion in
superposition select opposite ends, even on arbitrary branching trees.
-/
namespace ToN.Clock
open N N.Category FTN

variable {f : Category → Category}

theorem throughInput (h : Travel f) :
    (f (pile construct) = pile (f construct) ↔ ∃ n, ∀ x, f x = advance n x) ∧
    ((∀ a x, f (act a x) = act a (f x)) ↔ ∃ n, ∀ x, f x = advance n x) := by
  have probe (e : f (pile construct) = pile (f construct)) :
      ∃ n, ∀ x, f x = advance n x := by
    obtain ⟨a,b,u⟩ := generated.mp h
    rw [u] at e
    cases a with
    | zero => exact ⟨b,u⟩
    | succ _ => exact Category.noConfusion e
  have slide : ∀ n a x, advance n (act a x) = act a (advance n x) := by
    intro n a x
    induction n with
    | zero => rfl
    | succ _ ih => exact (congrArg τ ih).trans (actCommutes a _)
  have all (e : ∃ n, ∀ x, f x = advance n x) (a x) :
      f (act a x) = act a (f x) := by
    obtain ⟨n,u⟩ := e
    rw [u,u,slide]
  exact ⟨⟨probe,fun e => all e (pile construct) construct⟩,
    ⟨fun e => probe (e (pile construct) construct),all⟩⟩

theorem throughOperator (h : Travel f) :
    (f (pile construct) = act (f construct) (pile construct) ↔
      ∃ n, ∀ x, f x = act (numeral n) x) ∧
    ((∀ a x, f (act a x) = act (f a) x) ↔ ∃ n, ∀ x, f x = act (numeral n) x) := by
  have probe (e : f (pile construct) = act (f construct) (pile construct)) :
      ∃ n, ∀ x, f x = act (numeral n) x := by
    obtain ⟨a,b,u⟩ := generated.mp h
    rw [u,u] at e
    have strip (a) (e : run a b (pile construct) = act (run a b construct) (pile construct)) :
        advance b (pile construct) = act (advance b construct) (pile construct) := by
      induction a with
      | zero => exact e
      | succ n ih => exact ih (tick.inj e)
    have p := strip a e
    have one : advance b construct = numeral b :=
      (duration b 0).trans (congrArg numeral (Nat.zero_add _))
    have under (b : Nat) : advance b (pile construct) = pile (advance b construct) := by
      induction b with
      | zero => rfl
      | succ _ ih => exact congrArg τ ih
    rw [under,one] at p
    cases b with
    | zero => exact ⟨a,u⟩
    | succ _ => exact Category.noConfusion p
  have all (e : ∃ n, ∀ x, f x = act (numeral n) x) (a x) :
      f (act a x) = act (f a) x := by
    obtain ⟨n,u⟩ := e
    rw [u,u]
    clear u
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg tick ih
  exact ⟨⟨probe,fun e => all e construct (pile construct)⟩,
    ⟨fun e => probe (e construct (pile construct)),all⟩⟩

theorem select (h : Atom f) :
    ((∀ a x, f (act a x) = act a (f x)) ↔ ∀ x, f x = τ x) ∧
    ((∀ a x, f (act a x) = act (f a) x) ↔ ∀ x, f x = tick x) := by
  rcases atoms.mp h with e|e
  · refine ⟨⟨fun p => ?_, fun q => ?_⟩,⟨fun _ => e, fun _ a x => ?_⟩⟩
    · have t := p (pile construct) construct
      rw [e] at t
      exact Category.noConfusion t
    · exact Category.noConfusion ((e (pile construct)).symm.trans (q _))
    · rw [e,e]; rfl
  · refine ⟨⟨fun _ => e, fun _ a x => ?_⟩,⟨fun p => ?_, fun q => ?_⟩⟩
    · rw [e,e,actCommutes]
    · have t := p construct (pile construct)
      rw [e,e] at t
      exact Category.noConfusion t
    · exact Category.noConfusion ((e (pile construct)).symm.trans (q _))

end ToN.Clock

/-! ### Does symmetry determine what the two components do together?

Require bilinearity and covariance under the 24 left Hurwitz rotations.
The independent right action follows exactly when the response is angular.
Use integer numerators and clear the denominators of half-integral units.
-/
namespace ToN.Coupling
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Hamilton.Axes FTN.Hamilton.Exact

abbrev Map := Q Int → Q Int → Q Int

structure Law (F : Map) : Prop where
  sum : ∀ v w q, v.w = 0 → w.w = 0 → F (add v w) q = add (F v q) (F w q)
  factor : ∀ c v q, v.w = 0 → F (scale c v) q = scale c (F v q)
  sumQ : ∀ v q r, v.w = 0 → F v (add q r) = add (F v q) (F v r)
  factorQ : ∀ c v q, v.w = 0 → F v (scale c q) = scale c (F v q)
  left : ∀ x : Hurwitz, HasNorm (value x) 1 →
    ∀ v q, v.w = 0 → let u := (value x).num
    F (turn u v) (mul u q) = scale (norm u) (mul u (F v q))

variable {F : Map}

def response (c v q : Q Int) := mul (mul v q) c

theorem existsLaw (c : Q Int) : Law (response c) := by
  constructor
  · intro v w q _ _
    unfold response
    rw [linear,linear]
  · intro r v q _
    unfold response
    rw [homogeneous,homogeneous]
  · intro v q r _
    unfold response
    rw [right_linear,linear]
  · intro t v q _
    unfold response
    rw [scale_mul,homogeneous]
  · intro x _ v q _
    dsimp only [response]
    rw [Compass.covariance,homogeneous,associative]

private theorem cancelScale {p q : Q Int} {c} (h : c ≠ 0)
    (e : scale c p = scale c q) : p = q :=
  Q.eq (cancelFactor h (congrArg Q.w e)) (cancelFactor h (congrArg Q.x e))
    (cancelFactor h (congrArg Q.y e)) (cancelFactor h (congrArg Q.z e))

private theorem extendSpin {G : Map} (h : Law F) (g : Law G) (a : Q Int) (ha : a.w = 0)
    (e : F a (scalar 1) = G a (scalar 1))
    (ei : F a i = G a i) (ej : F a j = G a j) (ek : F a k = G a k) (q : Q Int) :
    F a q = G a q := by
  have dec : q = add (add (scale q.w (scalar 1)) (scale q.x i))
      (add (scale q.y j) (scale q.z k)) := by
    apply Q.eq
    all_goals
      conv => rhs; simp only [add,scale,scalar,i,j,k,mul_zero,mul_one,zero_add,add_zero]
  rw [dec,h.sumQ _ _ _ ha,h.sumQ _ _ _ ha,h.sumQ _ _ _ ha,
      g.sumQ _ _ _ ha,g.sumQ _ _ _ ha,g.sumQ _ _ _ ha,
      h.factorQ _ _ _ ha,h.factorQ _ _ _ ha,h.factorQ _ _ _ ha,h.factorQ _ _ _ ha,
      g.factorQ _ _ _ ha,g.factorQ _ _ _ ha,g.factorQ _ _ _ ha,g.factorQ _ _ _ ha,e,ei,ej,ek]

private theorem firstAxis {G : Map} (h : Law F) (g : Law G)
    (e : F i (scalar 1) = G i (scalar 1)) (q : Q Int) : F i q = G i q := by
  have move (x : Hurwitz) (u : Q Int) (hx : HasNorm (value x) 1)
      (du : (value x).num = u) : F (turn u i) u = G (turn u i) u := by
    have f := h.left x hx i (scalar 1) rfl
    have f' := g.left x hx i (scalar 1) rfl
    rw [e] at f
    have r := f.trans f'.symm
    rw [du,right_scalar,show scale 1 u = u from Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)] at r
    exact r
  apply extendSpin h g i rfl e _ _ _ q
  · exact move (.integral i) i rfl rfl
  · have eq : F (scale (-1) i) j = G (scale (-1) i) j := move (.integral j) j rfl rfl
    rw [h.factor _ _ _ rfl,g.factor _ _ _ rfl] at eq
    exact cancelScale (by decide) eq
  · have eq : F (scale (-1) i) k = G (scale (-1) i) k := move (.integral k) k rfl rfl
    rw [h.factor _ _ _ rfl,g.factor _ _ _ rfl] at eq
    exact cancelScale (by decide) eq

private theorem cycle {G : Map} (h : Law F) (g : Law G) {a b : Q Int} (ha : a.w = 0)
    (hb : b.w = 0) (turns : turn omega.num a = scale four b)
    (eq : ∀ q, F a q = G a q) (q) : F b q = G b q := by
  let p := mul (conj omega.num) q
  have u : mul omega.num p = scale four q := by
    unfold p
    rw [← associative,product_conj,scalar_left]
    rfl
  have x := h.left (.half (scalar 0)) rfl a p ha
  have y := g.left (.half (scalar 0)) rfl a p ha
  rw [eq] at x
  have r : F (turn omega.num a) (mul omega.num p) = G (turn omega.num a) (mul omega.num p) :=
    x.trans y.symm
  rw [turns,u,h.factor _ _ _ hb,g.factor _ _ _ hb,h.factorQ _ _ _ hb,g.factorQ _ _ _ hb] at r
  exact cancelScale four_pos.2 (cancelScale four_pos.2 r)

-- The value on a single pair determines the whole response.
theorem onePair {G : Map} (h : Law F) (g : Law G)
    (e : F i (scalar 1) = G i (scalar 1)) (v q : Q Int) (hv : v.w = 0) : F v q = G v q := by
  have hi := firstAxis h g e
  have hj := cycle h g (a := i) (b := j) rfl rfl rfl hi
  have hk := cycle h g (a := j) (b := k) rfl rfl rfl hj
  have decomp : v = add (scale v.x i) (add (scale v.y j) (scale v.z k)) := by
    apply Q.eq
    all_goals
      conv => rhs; simp only [add,scale,i,j,k,mul_zero,mul_one,zero_add,add_zero]
    exact hv
  have pure (a : Int) (x : Q Int) (hx : x.w = 0) : (scale a x).w = 0 := by
    change a*x.w = 0; rw [hx,mul_zero]
  have pi := pure v.x i rfl
  have pj := pure v.y j rfl
  have pk := pure v.z k rfl
  have pjk : (add (scale v.y j) (scale v.z k)).w = 0 := by
    change (scale v.y j).w + (scale v.z k).w = 0
    rw [pj,pk,zero_add]
  rw [decomp,h.sum _ _ _ pi pjk,h.sum _ _ _ pj pk,h.factor _ i _ rfl,
      h.factor _ j _ rfl,h.factor _ k _ rfl,hi,hj,hk,
      g.sum _ _ _ pi pjk,g.sum _ _ _ pj pk,g.factor _ i _ rfl,
      g.factor _ j _ rfl,g.factor _ k _ rfl]

def coefficient (F : Map) := mul (neg i) (F i (scalar 1))

theorem rigid (h : Law F) (v q) (hv : v.w = 0) : F v q = mul (mul v q) (coefficient F) := by
  apply onePair h (existsLaw (coefficient F)) _ v q hv
  unfold response coefficient
  rw [← associative,show mul (mul i (scalar 1)) (neg i) = scalar (1 : Int) from rfl,scalar_left]
  exact Q.eq (one_mul _).symm (one_mul _).symm (one_mul _).symm (one_mul _).symm

def Angular (F : Map) := ∀ v q, v.w = 0 → dot (F v q) q = 0

def Independent (F : Map) :=
  ∀ v q p, v.w = 0 → F v (mul q p) = mul (F v q) p

private theorem component (h : Law F) (g : Angular F) (v) (hv : v.w = 0) :
    (mul v (coefficient F)).w = 0 := by
  have d := g v (scalar 1) hv
  rw [rigid h _ _ hv,right_scalar,show scale 1 v = v from
    Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)] at d
  simp only [dot,scalar,mul_one,mul_zero,add_zero] at d
  exact d

theorem scalarIff (h : Law F) : Angular F ↔ Central (coefficient F) := by
  constructor
  · intro g
    have x := component h g i rfl
    have y := component h g j rfl
    have z := component h g k rfl
    simp only [i,j,k,mul,zero_mul,one_mul,neg_zero,zero_add,add_zero] at x y z
    have nz (a : Int) (e : -a = 0) : a = 0 := by rw [← neg_neg a,e,neg_zero]
    exact (center _).mpr (Q.eq rfl (nz _ x) (nz _ y) (nz _ z))
  · intro c v q hv
    rw [rigid h _ _ hv,(center _).mp c,right_scalar,dot_scale,radial,hv,mul_zero,mul_zero]

theorem independentIff (h : Law F) : Independent F ↔ Angular F := by
  refine Iff.trans ?_ (scalarIff h).symm
  constructor
  · intro g p
    have e := g i (neg i) p rfl
    rw [rigid h _ _ rfl,rigid h i (neg i) rfl,← associative,
      show mul i (neg i) = scalar (1 : Int) by rfl,scalar_left,scalar_left,
      show scale 1 p = p from Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _),
      show scale 1 (coefficient F) = coefficient F from Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)] at e
    exact e.symm
  · intro c v q p hv
    rw [rigid h _ _ hv,rigid h v q hv,← associative,associative (mul v q),
      ← c p,associative (mul v q) (coefficient F)]

def strength (F : Map) := (coefficient F).w

theorem angularForm (h : Law F) (g : Angular F) (v q) (hv : v.w = 0) :
    F v q = scale (strength F) (mul v q) := by
  rw [rigid h _ _ hv,(center _).mp ((scalarIff h).mp g),right_scalar]; rfl

-- Coupled support detects exactly the possibility of a response. Symmetry
-- permits the zero law as well as genuinely active interactions.
theorem mixedOnly (h : Law F) {f} (r : Shell.Reading f) (x) :
    F (f x).1 (f x).2 ≠ scalar 0 ↔
      N.Content.content x = (true,true) ∧ coefficient F ≠ scalar 0 := by
  rw [rigid h _ _ (r.pure x)]
  refine (Compass.coupled _ _).trans ?_
  have a := (Shell.mixed r x).1
  exact ⟨fun ⟨e,c⟩ => ⟨a.mp e,c⟩,fun ⟨e,c⟩ => ⟨a.mpr e,c⟩⟩

-- Normalizing one pair leaves the two possible angular orientations.
theorem normalized (h : Law F) (g : Angular F) (e : norm (F i (scalar 1)) = 1) :
    (∀ v q, v.w = 0 → F v q = mul v q) ∨
    (∀ v q, v.w = 0 → F v q = neg (mul v q)) := by
  rw [angularForm h g _ _ rfl,scaleNorm,show norm (mul i (scalar 1) : Q Int) = 1 from rfl,mul_one] at e
  have z : (strength F + 1) * (strength F + -1) = 0 := by
    rw [add_mul,one_mul,mul_add,e,mul_neg,mul_one, add_assoc,
      ← add_assoc (-(strength F)),neg_add_self,zero_add,add_neg]
  rcases OrderedScalar.domain z with a|a
  · have c := neg_unique ((add_comm _ _).trans a)
    right; intro v q hv
    rw [angularForm h g _ _ hv,c,FTN.Chains.sign]
  · have c := (neg_unique ((add_comm _ _).trans a)).trans (neg_neg _)
    left; intro v q hv
    rw [angularForm h g _ _ hv,c]
    exact Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)

end ToN.Coupling

/-! ### The coupling alone cannot pick an energy arrow

If both v and its opposite are allowed, ruling out instantaneous
energy gain forces the radial component to vanish. This recovers
the independent right action as a consequence.
-/
namespace ToN.Coupling
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Hamilton.OrderedScalar
variable {F : Map}

def NoGain (F : Map) := ∀ v q, v.w = 0 → nonneg (-(dot (F v q) q))

theorem noGainIff (h : Law F) : NoGain F ↔ Angular F := by
  constructor
  · intro e v q hv
    have opposite : (scale (-1) v).w = 0 := by
      change (-1) * v.w = 0; rw [hv,mul_zero]
    have pos := e _ q opposite
    rw [h.factor _ _ _ hv,dot_scale,neg_mul,one_mul,neg_neg] at pos
    exact pointed pos (e _ _ hv) (add_neg _)
  · intro e v q hv
    rw [e _ _ hv,neg_zero]
    exact sq_nonneg (0 : Int)

theorem rightIffNoGain (h : Law F) : Independent F ↔ NoGain F :=
  (independentIff h).trans (noGainIff h).symm

-- Finite displacements along the tangent have equal squared length
-- in either direction. They need not preserve length.
theorem noDirection (h : Law F) (g : NoGain F) (v q) (hv : v.w = 0) (t : Int) :
    norm (add q (scale t (F v q))) = norm (add q (scale (-t) (F v q))) ∧
    norm (add q (scale t (F v q))) = norm q + (t*t)*norm (F v q) := by
  have eq (s : Int) : norm (add q (scale s (F v q))) = norm q + (s*s)*norm (F v q) := by
    rw [variation,(noGainIff h).mp g v q hv,mul_zero,mul_zero,zero_add]
  exact ⟨by rw [eq,eq,neg_mul,mul_neg,neg_neg],eq _⟩

-- Any background drift commuting with both regular actions must be radial.
-- This assumes no formula for the drift and no sign for its rate.
structure Drift (D : Q Int → Q Int) : Prop where
  left : ∀ u q, D (mul u q) = mul u (D q)
  right : ∀ q u, D (mul q u) = mul (D q) u

def speed (D : Q Int → Q Int) := -(D (scalar 1)).w

theorem radialDrift {D} (d : Drift D) (q) : D q = scale (-(speed D)) q := by
  have s (p : Q Int) : scale 1 p = p := Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  have central : Axes.Central (D (scalar 1)) := by
    intro p
    rw [← d.right,← d.left,scalar_left,right_scalar]
  have eq := d.right (scalar 1) q
  rw [scalar_left,s,(Axes.center _).mp central,scalar_left] at eq
  rw [speed,neg_neg]; exact eq

theorem recoverVelocity {D} (d : Drift D) (h : Law F) (g : Independent F)
    (v q) (hv : v.w = 0) :
    add (D q) (F v q) = velocity (speed D) (scale (strength F) v) q ∧
    two * dot (add (D q) (F v q)) q = -(two * speed D * norm q) := by
  have a := (independentIff h).mp g
  rw [radialDrift d]
  constructor
  · rw [angularForm h a _ _ hv,velocity,homogeneous]
  · rw [dot_add,a _ _ hv,add_zero,dot_scale,neg_mul,mul_neg,mul_assoc]; rfl

-- Every integer pair occurs. No rate or sign follows from the symmetries.
theorem arbitrary (r c : Int) :
    let D := scale (-r) (R := Int)
    let G := response (scalar c)
    Drift D ∧ speed D = r ∧ Law G ∧ Independent G ∧ strength G = c := by
  refine ⟨⟨fun u q => (scale_mul u q _).symm,fun q u => (homogeneous _ q u).symm⟩,
    ?_,existsLaw _,?_,?_⟩
  · change -(-r * 1) = r; rw [mul_one,neg_neg]
  · intro v q p _
    unfold response
    rw [right_scalar,right_scalar,homogeneous,associative]
  · change (mul (neg i) (mul (mul i (scalar 1)) (scalar c))).w = c
    rw [← associative,show mul (neg i) (mul i (scalar 1)) = scalar (1:Int) from rfl,scalar_left]
    exact one_mul _

end ToN.Coupling

/-! ### The exact cost of forgetting which end ticked

The archived quadratic averaging law (d4e7889, boltzmann_constant.n:97–105)
applies to each Hamilton coordinate. Here the two observations come from
the two tick orders on the same chain. Keep twice the mean to avoid division.
The norm in this file is already squared length.
-/
namespace ToN.Compass
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Hamilton.OrderedScalar ToN.Motion

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

private theorem componentPair (a b : R) :
    (a+b)*(a+b) + (a + -b)*(a + -b) = two * (a*a + b*b) := by
  rw [← FTN.Erasure.balance,FTN.Erasure.loss,add_left_comm,add_neg,add_zero]

private theorem pairSum (x y : Q R) :
    norm (add x y) + norm (add x (neg y)) = two * (norm x + norm y) := by
  unfold norm dot
  dsimp only [add,neg]
  rw [interchange,interchange ((x.w+y.w)*(x.w+y.w)),interchange ((x.y+y.y)*(x.y+y.y)),
    componentPair,componentPair,componentPair,componentPair,← mul_add,← mul_add,← mul_add,
    interchange (x.w*x.w) (y.w*y.w),interchange (x.y*x.y) (y.y*y.y),interchange]

def total (b q : Q R) := add (mul b q) (mul q b)

theorem orderBalance (b q : Q R) :
    norm (total b q) + norm (delta b q) = four * (norm b * norm q) := by
  rw [total,delta,pairSum,multiplicative,multiplicative,mul_comm (norm q),mul_add,
    four,add_mul]

-- After the projection any single answer r must stand for both orders.
-- The unavoidable squared error is exactly half the squared commutator
-- whenever a midpoint exists. This identity itself requires no midpoint.
def cost (b q r : Q R) :=
  norm (add (mul b q) (neg r)) + norm (add (mul q b) (neg r))

theorem orderCost (b q r : Q R) :
    two * cost b q r = norm (delta b q) + norm (add (total b q) (neg (scale two r))) := by
  have d (x y z : R) : (x + -z) + -(y + -z) = x + -y := by
    rw [neg_add,neg_neg,interchange,neg_add_self,add_zero]
  have s (x y z : R) : (x + -z) + (y + -z) = x+y + -(two*z) := by
    rw [interchange,two,add_mul,one_mul,neg_add]
  rw [cost,← pairSum,add_comm]
  refine congr (congrArg (fun x : R => HAdd.hAdd (α:=R) (β:=R) x) (congrArg norm ?_)) (congrArg norm ?_)
  · apply Q.eq <;> exact d _ _ _
  · apply Q.eq <;> exact s _ _ _

theorem orderOrthogonal (b q : Q R) :
    dot (total b q) (delta b q) = 0 := by
  have s (x y : Q R) : dot (neg x) y = -dot x y := by
    conv => lhs; simp only [dot,neg,neg_mul]
    conv => rhs; simp only [dot,neg_add]
  have h (x y : Q R) : dot (add x y) (add x (neg y)) = norm x + -norm y := by
    rw [symmetric,dot_add,s,symmetric x (add x y),symmetric y (add x y),dot_add,dot_add,symmetric y x,neg_add,
      add_assoc,← add_assoc (dot x y),add_neg,zero_add]
    rfl
  rw [total,delta,h,multiplicative,multiplicative,mul_comm (norm q),add_neg]

-- Division by two is unnecessary even over integral coordinates. The
-- difference is twice a cross product, so the midpoint is integral too.
def mean (b q : Q R) := add (mul q b) (cross b q)

theorem midpoint (b q : Q R) : total b q = scale two (mean b q) := by
  have e := commuteDiff b q
  have component {x y z : R} (h : x + -y = two*z) : x + y = two*(y+z) := by
    rw [mul_add,← h,two,add_mul,one_mul,interchange,add_neg,add_zero,add_comm]
  exact Q.eq (component (congrArg Q.w e)) (component (congrArg Q.x e))
    (component (congrArg Q.y e)) (component (congrArg Q.z e))

private theorem doubled (x : Q R) : norm (scale two x) = four * norm x := by
  rw [norm,dot_scale,symmetric,dot_scale,← mul_assoc]
  have e : (two : R)*two = four := (add_mul 1 1 two).trans
    (congrArg (fun z => z+z) (one_mul _))
  rw [e]
  rfl

variable [OrderedScalar R]

theorem bestOrder (b q r : Q R) :
    nonneg (two * cost b q r + -norm (delta b q)) ∧
    (two * cost b q r = norm (delta b q) ↔ total b q = scale two r) := by
  rw [orderCost]
  refine ⟨without_first (norm_nonneg _),?_⟩
  constructor
  · intro e
    exact (zeroDifference _ _).mp ((definite _).mp (cancel (e.trans (add_zero _).symm)))
  · intro e
    rw [(definite _).mpr ((zeroDifference _ _).mpr e),add_zero]

private theorem cancelFactor {u x y : R} (hu : Positive u) (h : u*x = u*y) : x = y := by
  have z : u*(x + -y) = 0 := by rw [mul_add,mul_neg,h,add_neg]
  have eq := (domain z).resolve_left hu.2
  exact cancel ((add_comm _ _).trans (eq.trans (neg_add_self y).symm))

theorem meanBalance (b q : Q R) :
    norm (mean b q) + norm (cross b q) = norm b * norm q := by
  have e := orderBalance b q
  rw [midpoint,commuteDiff,doubled,doubled,← mul_add] at e
  exact cancelFactor four_pos e

theorem uniqueMean (b q r : Q R) :
    nonneg (two * cost b q r + -norm (delta b q)) ∧
    (two * cost b q r = norm (delta b q) ↔ r = mean b q) := by
  refine ⟨(bestOrder b q r).1,(bestOrder b q r).2.trans ?_⟩
  rw [midpoint]
  constructor
  · intro h
    exact Q.eq (cancelFactor two_pos (congrArg Q.w h.symm))
      (cancelFactor two_pos (congrArg Q.x h.symm))
      (cancelFactor two_pos (congrArg Q.y h.symm))
      (cancelFactor two_pos (congrArg Q.z h.symm))
  · rintro rfl; rfl

-- A view can preserve the two possible answers only if it distinguishes
-- their order or those answers agree. This applies to every symmetric view.
theorem orderRecovery {Y : Type} (view : Q R → Q R → Y) (b q : Q R)
    (blind : view (mul b q) (mul q b) = view (mul q b) (mul b q)) :
    FTN.Erasure.Recoverable
      (fun flag : Bool => if flag then view (mul b q) (mul q b) else view (mul q b) (mul b q))
      (fun flag : Bool => if flag then mul b q else mul q b) ↔ norm (delta b q) = 0 := by
  refine Iff.trans ?_ ((zeroDifference (mul b q) (mul q b)).symm.trans (definite _).symm)
  constructor
  · rintro ⟨read,h⟩
    exact (h true).symm.trans ((congrArg read blind).trans (h false))
  · intro e
    refine ⟨fun _ => mul b q,fun flag => ?_⟩
    cases flag
    · exact e
    · rfl

end

open N N.Category N.Content FTN.Chains

theorem orderStrict {a b : Q Int} (faith : Faithful a b) {x} (h : Chain x) :
    Positive (norm (delta b (value a b x h))) ↔ (content x).1 = true := by
  have empty : TicksOnly x ↔ (content x).1 = false := by
    induction h with
    | yes | no => exact ⟨fun _ => rfl,fun _ => trivial⟩
    | up => exact ⟨False.elim,fun e => by cases e⟩
    | next _ ih => exact ih
  have eq := (detects faith h).trans empty
  constructor
  · intro strict
    cases e : (content x).1
    · exact False.elim (strict.2 ((definite _).mpr (eq.mpr e)))
    · rfl
  · intro e
    exact norm_pos (fun z => Bool.noConfusion (e.symm.trans (eq.mp z)))

theorem meanStrict {a b : Q Int} (faith : Faithful a b) {x} (h : Chain x) :
    Positive (norm (cross b (value a b x h))) ↔ (content x).1 = true := by
  have e := orderStrict faith h
  rw [commuteDiff,doubled] at e
  refine Iff.trans ?_ e
  exact ⟨positive_product four_pos,fun t => ⟨norm_nonneg _,fun z => t.2 (by rw [z,mul_zero])⟩⟩

theorem firstLifts :
    norm B * norm (value A B (pile construct) (.up .yes)) = 25 ∧
    norm (mean B (value A B (pile construct) (.up .yes))) = 9 ∧
    norm (cross B (value A B (pile construct) (.up .yes))) = 16 ∧
    norm (total B (value A B (pile construct) (.up .yes))) = 36 ∧
    norm (delta B (value A B (pile construct) (.up .yes))) = 64 ∧
    norm (delta B (value A B (pile refute) (.up .no))) = 64 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end ToN.Compass

/-! ### Angular feedback measures exactly the hidden component

The alignment torque of b869902:ToN/Kernel/Time.lean, lines 867–868
and 931–932, is half the commutator. No restriction to pure directions
or unit lengths is needed for the following rate identity.
-/
namespace ToN.Compass
open FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

theorem cyclic (p b q : Q R) : dot (delta p b) q = dot p (delta b q) := by
  have right : dot (mul p b) q = dot p (mul q (conj b)) := by
    rw [dot_conj,dot_conj,reverse,conj_conj,associative]
  have turn : delta q (conj b) = delta b q := by
    rw [commuteDiff,commuteDiff]
    apply congrArg (scale two)
    apply Q.eq
    · rfl
    all_goals
      dsimp only [cross,conj]
      rw [mul_neg,mul_neg,neg_neg,add_comm,mul_comm]
      conv => lhs; rhs; arg 1; rw [mul_comm]
  have n (x q : Q R) : dot (neg x) q = -dot x q := by
    conv => lhs; simp only [dot,neg,neg_mul]
    conv => rhs; simp only [dot,neg_add]
  rw [← turn,delta,delta,dot_add,n,right,adjoint b p q,symmetric p (add _ _),
    dot_add,n,symmetric (mul q _),symmetric (mul (conj b) _)]

theorem torque (b q : Q R) :
    dot (delta (cross b q) b) q = two * norm (cross b q) := by
  rw [cyclic,commuteDiff,symmetric,dot_scale]
  rfl

theorem perpendicular (p b : Q R) : dot (delta p b) b = 0 := by
  have same : delta b b = scalar 0 := (zeroDifference _ _).mpr rfl
  rw [cyclic,same]
  conv => lhs; simp only [dot,scalar,mul_zero,zero_add]

-- Choosing to raise alignment fixes the sign. Reversing the drive
-- reverses the rate but leaves its squared length unchanged.
theorem reversedTorque (b q : Q R) :
    dot (delta (neg (cross b q)) b) q = -(two * norm (cross b q)) := by
  rw [cyclic,commuteDiff,symmetric,dot_scale]
  conv => lhs; simp only [dot,neg,mul_neg,← neg_add,mul_neg]
  rfl

-- Characterize this particular feedback without choosing an axis.
-- Track the change in alignment less the squared cost of the drive.
def gain (p b q : Q R) := dot (delta p b) q + -norm p

theorem gainBalance (p b q : Q R) :
    gain p b q + norm (add p (neg (cross b q))) = norm (cross b q) := by
  let t := cross b q
  have e : neg t = scale (-1) t := by
    apply Q.eq <;> dsimp only [neg,scale] <;> rw [neg_mul,one_mul]
  rw [gain,cyclic,commuteDiff,symmetric,dot_scale]
  change two * dot t p + -norm p + norm (add p (neg t)) = _
  rw [e,variation,neg_mul,one_mul,neg_mul,one_mul,neg_neg,one_mul,
    add_assoc,← add_assoc (-norm p),neg_add_self,zero_add,← add_assoc,add_neg,zero_add]

theorem uniqueDrive [OrderedScalar R] (p b q : Q R) :
    OrderedScalar.nonneg (norm (cross b q) + -gain p b q) ∧
    (gain p b q = norm (cross b q) ↔ p = cross b q) := by
  have e := gainBalance p b q
  constructor
  · exact (congrArg (fun r => OrderedScalar.nonneg (r + -gain p b q)) e) ▸
      without_first (norm_nonneg _)
  · refine Iff.trans ?_ ((definite _).trans (zeroDifference p (cross b q)))
    constructor
    · intro eq
      exact cancel (e.trans (eq.symm.trans (add_zero _).symm))
    · intro zero
      rw [zero,add_zero] at e
      exact e

end

open FTN.Chains N.Content in
theorem strictAlignment {a b : Q Int} (faith : Faithful a b) {x} (h : Chain x) :
    let q := value a b x h
    Positive (dot (delta (cross b q) b) q) ↔ (content x).1 = true := by
  dsimp only
  rw [torque]
  refine Iff.trans ?_ (meanStrict faith h)
  exact ⟨fun t => ⟨norm_nonneg _,fun z => t.2 (by rw [z,mul_zero])⟩,
    positive_product two_pos⟩

end ToN.Compass

/-! ### The clock and the budget are consequences of the same comparison

The old scalar Compass relation can count how much choice remains on a
fixed horizon. It cannot tell which continuation was chosen. Measure both
before and after using optimal binary observations of actual N trees.
-/
namespace N.Futures
open N.Content N.Content.History N.Content.History.Bits Category

theorem coarse {x y} (h : before x y) : Content.Compass.flow x y := by
  have profile (a b) : content (graft a b) = join (content a) (content b) := by
    have agree (u v) : content (act u v) = content (graft u v) := by
      induction u generalizing v with
      | construct | refute => rfl
      | pile _ ih => exact congrArg (fun z => (true,z.2)) (ih v)
      | tick _ ih => exact ih v
      | parallel x y l r =>
        change ((content (act x v)).1 || (content (act y v)).1,true) =
            ((content (graft x v)).1 || (content (graft y v)).1,true)
        rw [l,r]
      | sequence x y l r =>
        change content (act x (act y v)) = join (content (graft x v)) (content (graft y v))
        rw [← l,← r,combine,combine,combine]
        have assoc : ∀ i j k : Bool, (i || (j || k)) = ((i || k) || (j || k)) := by decide
        exact Prod.ext (assoc _ _ _) (assoc _ _ _)
    exact (agree a b).symm.trans (combine a b)
  obtain ⟨c,rfl⟩ := (extension _ _).mp h
  exact (Content.Compass.reach _ _).mpr ⟨c,(combine _ _).trans (profile _ _).symm⟩

theorem strictIsInvisible (x) :
    before x (τ x) ∧ ¬before (τ x) x ∧ Content.Compass.flow (τ x) x :=
  ⟨(strict x).1,(strict x).2,(Content.Compass.potentials _ _).mpr
    (fun _ h e => (h.time x).symm.trans e)⟩

theorem atomDirection {g} (h : ToN.Clock.Atom g) :
    Causal g ↔ ∀ x, g x = τ x := by
  constructor
  · intro c
    rcases ToN.Clock.atoms.mp h with r|r
    · exact (headFails ((r _) ▸ c (pile construct))).elim
    · exact r
  · intro e x
    rw [e]; exact (strict x).1

-- If the sign is fixed and there are n more slots, every remaining
-- budget k can be tested without choosing a particular representation.
def Budget (xs : Record) (n b : Nat) :=
  ∀ k, Fits (after xs (some true) n) k ↔ b ≤ k

theorem exactBudget (xs n b) : Budget xs n b ↔ b = 2*n := by
  constructor
  · intro f
    exact Nat.le_antisymm ((f _).mp ((fixedSign _ _ _ _).mpr (Nat.le_refl _)))
      ((fixedSign _ _ _ _).mp ((f _).mpr (Nat.le_refl _)))
  · rintro rfl; exact fixedSign xs true n

theorem balance {xs ys : Record} {m n p q}
    (h : before (encode true xs) (encode true ys))
    (horizon : xs.length + m = ys.length + n)
    (old : Budget xs m p) (new : Budget ys n q) :
    ∃ zs, ys = xs ++ zs ∧ p = q + 2*zs.length := by
  obtain ⟨zs,rfl⟩ := (continuation _ _).mp ((onHistories _ _).mp h)
  rw [lengthSum,Nat.add_assoc] at horizon
  have e := FTN.Arithmetic.addCancel horizon
  refine ⟨zs,rfl,?_⟩
  rw [(exactBudget _ _ _).mp old,(exactBudget _ _ _).mp new,e,Nat.mul_add,Nat.add_comm]

-- A two-bit decrease picks out exactly a cover *inside* the order.
theorem twoBits {xs ys : Record} {m n p q}
    (horizon : xs.length + m = ys.length + n)
    (old : Budget xs m p) (new : Budget ys n q) :
    commitShell xs ys ↔ before (encode true xs) (encode true ys) ∧ p = q + 2 := by
  constructor
  · rintro ⟨a,rfl⟩
    have le := (onHistories xs (xs ++ [a])).mpr ((continuation _ _).mpr ⟨[a],rfl⟩)
    rw [lengthSum,Nat.add_assoc] at horizon
    have e := FTN.Arithmetic.addCancel horizon
    refine ⟨le,?_⟩
    rw [(exactBudget _ _ _).mp old,(exactBudget _ _ _).mp new,e,Nat.mul_add,Nat.add_comm]
    rfl
  · rintro ⟨h,eq⟩
    obtain ⟨zs,rfl,b⟩ := balance h horizon old new
    have one : 2*zs.length = 2 := FTN.Arithmetic.addCancel (b.symm.trans eq)
    cases zs with
    | nil => cases one
    | cons a zs =>
      cases zs with
      | nil => exact ⟨a,rfl⟩
      | cons a zs =>
        change 2*(zs.length+1+1) = 2 at one
        rw [Nat.mul_succ,Nat.mul_succ] at one
        cases Nat.succ.inj (Nat.succ.inj one)

-- A motion given no new input can choose only the empty shell if its
-- expression must also respect arbitrary N trees. Other choices require
-- supplying a new operand, or restricting the domain of the law.
theorem autonomous (p : Profile) :
    (∃ f, Definable f ∧ Causal f ∧
      ∀ xs, f (encode true xs) = encode true (xs ++ [p])) ↔ p = vacant := by
  constructor
  · rintro ⟨f,d,c,step⟩
    obtain ⟨n,e⟩ := (powers d).mp c
    have quiet (m) : content (N.advance m construct) = vacant := by
      induction m with
      | zero => rfl
      | succ m ih => exact (time _).trans ih
    have k : content (encode true [p]) = vacant :=
      (congrArg content ((step []).symm.trans (e _))).trans (quiet n)
    rw [observe] at k
    exact (Prod.ext (Bool.or_false _) (Bool.or_false _)).symm.trans k
  · rintro rfl
    exact ⟨τ,(forwardAdvance 1).1,fun x => (strict x).1,History.advance true⟩

end N.Futures

/-! ### Inspectable N examples of the distinctions above -/
namespace ToN.Notation
open N N.Category N.Content N.Content.History N.Source

theorem shells :
    «m_○» = encode true [vacant] ∧ m_ψ = encode true [spin] ∧
    m_V = encode true [field] ∧ m_coupled = encode true [joint] ∧
    m_twoShells = encode true [spin,field] := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- These three constructions agree on every presence test. Even the
-- number of ticks cannot distinguish the two packings of a single shell.
theorem distinct :
    (∀ p, Test p → p m_coupled = p m_otherOrder ∧ p m_coupled = p m_twoShells) ∧
    ticks m_coupled = ticks m_otherOrder ∧
    m_coupled ≠ m_otherOrder ∧ m_coupled ≠ m_twoShells ∧
    height m_coupled = 1 ∧ height m_twoShells = 2 :=
  ⟨fun p t => ⟨(distinguishIff m_coupled m_otherOrder).mpr rfl p t,
    (distinguishIff m_coupled m_twoShells).mpr rfl p t⟩,
    rfl,(fun h => by cases h),(fun h => by cases h),rfl,rfl⟩

theorem sameTick :
    m_atRoot = tick m_ψ ∧ m_atLeaves = τ m_ψ ∧ m_atLeaves = m_nextVacuum ∧
    m_atRoot ≠ m_atLeaves ∧ Futures.before m_ψ m_atLeaves ∧
    ¬ Futures.before m_ψ m_atRoot := by
  refine ⟨rfl,rfl,rfl,(fun h => by cases h),(Futures.strict m_ψ).1,fun e => ?_⟩
  obtain ⟨x,eq⟩ := (Futures.extension _ _).mp e
  cases eq

-- The other three successors are obtained by supplying a shell.
theorem allFour (xs) (p : Profile) :
    let y := act (encode true xs) (encode true [p])
    y = encode true (xs ++ [p]) ∧ Futures.before (encode true xs) y :=
  ⟨interact true true xs [p],by
    rw [interact]
    exact (Futures.onHistories _ _).mpr ((continuation _ _).mpr ⟨[p],rfl⟩)⟩

end ToN.Notation

/-! ### Measure the two features with the same pair of clocks

Run an arbitrary tree on ⊤ once to execute its sequences. On a single
branch, compare the results of ticking at the two ends. On the whole
output, compare how many ticks the two placements add. Both measurements
are defined without referring to the names of any particle.
-/
namespace ToN.Clock
open N N.Category N.Content FTN.Chains FTN.Hamilton ToN.Motion

-- A path chooses either output of each fork and keeps every unary letter.
inductive Path : Category → Category → Prop where
  | yes : Path construct construct
  | no : Path refute refute
  | up {x u} : Path x u → Path (pile x) (pile u)
  | next {x u} : Path x u → Path (tick x) (tick u)
  | left {x y u} : Path x u → Path (parallel x y) u
  | right {x y u} : Path y u → Path (parallel x y) u

theorem Path.chain {x u} (p : Path x u) : Chain u := by
  induction p with
  | yes => exact .yes
  | no => exact .no
  | up _ ih => exact .up ih
  | next _ ih => exact .next ih
  | left _ ih | right _ ih => exact ih

private theorem somePath {x} (p : Plain x) : ∃ r, Path x r := by
  induction x with
  | construct => exact ⟨_,.yes⟩
  | refute => exact ⟨_,.no⟩
  | pile _ t => obtain ⟨_,k⟩ := t p; exact ⟨_,.up k⟩
  | tick _ t => obtain ⟨_,k⟩ := t p; exact ⟨_,.next k⟩
  | parallel _ _ l _ => obtain ⟨_,k⟩ := l p.1; exact ⟨_,.left k⟩
  | sequence => exact False.elim p

private theorem onPath {x} (p : Plain x) :
    (∃ r, Path x r ∧ tick r ≠ τ r) ↔ (content x).1 = true := by
  induction x with
  | construct | refute =>
    constructor
    · rintro ⟨_,h,k⟩; cases h; exact (k rfl).elim
    · intro h; cases h
  | pile x _ =>
    obtain ⟨r,h⟩ := somePath (x := x) p
    exact ⟨fun _ => rfl,fun _ => ⟨_,.up h,fun e => Category.noConfusion e⟩⟩
  | tick x ih =>
    refine Iff.trans ?_ (ih p)
    constructor
    · rintro ⟨_,h,k⟩
      cases h with | next a => exact ⟨_,a,fun e => k (congrArg tick e)⟩
    · rintro ⟨_,a,k⟩; exact ⟨_,.next a,fun e => k (tick.inj e)⟩
  | parallel a b l r =>
    have either : ∀ u v : Bool, (u || v) = true ↔ u = true ∨ v = true := by decide
    refine Iff.trans ?_ (either (content a).1 (content b).1).symm
    constructor
    · rintro ⟨_,t,k⟩
      cases t with
      | left h => exact .inl ((l p.1).mp ⟨_,h,k⟩)
      | right h => exact .inr ((r p.2).mp ⟨_,h,k⟩)
    · rintro (t|t)
      · obtain ⟨_,h,k⟩ := (l p.1).mpr t
        exact ⟨_,.left h,k⟩
      · obtain ⟨_,h,k⟩ := (r p.2).mpr t
        exact ⟨_,.right h,k⟩
  | sequence => exact False.elim p

private theorem wider {x} (p : Plain x) : 1 < width x ↔ (content x).2 = true := by
  induction x with
  | construct | refute =>
    exact ⟨fun e => (Nat.lt_irrefl 1 e).elim,fun h => by cases h⟩
  | pile _ ih | tick _ ih => exact ih p
  | parallel a b _ _ => exact ⟨fun _ => rfl,fun _ => Nat.add_le_add (wide a) (wide b)⟩
  | sequence => exact False.elim p

def output (x : Category) := act x construct
def orderMatters (x) := ∃ r, Path (output x) r ∧ tick r ≠ τ r
def moreTicks (x) := ticks (tick (output x)) < ticks (τ (output x))

theorem readClocks (x) :
    (orderMatters x ↔ (content x).1 = true) ∧ (moreTicks x ↔ (content x).2 = true) := by
  have h : Plain (output x) := plainAction x (x := construct) trivial
  have c : content (output x) = content x :=
    (combine x construct).trans (Prod.ext (Bool.or_false _) (Bool.or_false _))
  constructor
  · exact (onPath h).trans (by rw [c])
  · have step : ticks (τ (output x)) = ticks (output x) + width (output x) := by
      have t := count 0 1 (output x)
      rw [Nat.one_mul] at t
      exact t
    unfold moreTicks
    rw [step]
    have lt : ∀ a b : Nat, a + 1 < a + b ↔ 1 < b := by
      intro a b
      induction a with
      | zero => rw [Nat.zero_add,Nat.zero_add]
      | succ a ih => rw [Nat.succ_add,Nat.succ_add]; exact (Nat.succ_lt_succ_iff).trans ih
    exact (lt _ _).trans ((wider h).trans (by rw [c]))

theorem combined (x) :
    orderMatters x ∧ moreTicks x ↔ content x = (true,true) := by
  obtain ⟨p,q⟩ := readClocks x
  exact ⟨fun h => Prod.ext (p.mp h.1) (q.mp h.2),
    fun h => ⟨p.mpr (congrArg Prod.fst h),q.mpr (congrArg Prod.snd h)⟩⟩

theorem orderLoss {a b} (faith : Faithful a b) (x) :
    orderMatters x ↔ ∃ r, ∃ h : Path (output x) r,
      Positive (norm (cross b (value a b r h.chain))) := by
  have single {r} (h : Path (output x) r) :
      tick r ≠ τ r ↔ Positive (norm (cross b (value a b r h.chain))) := by
    refine Iff.trans ?_ ((Compass.orderStrict faith h.chain).trans (Compass.meanStrict faith h.chain).symm)
    constructor
    · intro e
      exact norm_pos (fun z => e ((coincide _).mpr ((detects faith h.chain).mp z)))
    · intro s k
      exact s.2 ((definite _).mpr ((detects faith h.chain).mpr ((coincide _).mp k)))
  exact ⟨fun ⟨r,h,e⟩ => ⟨r,h,(single h).mp e⟩,fun ⟨r,h,e⟩ => ⟨r,h,(single h).mpr e⟩⟩

-- These two questions recover the answers of *every* admissible
-- presence test, even on trees outside the shell encoding.
theorem completeTests (x y) :
    (∀ p, Test p → p x = p y) ↔
    (orderMatters x ↔ orderMatters y) ∧ (moreTicks x ↔ moreTicks y) := by
  refine (distinguishIff x y).trans ?_
  have bit : ∀ u v : Bool, (u = true ↔ v = true) → u = v := by decide
  have a := readClocks x
  have b := readClocks y
  constructor
  · intro e
    rw [e] at a
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  · rintro ⟨s,t⟩
    exact Prod.ext (bit _ _ (a.1.symm.trans (s.trans b.1)))
      (bit _ _ (a.2.symm.trans (t.trans b.2)))

theorem twoReadings {f} (h : Shell.Reading f) {a b} (faith : Faithful a b)
    (r : Shell.Retains f a b) (x) :
    (orderMatters x ↔ (Shell.support (f x)).2 = true) ∧
    (moreTicks x ↔ (Shell.support (f x)).1 = true) := by
  rw [Shell.forcedByMotion h faith r x]
  exact readClocks x

theorem activeResponse {F} (law : Coupling.Law F) {f} (h : Shell.Reading f)
    (nonzero : Coupling.coefficient F ≠ scalar 0) (x) :
    F (f x).1 (f x).2 ≠ scalar 0 ↔ orderMatters x ∧ moreTicks x :=
  (Coupling.mixedOnly law h x).trans
    ⟨fun p => (combined x).mpr p.1,fun p => ⟨(combined x).mp p,nonzero⟩⟩

end ToN.Clock

/-! ### The old stage guard as a change of information

On an orbit of the selected clock, strict progress is equivalent to a
single binary question becoming settled. Starting anywhere, one test
recognizes the exact cut after each stage. The guard is compared with
the archived FTN judgment only under its original checking hypotheses.
-/
namespace N.Futures
open N.Category

theorem monotone (x) {s t : Nat} (h : s ≤ t) :
    before (advance s x) (advance t x) := by
  induction h with
  | refl => exact fun _ v => v
  | @step t _ ih => exact fun p v => ih p ((strict (advance t x)).1 p v)

def Settles (x y) := ∃ p, openBit x p ∧ ¬ openBit y p

private theorem separatesNow (x) : ∃ p, openBit x p ∧ ¬openBit (τ x) p := by
  refine ⟨matchesTree x,openHere x,?_⟩
  · have closed (u) : matchesTree x (graft (τ x) u) = false := by
      cases e : matchesTree x (graft (τ x) u) with
      | false => rfl
      | true => exact ((strict x).2 ((extension _ _).mpr ⟨u,hit e⟩)).elim
    exact fun ⟨a,b,ne⟩ => ne ((closed a).trans (closed b).symm)

theorem threshold (x) (s : Nat) :
    ∃ p, ∀ t, openBit (advance t x) p ↔ t ≤ s := by
  obtain ⟨p,h,c⟩ := separatesNow (advance s x)
  refine ⟨p,fun t => ⟨fun k => ?_,fun le => monotone x le p h⟩⟩
  exact Nat.le_of_not_gt fun lt => c (monotone x (s := s+1) lt p k)

theorem guard (x) (s t : Nat) :
    FTN.Edge s t ↔ Settles (advance s x) (advance t x) := by
  refine (FTN.positiveGap s t).trans ?_
  constructor
  · intro lt
    obtain ⟨p,h⟩ := threshold x s
    exact ⟨p,(h s).mpr (Nat.le_refl _),fun e => Nat.not_le_of_gt lt ((h t).mp e)⟩
  · rintro ⟨p,a,b⟩
    exact Nat.lt_of_not_ge fun le => b (monotone x le p a)

theorem reflection {v} (h : FTN.Stages.Checked v) (x) (s t : Nat) :
    v.admit t (v.reflect s) ↔ Settles (advance s x) (advance t x) :=
  (FTN.certificateEdge h s t).trans (guard x s t)

end N.Futures

/-! ## The two arguments of a continuation

The Compass recovers when a continuation exists. Once the starting tree
is fixed, a particular result determines its continuation uniquely.
Fixing the starting tree transports a whole future. Fixing the continuation
chooses a future for every starting tree.
These readings have different quantifiers, even on the very same trees.
-/
namespace N.Futures.Laws
open Category

def Transports (f : Category → Category) := ∀ x y, before x y → before (f x) (f y)

theorem directions (a x) :
    act a x = graft (act a construct) x ∧ τ x = graft x (τ construct) :=
  ⟨superposition a x,(graftStep _).symm⟩

-- A category acting on its argument carries the entire Compass order
-- onto the future of the executed category. This includes sequences.
theorem transport (a x y) : before (act a x) (act a y) ↔ before x y := by
  have p := ((nativeActions (act a)).mp ⟨a,fun _ => rfl⟩).2
  refine (extension _ _).trans (Iff.trans ?_ (extension _ _).symm)
  constructor
  · rintro ⟨c,e⟩
    exact ⟨c,Content.Compass.cancelAction a (e.trans (p x c).symm)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,p x c⟩

theorem range (a z) : before (act a construct) z ↔ ∃ x, z = act a x := by
  refine (extension _ _).trans ?_
  exact ⟨fun ⟨x,e⟩ => ⟨x,e.trans (superposition a x).symm⟩,
         fun ⟨x,e⟩ => ⟨x,e.trans (superposition a x)⟩⟩

-- Two incompatible futures already suffice. A map that commits to one
-- cannot carry the other one with it. No assumption of definability here.
private theorem ambiguous {a b t s} (ab : before a b)
    (l : before b (graft a (pile t))) (r : before b (graft a (tick s))) :
    b = a ∨ b = Spin.changeSign a := by
  obtain ⟨c,rfl⟩ := (extension _ _).mp ab
  obtain ⟨u,h⟩ := (extension _ _).mp l
  obtain ⟨v,k⟩ := (extension _ _).mp r
  rw [graftAssoc] at h k
  have hu := Vocabulary.graftCancel a h
  have kv := Vocabulary.graftCancel a k
  cases c with
  | construct => exact .inl (graftUnit a)
  | refute => exact .inr rfl
  | pile => cases kv
  | _ => cases hu

theorem sameFutures (x y) : before x y ∧ before y x ↔ y = x ∨ y = Spin.changeSign x := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨u,e⟩ := (extension _ _).mp k
    have all (t) : before y (graft x t) := (extension _ _).mpr
      ⟨graft u t,(congrArg (graft · t) e).trans (graftAssoc _ _ _)⟩
    exact ambiguous h (all (pile construct)) (all (tick construct))
  · rintro (rfl|rfl)
    · exact ⟨(extension _ _).mpr ⟨_,(graftUnit _).symm⟩,(extension _ _).mpr ⟨_,(graftUnit _).symm⟩⟩
    · exact ⟨(extension _ _).mpr ⟨refute,rfl⟩,(extension _ _).mpr ⟨refute,(signChangeTwice _).symm⟩⟩

private theorem follow {x y z} (a : before x y) (b : before y z) : before x z :=
  fun p h => a p (b p h)

theorem overlap (f) : Causal f ∧ Transports f ↔ ∀ x, f x = x ∨ f x = Spin.changeSign x := by
  constructor
  · rintro ⟨c,t⟩ x
    have both (z) : ∃ u, before (f x) (graft x (graft z u)) := by
      obtain ⟨u,h⟩ := (extension _ _).mp (c (graft x z))
      rw [graftAssoc] at h
      exact ⟨u,h ▸ t x (graft x z) ((extension _ _).mpr ⟨z,rfl⟩)⟩
    obtain ⟨u,hu⟩ := both (pile construct)
    obtain ⟨v,hv⟩ := both (tick construct)
    exact ambiguous (t := u) (s := v) (c x) hu hv
  · intro e
    have k (x) := (sameFutures _ _).mpr (e x)
    exact ⟨fun x => (k x).1, fun x y h => follow (k x).2 (follow h (k y).1)⟩

-- There is only one action which advances every argument without
-- reopening a settled question. The witness has a different head on each side.
theorem causalAction (a) : Causal (act a) ↔ Identity (act a) := by
  constructor
  · intro c
    let w := sequence (pile construct) (tick construct)
    obtain ⟨u,k⟩ := (extension _ _).mp (c w)
    have head : seqHead (act a w) := k.symm ▸ (show seqHead (graft w u) from trivial)
    rcases signsAction (seqAct head).1 with h|h
    · exact h
    · have bad := (h w).symm.trans k
      cases (sequence.inj bad).1
  · intro h x
    exact (extension _ _).mpr ⟨construct,(h x).trans (graftUnit x).symm⟩

theorem onto (a) : (∀ y, ∃ x, act a x = y) ↔ Identity (act a) ∨ ∀ x, act a x = dual x := by
  constructor
  · intro f
    obtain ⟨x,e⟩ := f construct
    exact signsAction (signsAct (r := a) (x := x) (e.symm ▸ (show Signs construct from trivial))).1
  · rintro (h|h) y
    · exact ⟨y,h y⟩
    · exact ⟨dual y,(h _).trans (involution _)⟩

theorem evolution (x) : ¬ before (τ x) (τ (graft x (pile construct))) := by
  intro h
  obtain ⟨c,e⟩ := (extension _ _).mp h
  rw [← graftStep,← graftStep,graftAssoc,graftAssoc] at e
  cases Vocabulary.graftCancel x e


-- Detect a sequence anywhere by moving one tick across execution.
-- Advancing the expression first inserts one tick per leaf,
-- while advancing the result inserts one per *remaining* leaf.
def run (x) := act x construct

private theorem count (a x) :
    ticks (act a x) = ticks (run a) + ticks x * ToN.Clock.width (run a) :=
  (congrArg ticks (superposition a x)).trans (ToN.Clock.cost _ _)

private theorem weight (a x y) (h : ticks x ≤ ticks y) : ticks (act a x) ≤ ticks (act a y) := by
  rw [count,count a y]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem compareTime (a x) :
    (Plain a ∧ act (τ a) x = act a (tick x)) ∨
    (¬Plain a ∧ ticks (act a (tick x)) < ticks (act (τ a) x)) := by
  induction a generalizing x with
  | construct | refute => exact .inl ⟨trivial,rfl⟩
  | pile _ p =>
    rcases p x with ⟨h,e⟩|⟨h,e⟩
    · exact .inl ⟨h,congrArg pile e⟩
    · exact .inr ⟨h,e⟩
  | tick _ p =>
    rcases p x with ⟨h,e⟩|⟨h,e⟩
    · exact .inl ⟨h,congrArg tick e⟩
    · exact .inr ⟨h,Nat.succ_lt_succ e⟩
  | parallel _ _ l r =>
    rcases l x with ⟨h,e⟩|⟨h,e⟩ <;> rcases r x with ⟨k,t⟩|⟨k,t⟩
    · exact .inl ⟨⟨h,k⟩,paired parallel e t⟩
    · exact .inr ⟨fun p => k p.2,Nat.add_lt_add_of_le_of_lt (Nat.le_of_eq (congrArg ticks e.symm)) t⟩
    · exact .inr ⟨fun p => h p.1,Nat.add_lt_add_of_lt_of_le e (Nat.le_of_eq (congrArg ticks t.symm))⟩
    · exact .inr ⟨fun p => h p.1,Nat.add_lt_add e t⟩
  | sequence a b _ right =>
    have old : ticks (act b (tick x)) ≤ ticks (act (τ b) x) :=
      (right x).elim (fun p => Nat.le_of_eq (congrArg ticks p.2.symm)) (fun p => Nat.le_of_lt p.2)
    exact .inr ⟨id,Nat.lt_of_le_of_lt (weight a _ _ old) (((grows a).operator _).strict)⟩

private theorem plainSource {a x} (h : Plain (graft a x)) : Plain a := by
  induction a with
  | construct | refute => trivial
  | pile _ p | tick _ p => exact p h
  | parallel _ _ p q => exact ⟨p h.1,q h.2⟩
  | sequence => exact h

theorem clockTest (a) :
    (Plain a ∧ run (τ a) = τ (run a)) ∨
    (¬Plain a ∧ ticks (τ (run a)) < ticks (run (τ a))) := by
  unfold run
  rw [actCommutes]
  exact compareTime a construct

-- Three views of the boundary between storing a sequence and executing it.
theorem boundary (a) :
    (Plain a ↔ run a = a) ∧ (Plain a ↔ before a (run a)) ∧
    (Plain a ↔ run (τ a) = τ (run a)) ∧ (Plain a ↔ ∀ x, before a (act a x)) := by
  have plain : Plain (run a) := plainAction a (x := construct) trivial
  have fixed (h : Plain a) : run a = a := (graftPlain h _).symm.trans (graftUnit _)
  have recover (h : before a (run a)) : Plain a := by
    obtain ⟨x,e⟩ := (extension _ _).mp h
    exact plainSource (a := a) (x := x) (e ▸ plain)
  have all (h : Plain a) (x) : before a (act a x) :=
    (extension _ _).mpr ⟨x,(graftPlain h x).symm⟩
  refine ⟨⟨fixed,fun e => e ▸ plain⟩,⟨fun h => all h construct,recover⟩,?_,⟨all,fun h => recover (h _)⟩⟩
  rcases clockTest a with ⟨p,e⟩|⟨p,e⟩
  · exact ⟨fun _ => e,fun _ => p⟩
  · exact ⟨fun h => (p h).elim,fun k => (Nat.ne_of_lt e (congrArg ticks k.symm)).elim⟩

-- On exactly the sequence-free trees, evolution itself is interaction
-- with one empty step. In general, interaction advances the executed tree.
theorem tickAsInput (a) : act a (τ construct) = τ a ↔ Plain a := by
  have e : act a (τ construct) = τ (run a) := (actCommutes a construct).symm
  obtain ⟨undo,u⟩ := Content.Compass.recoverTime
  constructor
  · intro h
    exact (boundary a).1.mpr ((u (run a)).symm.trans
      ((congrArg undo (e.symm.trans h)).trans (u a)))
  · intro p
    exact e.trans (congrArg τ ((boundary a).1.mp p))

theorem identity (a) : Identity (act a) ↔ run a = construct :=
  oneObservation a construct

-- No hidden sequence can impersonate the identity over even one advance.
theorem lastingIdentity (a) :
    Identity (act a) ∧ sameAction (τ a) (τ construct) ↔ a = construct := by
  constructor
  · rintro ⟨h,e⟩
    have f := (identity a).mp h
    have t : run (τ a) = τ (run a) := (e construct).trans (congrArg τ f.symm)
    exact (((boundary a).1.mp ((boundary a).2.2.1.mpr t)).symm.trans f)
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ => rfl⟩

end N.Futures.Laws

/-! ### The third clock observation

The original two experiments compare a tick on either side of a finished
result. A third experiment lets the tick cross the execution itself.
-/
namespace N.Futures.Laws
open Category Content ToN.Clock

def extra (a) := ticks (τ (run a)) < ticks (run (τ a))

theorem serial (a) : extra a ↔ ¬Plain a := by
  rcases clockTest a with ⟨p,e⟩|⟨p,e⟩
  · exact ⟨fun h => (Nat.ne_of_lt h (congrArg ticks e.symm)).elim,fun h => (h p).elim⟩
  · exact ⟨fun _ => p,fun _ => e⟩

theorem three (a) :
    (orderMatters a ↔ (content a).1 = true) ∧
    (moreTicks a ↔ (content a).2 = true) ∧
    (extra a ↔ ¬Plain a) := ⟨(readClocks _).1,(readClocks _).2,serial a⟩

-- Each pair of presence bits occurs both with a stored sequence and
-- without one. The two representatives have precisely the same action.
theorem independent (p : Profile) :
    ∃ x y, content x = p ∧ content y = p ∧ sameAction x y ∧ ¬extra x ∧ extra y := by
  have clean : Plain (sample p) := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> first | trivial | exact ⟨trivial,trivial⟩
  refine ⟨sample p,sequence (sample p) construct,realizes _,?_,fun _ => rfl,
    fun h => (serial _).mp h clean,(serial _).mpr id⟩
  change join (content (sample p)) (false,false) = p
  rw [realizes]
  exact Prod.ext (Bool.or_false _) (Bool.or_false _)

-- Among the actions which reach everything, the one tick test
-- distinguishes the original two leaves from all stored composites.
theorem reversibleLeaf (a) :
    ((∀ y, ∃ x, act a x = y) ∧ ¬extra a) ↔ a = construct ∨ a = refute := by
  constructor
  · rintro ⟨h,k⟩
    have f : run a = a := by
      rcases clockTest a with ⟨p,_⟩|⟨_,e⟩
      · exact (boundary _).1.mp p
      · exact (k e).elim
    rcases (onto _).mp h with u|u
    · exact .inl (f.symm.trans (u _))
    · exact .inr (f.symm.trans (u _))
  · rintro (rfl|rfl)
    · exact ⟨fun y => ⟨y,rfl⟩,fun h => (serial _).mp h trivial⟩
    · exact ⟨fun y => ⟨dual y,involution _⟩,fun h => (serial _).mp h trivial⟩

theorem negative (a) :
    ((∀ y, ∃ x, act a x = y) ∧ ¬extra a ∧ ¬Identity (act a)) ↔ a = refute := by
  constructor
  · rintro ⟨s,h,n⟩
    exact ((reversibleLeaf _).mp ⟨s,h⟩).resolve_left (by rintro rfl; exact n (fun _ => rfl))
  · rintro rfl
    exact ⟨fun y => ⟨dual y,involution _⟩,fun h => (serial _).mp h trivial,
      fun h => Category.noConfusion (h construct)⟩

end N.Futures.Laws

/-! ### A blank wire makes the Compass operational

Test two branches at once. The second starts empty. It records the continuation
that the first branch must have received. This test uses only the Compass
relation and a branch constructor with its two positions distinguished.
-/
namespace N.Futures.Reference
open Category Laws

def Sync (a b z : Category) :=
  before (parallel a construct) (parallel z b)

-- The choice of parallel is convenient. A retained sequence works too.
theorem read (a b z) : Sync a b z ↔ z = graft a b := by
  refine (extension _ _).trans ?_
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨l,r⟩ := parallel.inj h
    exact l.trans (congrArg (graft a) r.symm)
  · intro e; exact ⟨b,paired parallel e rfl⟩

theorem eitherWire (a b z) :
    before (sequence a construct) (sequence z b) ↔ Sync a b z := by
  refine (extension _ _).trans (Iff.trans ?_ (read _ _ _).symm)
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨l,r⟩ := sequence.inj h
    exact l.trans (congrArg (graft a) r.symm)
  · intro e; exact ⟨b,paired sequence e rfl⟩

-- The unmarked Compass forgets a simultaneous sign flip. A reference
-- branch is enough even to recover equality, on arbitrary unfolded trees.
theorem faithful (a z) : Sync a construct z ↔ z = a := by
  refine (read _ _ _).trans ?_
  rw [graftUnit]

theorem blank (x) : (before refute x ∧ before x refute ∧ x ≠ refute) ↔ x = construct := by
  constructor
  · rintro ⟨l,r,ne⟩
    exact ((sameFutures _ _).mp ⟨l,r⟩).resolve_left ne
  · rintro rfl
    exact ⟨(extension _ _).mpr ⟨refute,rfl⟩,(extension _ _).mpr ⟨refute,rfl⟩,by intro e; cases e⟩

-- Three choices of what to hold fixed in the same test.
theorem roles (a x z) :
    (Sync refute x z ↔ z = dual x) ∧
    (Sync x (tick construct) z ↔ z = τ x) ∧
    (Sync (run a) x z ↔ z = act a x) := by
  refine ⟨read _ _ _,?_,?_⟩
  · refine (read _ _ _).trans ?_
    rw [graftStep]
  · refine (read _ _ _).trans ?_
    rw [superposition a x]; exact Iff.rfl

-- Characterize the common substitution operation without naming graft.
-- Supply a branch and a blank. A different law is needed to choose how
-- a stored sequence executes. That choice is visible below.
abbrev Op := Category → Category → Category
def Agrees (f : Op) (x y : Category) := ∀ t, f x t = f y t

structure Execution (f : Op) : Prop where
  ready : ∀ a x, Plain a → Sync a x (f a x)
  serial : ∀ a b x, f (sequence a b) x = f a (f b x)
  lift : ∀ {a b}, Agrees f a b → Agrees f (pile a) (pile b)
  delay : ∀ {a b}, Agrees f a b → Agrees f (tick a) (tick b)
  fork : ∀ {a b x y}, Agrees f a x → Agrees f b y → Agrees f (parallel a b) (parallel x y)

theorem actual : Execution act where
  ready _ x h := (read _ _ _).mpr (graftPlain h x).symm
  serial _ _ _ := rfl
  lift h x := congrArg pile (h x)
  delay h x := congrArg tick (h x)
  fork h k x := paired parallel (h x) (k x)

-- Grounding and congruence force the result on every tree, including
-- nested sequences. No assumption that the candidate is expressible in N.
theorem unique {f} (h : Execution f) (a x) : f a x = act a x := by
  have ready {p} (k : Plain p) (y) : f p y = act p y :=
    ((read _ _ _).mp (h.ready p y k)).trans (graftPlain k y)
  have reduce {b} (ih : ∀ y, f b y = act b y) : Agrees f b (run b) := by
    intro y
    exact (ih y).trans (((plainCompose b (x := construct) trivial y).symm).trans
      (ready (plainAction b (x := construct) trivial) y).symm)
  have norm (b) : Plain (run b) := plainAction b (x := construct) trivial
  have back (b y) : act (run b) y = act b y := plainCompose b (x := construct) trivial y
  induction a generalizing x with
  | construct => exact ready (p := construct) trivial x
  | refute => exact ready (p := refute) trivial x
  | pile a ih =>
    exact (h.lift (reduce ih) x).trans ((ready (p := pile (run a)) (norm a) x).trans
      (congrArg pile (back a x)))
  | tick a ih =>
    exact (h.delay (reduce ih) x).trans ((ready (p := tick (run a)) (norm a) x).trans
      (congrArg tick (back a x)))
  | parallel a b l r =>
    exact (h.fork (reduce l) (reduce r) x).trans
      ((ready (p := parallel (run a) (run b)) ⟨norm a,norm b⟩ x).trans
        (paired parallel (back a x) (back b x)))
  | sequence a b l r => exact (h.serial a b x).trans ((l _).trans (congrArg (act a) (r _)))

-- Adding evolution to the congruence rules would be inconsistent.
theorem temporalLimit {f} (h : Execution f) :
    ¬ ∀ a b, Agrees f a b → Agrees f (τ a) (τ b) := by
  intro e
  have u : Agrees f keep keepTwice :=
    fun x => (unique h _ x).trans ((agree x).trans (unique h _ x).symm)
  exact distinguish construct (((unique h _ _).symm.trans (e _ _ u construct)).trans (unique h _ _))

end N.Futures.Reference

/-! ### Which part of the Compass selects a clock?

Exchange pile and tick everywhere. This even preserves both kinds of
branch and the full superposition operation. Each of the two leaf updates
gives an immediate strict successor in the order of settled questions.
Only one is expressible by a uniform N term on unknown inputs.
-/
namespace N.Futures.Exchange
open Category

def swap : Category → Category
  | construct => construct
  | refute => refute
  | pile x => tick (swap x)
  | tick x => pile (swap x)
  | parallel x y => parallel (swap x) (swap y)
  | sequence x y => sequence (swap x) (swap y)

theorem twice (x) : swap (swap x) = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

theorem polarity (x) : swap (dual x) = dual (swap x) := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg tick h
  | tick _ h => exact congrArg pile h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence r l

theorem continuation (x y) : swap (graft x y) = graft (swap x) (swap y) := by
  induction x with
  | construct => rfl
  | refute => exact polarity y
  | pile _ h => exact congrArg tick h
  | tick _ h => exact congrArg pile h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

theorem sign (x) : swap (Spin.changeSign x) = Spin.changeSign (swap x) :=
  continuation x refute

theorem interaction (x y) : swap (act x y) = act (swap x) (swap y) := by
  induction x generalizing y with
  | construct => rfl
  | refute => exact polarity y
  | pile _ h => exact congrArg tick (h y)
  | tick _ h => exact congrArg pile (h y)
  | parallel _ _ l r => exact paired parallel (l y) (r y)
  | sequence a b l r => exact (l (act b y)).trans (congrArg (act (swap a)) (r y))

theorem questions (x p) : openBit (swap x) p ↔ openBit x (fun a => p (swap a)) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨swap a,swap b,?_⟩
    change p (swap (graft x (swap a))) ≠ p (swap (graft x (swap b)))
    rw [continuation,continuation,twice,twice]
    exact h
  · rintro ⟨a,b,h⟩
    change p (swap (graft x a)) ≠ p (swap (graft x b)) at h
    rw [continuation,continuation] at h
    exact ⟨swap a,swap b,h⟩

theorem order (x y) : before (swap x) (swap y) ↔ before x y := by
  refine (extension _ _).trans (Iff.trans ?_ (extension _ _).symm)
  constructor
  · rintro ⟨z,h⟩
    have e := congrArg swap h
    rw [continuation,twice,twice] at e
    exact ⟨_,e⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,continuation x z⟩

-- No renaming of the four profiles can implement this symmetry.
theorem profiles :
    ¬ ∃ f : Content.Profile → Content.Profile, ∀ x, Content.content (swap x) = f (Content.content x) := by
  rintro ⟨f,h⟩
  have e : false = true := congrArg Prod.fst ((h construct).trans (h (tick construct)).symm)
  cases e

def other (x) := graft x (pile construct)

theorem conjugate (x) : swap (τ x) = other (swap x) := by
  rw [← graftStep]
  exact continuation x _

-- Cover in a preorder allows only changes invisible in both directions.
def Immediate (a b) :=
  before a b ∧ ¬before b a ∧ ∀ y, before a y → before y b → before y a ∨ before b y

private theorem moduloSign (x a) (h : a = construct ∨ a = refute) :
    before (graft x a) x := by
  rcases h with rfl|rfl
  · rw [graftUnit]
    exact (extension _ _).mpr ⟨_,(graftUnit x).symm⟩
  · exact (extension _ _).mpr ⟨_,(signChangeTwice _).symm⟩

theorem tickCover (x) : Immediate x (τ x) := by
  refine ⟨(strict x).1,(strict x).2,?_⟩
  intro y l r
  obtain ⟨a,rfl⟩ := (extension _ _).mp l
  obtain ⟨b,e⟩ := (extension _ _).mp r
  rw [← graftStep,graftAssoc] at e
  have c := Vocabulary.graftCancel x e
  cases a with
  | construct => exact .inl (moduloSign x _ (.inl rfl))
  | refute => exact .inl (moduloSign x _ (.inr rfl))
  | tick t =>
    right
    rw [← graftStep,e,← graftAssoc]
    apply moduloSign
    have u : construct = graft t b := tick.inj c
    cases t with
    | construct => exact .inl u.symm
    | refute => exact .inr ((involution b).symm.trans (congrArg dual u.symm))
    | _ => cases u
  | _ => cases c

theorem otherCover (x) : Immediate x (other x) := by
  have h := tickCover (swap x)
  rw [show τ (swap x) = swap (other x) by
    exact (twice _).symm.trans (congrArg swap (by rw [conjugate,twice]))] at h
  refine ⟨(order _ _).mp h.1,fun e => h.2.1 ((order _ _).mpr e),?_⟩
  intro y l r
  exact (h.2.2 (swap y) ((order _ _).mpr l) ((order _ _).mpr r)).imp
    (order _ _).mp (order _ _).mp

theorem alternative :
    Causal other ∧ (∀ x, Immediate x (other x)) ∧
    (∀ x n, other x ≠ advance n x) ∧ ¬ Definable other := by
  have c : Causal other := fun x => (otherCover x).1
  have ne (x n) : other x ≠ advance n x := by
    intro e
    rw [← graftAdvance] at e
    have eq : pile construct = advance n construct := Vocabulary.graftCancel x e
    have h := elapsed n construct
    rw [← eq] at h
    change 0 = 0+n at h
    rw [Nat.zero_add] at h
    subst n
    cases eq
  exact ⟨c,otherCover,ne,fun d => by
    obtain ⟨n,h⟩ := (powers d).mp c
    exact ne construct n (h _)⟩

end N.Futures.Exchange

/-! A stricter test of the ambiguity. Preserve one positive wire at
birth and require a uniform continuation that goes exactly one cover.
Even with no N syntax, this leaves precisely two possibilities. -/
namespace N.Futures.Exchange
open Category ToN.Clock

private theorem endpoint {a b} (p : Spin.sign a = true) (e : construct = graft a b) :
    a = construct := by
  cases a with
  | construct => rfl
  | refute => cases p
  | _ => cases e

private theorem oneWire {x} (h : Immediate construct x)
    (w : width x = 1) (p : Spin.sign x = true) :
    x = tick construct ∨ x = pile construct := by
  cases x with
  | construct => exact (h.2.1 h.1).elim
  | refute => cases p
  | parallel a b | sequence a b =>
    have two : 1+1 ≤ width a + width b := Nat.add_le_add (wide a) (wide b)
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans two (Nat.le_of_eq w)))
  | tick a =>
    have k := tickCover construct
    have r := (h.2.2 _ k.1 ((extension _ _).mpr ⟨a,rfl⟩)).resolve_left k.2.1
    obtain ⟨b,e⟩ := (extension _ _).mp r
    exact .inl (congrArg tick (endpoint p (tick.inj e)))
  | pile a =>
    have k := otherCover construct
    have r := (h.2.2 _ k.1 ((extension _ _).mpr ⟨a,rfl⟩)).resolve_left k.2.1
    obtain ⟨b,e⟩ := (extension _ _).mp r
    exact .inr (congrArg pile (endpoint p (pile.inj e)))

def Single (f : Category → Category) :=
  Right f ∧ width (f construct) = 1 ∧ Spin.sign (f construct) = true ∧
  Immediate construct (f construct)

theorem exactlyTwo (f) :
    Single f ↔ (∀ x, f x = τ x) ∨ (∀ x, f x = other x) := by
  constructor
  · rintro ⟨r,w,p,h⟩
    rcases oneWire h w p with a|b
    · exact .inl (fun x => by rw [rightIff.mp r,a,graftStep])
    · exact .inr (fun x => by rw [rightIff.mp r,b]; rfl)
  · rintro (e|e)
    · refine ⟨rightIff.mpr (fun x => ?_),?_⟩
      · rw [e,e]; exact (graftStep x).symm
      · rw [e]; exact ⟨rfl,rfl,tickCover construct⟩
    · refine ⟨rightIff.mpr (fun x => ?_),?_⟩
      · rw [e,e]; rfl
      · rw [e]; exact ⟨rfl,rfl,otherCover construct⟩

-- A single bit suffices for this class. The two clocks already
-- agree on branching, orientation at birth and strict minimal growth.
theorem oneBit {f} (s : Single f) :
    (∀ x, f x = τ x) ↔ f construct ≠ pile construct := by
  constructor
  · intro h; rw [h]; intro e; cases e
  · intro ne
    exact ((exactlyTwo f).mp s).resolve_right (fun h => ne (h _))

end N.Futures.Exchange

/-! ### Can the Compass orient a sequence?

Reverse the children of every sequence and keep all other constructors.
This change of coordinates preserves even labelled continuation by graft,
the clock, and the contents of each shell. It exchanges two conventions
for executing a sequence. Both give exactly the same set of unary actions.
-/
namespace N.Futures.Serial
open Category Content

def mirror : Category → Category
  | construct => construct
  | refute => refute
  | pile a => pile (mirror a)
  | tick a => tick (mirror a)
  | parallel a b => parallel (mirror a) (mirror b)
  | sequence a b => sequence (mirror b) (mirror a)

theorem twice (x) : mirror (mirror x) = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

theorem plain {x} (p : Plain x) : mirror x = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile (h p)
  | tick _ h => exact congrArg tick (h p)
  | parallel _ _ l r => exact paired parallel (l p.1) (r p.2)
  | sequence _ _ _ _ => exact False.elim p

theorem polarity (x) : mirror (dual x) = dual (mirror x) := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence l r

theorem labelled (x y) : mirror (graft x y) = graft (mirror x) (mirror y) := by
  induction x with
  | construct => rfl
  | refute => exact polarity _
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ l r => exact paired parallel l r
  | sequence _ _ l r => exact paired sequence r l

theorem clock (x) : mirror (τ x) = τ (mirror x) := by
  rw [← graftStep, labelled]; exact graftStep _

theorem sign (x) : mirror (Spin.changeSign x) = Spin.changeSign (mirror x) :=
  labelled x refute

theorem profile (x) : content (mirror x) = content x := by
  induction x with
  | construct | refute => rfl
  | tick _ h => exact h
  | pile _ h => exact congrArg (fun c => (true,c.2)) h
  | parallel a b l r =>
    change ((content (mirror a)).1 || (content (mirror b)).1,true) = _
    rw [l,r]; rfl
  | sequence a b l r =>
    change join (content (mirror b)) (content (mirror a)) = join (content a) (content b)
    rw [l,r]; exact Prod.ext (Bool.or_comm _ _) (Bool.or_comm _ _)

theorem compass (x y) : before (mirror x) (mirror y) ↔ before x y := by
  apply Iff.trans (extension _ _)
  apply Iff.trans _ (extension _ _).symm
  constructor
  · rintro ⟨c,e⟩
    have p := congrArg mirror e
    rw [twice,labelled,twice] at p
    exact ⟨_,p⟩
  · rintro ⟨c,rfl⟩
    exact ⟨_,labelled _ _⟩

-- All candidate unary actions are unchanged. Which tree names each one?
def backward (r x : Category) := act (mirror r) x

theorem sameFamily (g : Category → Category) :
    (∃ r, ∀ x, backward r x = g x) ↔ (∃ r, ∀ x, act r x = g x) := by
  constructor
  · rintro ⟨r,h⟩; exact ⟨mirror r,h⟩
  · rintro ⟨r,h⟩; exact ⟨mirror r,fun x => (congrArg (fun t => act t x) (twice r)).trans (h x)⟩

theorem sameOutsideSequences {r} (p : Plain r) (x) : backward r x = act r x :=
  congrArg (fun t => act t x) (plain p)

theorem sameContent (r x) : content (backward r x) = content (act r x) := by
  unfold backward
  rw [combine,profile,combine]

theorem conjugate (r x) : mirror (act r x) = backward (mirror r) (mirror x) := by
  unfold backward
  rw [twice,superposition,labelled,plain (plainAction r (x := construct) trivial)]
  exact (superposition r _).symm

def probe := sequence (pile construct) (tick construct)

theorem disagree : act probe construct ≠ backward probe construct :=
  fun e => by cases e

-- An assignment selected intrinsically must commute with any symmetry of
-- the supplied data, including this one. Neither orientation does.
theorem obstruction :
    (¬ ∀ r x, mirror (act r x) = act (mirror r) (mirror x)) ∧
    (¬ ∀ r x, mirror (backward r x) = backward (mirror r) (mirror x)) :=
  ⟨fun h => disagree (h probe construct),fun h => disagree (h probe construct).symm⟩

-- Allow only a single uniform choice of serial order across the language.
-- The other constructors have the same interpretation in both cases.
abbrev Rule := Category → Category → Category

structure SerialRule (f : Rule) : Prop where
  pos : ∀ x, f construct x = x
  neg : ∀ x, f refute x = dual x
  up : ∀ a x, f (pile a) x = pile (f a x)
  next : ∀ a x, f (tick a) x = tick (f a x)
  fork : ∀ a b x, f (parallel a b) x = parallel (f a x) (f b x)
  order : (∀ a b x, f (sequence a b) x = f a (f b x)) ∨
          (∀ a b x, f (sequence a b) x = f b (f a x))

theorem both : SerialRule act ∧ SerialRule backward :=
  ⟨⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
      .inl (fun _ _ _ => rfl)⟩,
   ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
      .inr (fun _ _ _ => rfl)⟩⟩

-- A single directed observation suffices. Which operand supplies the prefix?
theorem orient {f} (h : SerialRule f) :
    before (pile construct) (f probe construct) ↔ ∀ r x, f r x = act r x := by
  constructor
  · intro e
    rcases h.order with u|u
    · intro r x
      induction r generalizing x with
      | construct => exact h.pos x
      | refute => exact h.neg x
      | pile _ a => exact (h.up _ _).trans (congrArg pile (a x))
      | tick _ a => exact (h.next _ _).trans (congrArg tick (a x))
      | parallel _ _ l r => exact (h.fork _ _ _).trans (paired parallel (l x) (r x))
      | sequence a b l r => exact (u _ _ _).trans ((l _).trans (congrArg (act a) (r x)))
    · unfold probe at e
      rw [u,h.next] at e
      obtain ⟨c,p⟩ := (extension _ _).mp e
      cases p
  · intro e
    rw [e]
    exact (extension _ _).mpr ⟨tick construct,rfl⟩

end N.Futures.Serial

/-! ### The Compass with both tick positions still misses a distinction

A shared continuation increases every branch's tick depth by the same
amount. At an unequal parallel fork, the deeper child already contains
a tick. On that side interchange a leading tick with a pile on a tick.
This recoding is its own inverse. It fixes every signed history and
transports every completion, but changes agreement on the four profiles.
-/
namespace N.Futures.Recoding
open Category Content Content.History

private theorem tallerComm (m n) : taller m n = taller n m := by
  induction m generalizing n with
  | zero => cases n <;> rfl
  | succ m ih => cases n with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (ih n)

private theorem tallerAdd (m n k) : taller (m+k) (n+k) = taller m n + k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem depthDual (x) : height (dual x) = height x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact h
  | tick _ h => exact congrArg Nat.succ h
  | parallel _ _ h k => exact (congr (congrArg taller h) k).trans rfl
  | sequence _ _ h k => exact (congr (congrArg taller k) h).trans (tallerComm _ _)

private theorem depth (x y) : height (graft x y) = height x + height y := by
  induction x with
  | construct => exact (Nat.zero_add _).symm
  | refute => exact (depthDual _).trans (Nat.zero_add _).symm
  | pile _ h => exact h
  | tick _ h => exact (congrArg Nat.succ h).trans (Nat.succ_add _ _).symm
  | parallel _ _ h k | sequence _ _ h k =>
    exact (congr (congrArg taller h) k).trans (tallerAdd _ _ _)

private def switch : Category → Category
  | tick a => pile (tick a)
  | pile (tick a) => tick a
  | pile construct => pile construct
  | pile refute => pile refute
  | pile (pile a) => pile (pile a)
  | pile (parallel a b) => pile (parallel a b)
  | pile (sequence a b) => pile (sequence a b)
  | construct => construct
  | refute => refute
  | parallel a b => parallel a b
  | sequence a b => sequence a b

private theorem switchTwice (x) : switch (switch x) = x := by
  cases x with
  | pile a => cases a <;> rfl
  | _ => rfl

private theorem switchDual (x) : switch (dual x) = dual (switch x) := by
  cases x with
  | pile a => cases a <;> rfl
  | _ => rfl

private theorem switchDepth (x) : height (switch x) = height x := by
  cases x with
  | pile a => cases a <;> rfl
  | _ => rfl

private theorem switchGraft (x y) (h : 0 < height x) :
    switch (graft x y) = graft (switch x) y := by
  cases x with
  | construct | refute => exact False.elim (Nat.lt_irrefl 0 h)
  | pile a =>
    cases a with
    | construct | refute => exact False.elim (Nat.lt_irrefl 0 h)
    | _ => rfl
  | _ => rfl

def recode : Category → Category
  | construct => construct
  | refute => refute
  | pile x => pile (recode x)
  | tick x => tick (recode x)
  | parallel a b =>
    parallel (if height b < height a then switch (recode a) else recode a) (recode b)
  | sequence a b => sequence (recode a) (recode b)

theorem levels (x) : height (recode x) = height x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact h
  | tick _ h => exact congrArg Nat.succ h
  | sequence _ _ h k => exact (congr (congrArg taller h) k).trans rfl
  | parallel a b h k =>
    rw [recode]
    split
    · exact (congr (congrArg taller ((switchDepth _).trans h)) k).trans rfl
    · exact (congr (congrArg taller h) k).trans rfl

private theorem recodeSwitch (x) : recode (switch x) = switch (recode x) := by
  cases x with
  | pile a => cases a <;> rfl
  | _ => rfl

theorem twice (x) : recode (recode x) = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | sequence _ _ h k => exact (congr (congrArg sequence h) k).trans rfl
  | parallel a b h k =>
    rw [recode]
    split
    · rename_i p
      rw [recode,levels,switchDepth,levels,ite_eq_left p,recodeSwitch,switchTwice,h,k]
    · rename_i p
      rw [recode,levels,levels,ite_eq_right p,h,k]

theorem signs (x) : recode (dual x) = dual (recode x) := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | sequence _ _ h k => exact (congr (congrArg sequence k) h).trans rfl
  | parallel a b h k =>
    rw [dual,recode,recode,dual,depthDual,depthDual,h,k]
    split
    · rw [switchDual]
    · rfl

theorem substitution (x y) : recode (graft x y) = graft (recode x) (recode y) := by
  induction x with
  | construct => rfl
  | refute => exact signs y
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | sequence _ _ h k => exact (congr (congrArg sequence h) k).trans rfl
  | parallel a b h k =>
    rw [graft,recode,recode,graft,depth,depth,h,k]
    by_cases p : height b < height a
    · have pos : 0 < height (recode a) := by
        rw [levels]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) p
      rw [ite_eq_left p,ite_eq_left (Nat.add_lt_add_right p _),switchGraft _ _ pos]
    · rw [ite_eq_right p,ite_eq_right (fun e => p (Nat.add_lt_add_iff_right.mp e))]

theorem clocks (x) : recode (tick x) = tick (recode x) ∧ recode (τ x) = τ (recode x) :=
  ⟨rfl,by rw [← graftStep,substitution]; exact graftStep _⟩

theorem order (x y) : before (recode x) (recode y) ↔ before x y := by
  refine (extension _ _).trans (Iff.trans ?_ (extension _ _).symm)
  constructor
  · rintro ⟨z,h⟩
    exact ⟨recode z,by rw [← twice y,h,substitution,twice]⟩
  · rintro ⟨z,h⟩
    exact ⟨recode z,by rw [h,substitution]⟩

theorem questions (x) (p : Category → Bool) :
    openBit (recode x) p ↔ openBit x (fun z => p (recode z)) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨recode a,recode b,?_⟩
    change p (recode (graft x (recode a))) ≠ p (recode (graft x (recode b)))
    rw [substitution,substitution,twice,twice]
    exact h
  · rintro ⟨a,b,h⟩
    exact ⟨recode a,recode b,by rw [← substitution,← substitution]; exact h⟩

private theorem switchPlain (x) : Plain (switch x) ↔ Plain x := by
  cases x with
  | pile a => cases a <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem plain (x) : Plain (recode x) ↔ Plain x := by
  induction x with
  | construct | refute | sequence => exact Iff.rfl
  | pile _ h | tick _ h => exact h
  | parallel a b h k =>
    rw [recode]
    split
    · exact and_congr ((switchPlain _).trans h) k
    · exact and_congr h k

theorem plainAction {x} (u : Plain x) (y) :
    recode (act x y) = act (recode x) (recode y) := by
  rw [← graftPlain u,substitution,graftPlain ((plain _).mpr u)]

theorem fixed {x} (u : uniformFork x) : recode x = x := by
  induction x with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile (h u)
  | tick _ h => exact congrArg tick (h u)
  | sequence => exact False.elim u
  | parallel a b h _ =>
    obtain ⟨rfl,v⟩ := (show a = b ∧ uniformFork a from u)
    rw [recode,ite_eq_right (Nat.lt_irrefl _),h v]

theorem histories (s xs) : recode (encode s xs) = encode s xs :=
  fixed ((fragmentIff _).mp (fourSuffice s xs))

theorem splitProfile :
    ∃ x y, content x = content y ∧ content (recode x) ≠ content (recode y) :=
  ⟨parallel (tick construct) construct, parallel construct construct,
    rfl,fun h => Bool.noConfusion (congrArg Prod.fst h)⟩

end N.Futures.Recoding

/-! ### Deriving the observations before defining superposition

A positive answer persists along the Compass. A state indistinguishable
from the empty one may stand in for it when supplying a continuation.
At a join, a positive answer on either side stays visible, and two
empty readings give the reading of the empty join. Only two individual
states are required to be silent. No execution operation, profile,
global clock law or Boolean addition rule occurs in these conditions.
-/
namespace N.Futures.Observation
open Category Content

def joinAt (fork : Bool) : Category → Category → Category :=
  if fork then parallel else sequence

structure Probe (p : Category → Bool) : Prop where
  persistent : ∀ x y, before x y → p x = true → p y = true
  continuation : ∀ x y, p x = p construct → p (graft x y) = p y
  visible : ∀ b x y, (p x || p y) = true → p (joinAt b x y) = true
  empty : ∀ b x y, p x = p construct → p y = p construct →
    p (joinAt b x y) = p (joinAt b construct construct)
  delay : p (tick construct) = p construct
  serial : p (sequence construct construct) = p construct

variable {p : Category → Bool}

private theorem starts (h : Probe p) {x} (e : p x = false) : p construct = false := by
  cases d : p construct with
  | false => rfl
  | true => exact Bool.noConfusion (e.symm.trans
      (h.persistent construct x ((extension _ _).mpr ⟨x,rfl⟩) d))

theorem Probe.accumulate (h : Probe p) (x y) : p (graft x y) = (p x || p y) := by
  cases e : p x with
  | false => exact h.continuation x y (e.trans (starts h e).symm)
  | true => exact h.persistent x _ ((extension _ _).mpr ⟨y,rfl⟩) e

theorem Probe.join (h : Probe p) (b x y) :
    p (joinAt b x y) = (p (joinAt b construct construct) || (p x || p y)) := by
  cases t : (p x || p y) with
  | true => exact (h.visible b x y t).trans (Bool.or_true _).symm
  | false =>
    have z : ∀ a b : Bool, (a || b) = false → a = false ∧ b = false := by decide
    obtain ⟨a,c⟩ := z _ _ t
    have d := (starts h a).symm
    exact (h.empty b x y (a.trans d) (c.trans d)).trans (Bool.or_false _).symm

private theorem zero (h : Probe p) (x) : (p x || p construct) = p x :=
  (h.accumulate x construct).symm.trans (congrArg p (graftUnit x))

private theorem serialJoin (h : Probe p) (x y) :
    p (sequence x y) = (p x || p y) := by
  have e : p (sequence x y) = (p (sequence construct construct) || (p x || p y)) :=
    h.join false x y
  rw [e,h.serial,← Bool.or_assoc,Bool.or_comm (p construct),zero h]

-- Executing a sequence can alter the tree. It cannot alter this observation.
theorem Probe.execute (h : Probe p) (x) : p (act x construct) = p x := by
  induction x with
  | construct | refute => rfl
  | pile a i =>
    change p (graft (pile construct) (act a construct)) = p (graft (pile construct) a)
    rw [h.accumulate,h.accumulate,i]
  | tick a i =>
    change p (graft (tick construct) (act a construct)) = p (graft (tick construct) a)
    rw [h.accumulate,h.accumulate,i]
  | parallel a b i j =>
    change p (joinAt true (act a construct) (act b construct)) = p (joinAt true a b)
    rw [h.join,h.join true a b,i,j]
  | sequence a b i j =>
    rw [act,superposition a (act b construct),h.accumulate,i,j,serialJoin h]

theorem Probe.test (h : Probe p) : Test p where
  time x := by rw [← graftStep,h.accumulate,h.delay,zero h]
  interaction x y := by rw [superposition,h.accumulate,h.execute]
  visible := h.visible true
  localFork x y u v i j := by
    change p (joinAt true x y) = p (joinAt true u v)
    rw [h.join,h.join true u v,i,j]

private theorem onGraft (h : Test p) (x y) : p (graft x y) = (p x || p y) := by
  induction x with
  | construct => exact h.interaction construct y
  | refute => exact h.interaction refute y
  | pile a i =>
    have e (t) : p (pile t) = (p (pile construct) || p t) := h.interaction (pile construct) t
    rw [graft,e,e a,i,Bool.or_assoc]
  | tick a i => rw [graft,h.step,h.step,i]
  | parallel a b i j =>
    rw [graft,h.fork,h.fork a b,i,j]
    have e : ∀ w x y z : Bool,
        (w || ((x || z) || (y || z))) = ((w || (x || y)) || z) := by decide
    exact e _ _ _ _
  | sequence a b i j =>
    rw [graft,h.sequence,h.sequence,i,j]
    have e : ∀ x y z : Bool, ((x || z) || (y || z)) = ((x || y) || z) := by decide
    exact e _ _ _

theorem exactTests : Probe p ↔ Test p := by
  refine ⟨Probe.test,fun h => ?_⟩
  refine ⟨fun x y f => (Content.Compass.potentials x y).mp (coarse f) p h,
    ?_,?_,?_,h.step _,(h.sequence _ _).trans (Bool.or_self _)⟩
  · intro x y e
    rw [onGraft h,e]
    exact (h.interaction construct y).symm
  · intro b x y e
    cases b with
    | false => exact (h.sequence x y).trans e
    | true => exact h.visible x y e
  · intro b x y a c
    cases b with
    | true => exact h.localFork _ _ _ _ a c
    | false =>
      exact (h.sequence x y).trans
        ((congr (congrArg Bool.or a) c).trans (h.sequence _ _).symm)

theorem four (x y) :
    (∀ p, Probe p → p x = p y) ↔ content x = content y :=
  Iff.trans ⟨fun f p h => f p (exactTests.mpr h),fun f p h => f p h.test⟩
    (distinguishIff _ _)

end N.Futures.Observation

/-! ### How much information must the Compass carry between histories?

The immediate edges on positive histories were recovered by Futures.minimalRule.
To transport a history into the future of another one, require its starting
point and the observation of each elementary move to survive. Do these data
force superposition? Even fixing the clock, associativity and every aggregate
presence test, we need to distinguish the three non-vacuum *moves*.
-/
namespace N.Content.History.Transport
open N.Futures

abbrev Product := Record → Record → Record
def earlier (x y : Record) := before (encode true x) (encode true y)
def agrees (m : Product) := ∀ x y, encode true (m x y) = act (encode true x) (encode true y)

private theorem prefixIff (x y) : earlier x y ↔ ∃ z, y = x ++ z :=
  (onHistories x y).trans (continuation x y)

private theorem agreesIff (m) : agrees m ↔ ∀ x y, m x y = x ++ y :=
  ⟨fun h x y => (recover ((h x y).trans (interact true true x y))).2,
   fun h x y => (congrArg (encode true) (h x y)).trans (interact true true x y).symm⟩

-- A marking reads the incoming edge, even when previous shells mask it.
-- The vacuum edge is already distinguished by τ.
variable {A : Type} (mark : Profile → A)

def same (p q : Profile) := (p = vacant ↔ q = vacant) ∧ mark p = mark q

structure Local (m : Product) : Prop where
  start : ∀ x, m x [] = x
  move : ∀ x y p, ∃ q, m x (y ++ [p]) = m x y ++ [q] ∧ same mark p q

structure Global (m : Product) : Prop where
  unit : ∀ y, m [] y = y
  assoc : ∀ x y z, m (m x y) z = m x (m y z)
  clock : ∀ x y, encode true (m x (y ++ [vacant])) = τ (encode true (m x y))
  order : ∀ x y z, earlier (m x y) (m x z) ↔ earlier y z
  onto : ∀ x z, earlier x z ↔ ∃ y, m x y = z
  aggregate : ∀ x y p, Test p →
    p (encode true (m x y)) = p (act (encode true x) (encode true y))

theorem transport {m} (h : Local mark m)
    (sep : ∀ p q, same mark p q → p = q) : agrees m := by
  refine (agreesIff m).mpr ?_
  intro x y
  have path := (reachShell [] y).mpr ((continuation [] y).mpr ⟨y,rfl⟩)
  induction path with
  | here => exact (h.start x).trans (appendEmpty x).symm
  | @step y z _ e ih =>
    obtain ⟨p,rfl⟩ := e
    obtain ⟨q,k,r⟩ := h.move x y p
    rw [k,← sep p q r,ih,associate]

-- Relabel the second shell only after a joint first shell. This is
-- invisible from the aggregate profile, which is already saturated.
private def bend (f : Profile → Profile) : Record → Record
  | [] => []
  | p :: xs => match xs with
    | [] => [p]
    | q :: ys => p :: (if p.1 && p.2 then f q else q) :: ys

private theorem moveBend (f x p) :
    bend f (x ++ [p]) = bend f x ++ [p] ∨ bend f (x ++ [p]) = bend f x ++ [f p] := by
  cases x with
  | nil => exact .inl rfl
  | cons h t =>
    rcases h with ⟨a,b⟩
    cases a <;> cases b <;> cases t <;> first | exact .inl rfl | exact .inr rfl

private theorem bendTwice {f} (inv : ∀ p, f (f p) = p) (x) : bend f (bend f x) = x := by
  cases x with
  | nil => rfl
  | cons h t =>
    rcases h with ⟨a,b⟩
    cases a <;> cases b <;> cases t with
    | nil => rfl
    | cons p t => first | rfl | exact congrArg (fun i => joint :: i :: t) (inv p)

private theorem invisible (f x) : summary (bend f x) = summary x := by
  cases x with
  | nil => rfl
  | cons h t =>
    rcases h with ⟨a,b⟩
    cases a <;> cases b <;> cases t <;> rfl

private theorem bendBefore (f) {x y} (h : earlier x y) : earlier (bend f x) (bend f y) := by
  have path := (reachShell x y).mpr ((onHistories x y).mp h)
  clear h
  refine (onHistories _ _).mpr ((reachShell _ _).mp ?_)
  induction path with
  | here => exact .here
  | @step y z _ step ih =>
    obtain ⟨p,rfl⟩ := step
    rcases moveBend f y p with e | e <;> exact .step ih ⟨_,e⟩

private def shifted (f : Profile → Profile) (x y : Record) :=
  bend f (bend f x ++ bend f y)

private theorem localShift {f} (inv : ∀ p, f (f p) = p)
    (fixes : ∀ p, same mark p (f p)) : Local mark (shifted f) := by
  constructor
  · intro x
    exact (congrArg (bend f) (appendEmpty _)).trans (bendTwice inv x)
  intro x y p
  have step (q) (e : bend f (y ++ [p]) = bend f y ++ [q]) (s : same mark p q) :
      ∃ r, shifted f x (y ++ [p]) = shifted f x y ++ [r] ∧ same mark p r := by
    unfold shifted
    rw [e,← associate]
    rcases moveBend f (bend f x ++ bend f y) q with k | k
    · exact ⟨q,k,s⟩
    exact ⟨_,k,s.1.trans (fixes q).1,s.2.trans (fixes q).2⟩
  rcases moveBend f y p with e|e
  · exact step p e ⟨Iff.rfl,rfl⟩
  exact step _ e (fixes p)

private theorem globalShift {f} (inv : ∀ p, f (f p) = p)
    (fixes : ∀ p, same mark p (f p)) : Global (shifted f) := by
  have reflect (x y) : earlier (bend f x) (bend f y) ↔ earlier x y := by
    refine ⟨fun e => ?_,bendBefore f⟩
    have r := bendBefore f e
    rw [bendTwice inv,bendTwice inv] at r
    exact r
  constructor
  · intro y; exact bendTwice inv y
  · intro x y z
    unfold shifted
    rw [bendTwice inv,bendTwice inv,associate]
  · intro x y
    obtain ⟨q,e,h⟩ := (localShift mark inv fixes).move x y vacant
    rw [e,h.1.mp rfl]
    exact (advance _ _).symm
  · intro x y z
    unfold shifted
    refine (reflect _ _).trans (Iff.trans ?_ (reflect y z))
    refine (prefixIff _ _).trans (Iff.trans ?_ (prefixIff (bend f y) _).symm)
    constructor
    · rintro ⟨w,e⟩
      rw [associate] at e
      exact ⟨w,List.append_cancel_left e⟩
    · rintro ⟨w,e⟩
      exact ⟨w,by rw [e,associate]⟩
  · intro x z
    refine (reflect x z).symm.trans ((prefixIff _ _).trans ?_)
    constructor
    · rintro ⟨w,e⟩
      refine ⟨bend f w,?_⟩
      unfold shifted
      rw [bendTwice inv,← e,bendTwice inv]
    · rintro ⟨w,rfl⟩
      exact ⟨bend f w,bendTwice inv _⟩
  · intro x y p hp
    have joined (u v : Record) : summary (u ++ v) = join (summary u) (summary v) := by
      have a := combine (encode true u) (encode true v)
      rw [interact,observe,observe,observe] at a
      exact a
    rw [interact]
    apply (sameTests _ _ _ _).mpr _ p hp
    unfold shifted
    rw [invisible,joined,joined,invisible,invisible]

private def exchange (a b x : Profile) : Profile :=
  if x = a then b else if x = b then a else x

theorem alternative (a b) (s : same mark a b) (ne : a ≠ b) :
    ∃ m, Local mark m ∧ Global m ∧ m [joint] [a] = [joint,b] ∧ ¬ agrees m := by
  have ab : exchange a b a = b := by rw [exchange,ite_eq_left rfl]
  have ba : exchange a b b = a := by rw [exchange,ite_eq_right (Ne.symm ne),ite_eq_left rfl]
  have ends (x) : exchange a b (exchange a b x) = x ∧ same mark x (exchange a b x) := by
    by_cases h : x = a
    · cases h; rw [ab,ba]; exact ⟨rfl,s⟩
    by_cases k : x = b
    · cases k; rw [ba,ab]; exact ⟨rfl,s.1.symm,s.2.symm⟩
    have eq : exchange a b x = x := by rw [exchange,ite_eq_right h,ite_eq_right k]
    rw [eq,eq]
    exact ⟨rfl,Iff.rfl,rfl⟩
  have inv := fun x => (ends x).1
  have fixed := fun x => (ends x).2
  have e : shifted (exchange a b) [joint] [a] = [joint,b] :=
    congrArg (fun i => [joint,i]) ab
  refine ⟨_,localShift mark inv fixed,globalShift mark inv fixed,e,fun h => ne ?_⟩
  exact (List.cons.inj (List.cons.inj (((agreesIff _).mp h [joint] [a]).symm.trans e)).2).1

def forces := ∀ m, Local mark m → Global m → agrees m

theorem exactBoundary : forces mark ↔ ∀ p q, same mark p q → p = q := by
  refine ⟨fun h p q e => ?_,fun h _ loc _ => transport mark loc h⟩
  by_cases k : p = q
  · exact k
  obtain ⟨m,l,g,_,w⟩ := alternative mark p q e k
  exact (w (h m l g)).elim

-- The class is inhabited for every choice of observable.
theorem realized : ∃ m, Local mark m ∧ Global m ∧ agrees m := by
  have e (p : Profile) : same mark p (id p) := ⟨Iff.rfl,rfl⟩
  have inv (p : Profile) : id (id p) = p := rfl
  have b (x : Record) : bend id x = x := by
    cases x with
    | nil => rfl
    | cons h t =>
      rcases h with ⟨a,c⟩
      cases a <;> cases c <;> cases t <;> rfl
  refine ⟨_,localShift mark inv e,globalShift mark inv e,(agreesIff _).mpr ?_⟩
  intro x y
  unfold shifted
  rw [b,b,b]

theorem oneBit (c : Profile → Bool) : ¬ forces c := by
  intro h
  have u := (exactBoundary c).mp h
  have clash : ∀ a b d : Bool, a = b ∨ a = d ∨ b = d := by decide
  rcases clash (c spin) (c field) (c joint) with e|e|e
  · exact (by decide : spin ≠ field) (u spin field ⟨by decide,e⟩)
  · exact (by decide : spin ≠ joint) (u spin joint ⟨by decide,e⟩)
  · exact (by decide : field ≠ joint) (u field joint ⟨by decide,e⟩)

theorem unmarked :
    ∃ m, Local (fun _ => ()) m ∧ Global m ∧
      m [joint] [spin] = [joint,field] ∧ ¬ agrees m :=
  alternative (fun _ => ()) spin field ⟨by decide,rfl⟩ (by decide)

open ToN.Clock

-- Measure the incoming edge before it is combined with the earlier history.
theorem twoClocks (m : Product) :
    agrees m ↔ (∀ x, m x [] = x) ∧ ∀ x y p, ∃ q,
      m x (y ++ [p]) = m x y ++ [q] ∧
      (orderMatters (encode true [p]) ↔ orderMatters (encode true [q])) ∧
      (moreTicks (encode true [p]) ↔ moreTicks (encode true [q])) := by
  constructor
  · intro e
    have g := (agreesIff m).mp e
    refine ⟨fun x => (g x []).trans (appendEmpty x),fun x y p => ⟨p,?_,Iff.rfl,Iff.rfl⟩⟩
    rw [g,g,associate]
  · rintro ⟨a,b⟩
    refine transport id ⟨a,?_⟩ (fun _ _ h => h.2)
    intro x y p
    obtain ⟨q,e,r,k⟩ := b x y p
    have sameTest := (completeTests _ _).mpr ⟨r,k⟩
    have sameShell := (sameTests true true [p] [q]).mp sameTest
    have single (u : Profile) : summary [u] = u := by
      rcases u with ⟨a,c⟩
      cases a <;> cases c <;> rfl
    rw [single,single] at sameShell
    cases sameShell
    exact ⟨_,e,Iff.rfl,rfl⟩

end N.Content.History.Transport

/-! ### Entropy of a merge by finite comparison

The archive (738f3c9, ToN/Kernel/Time.lean, strict_erasure_drop)
uses a logarithm interface. For positive counts m,n under the first
measure and a,b under the second, compare the positive integers

    fine   = m^m n^n (a+b)^(m+n)
    coarse = a^m b^n (m+n)^(m+n).

Their ratio is the exponential of the relative entropy lost on merging
the cells, in count units. All the comparisons below use natural numbers.
They work for unequal totals, with no division or analytic hypotheses.
-/
namespace FTN.Erasure.Entropy
open Arithmetic

private theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]

private theorem powers (a b n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ,
      mulAssoc, mulAssoc, swap (b^n)]

private theorem split (a m n : Nat) : a^(m+n) = a^m*a^n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ,mulAssoc]

-- Replace two entries straddling the mean by the mean and one remainder.
-- The gain in the product is precisely the product of the two distances.
private theorem smooth {x a y : Nat} (l : x ≤ a) (h : a ≤ y) :
    ∃ z, x+y = a+z ∧ x*y ≤ a*z ∧ (x < a → a < y → x*y < a*z) := by
  obtain ⟨u,rfl⟩ := Nat.le.dest l
  obtain ⟨v,rfl⟩ := Nat.le.dest h
  have e : x*(x+u+v) + u*v = (x+u)*(x+v) := by
    rw [Nat.mul_add x (x+u),Nat.add_assoc,← addMul, Nat.mul_comm x (x+u),← Nat.mul_add]
  refine ⟨x+v,by rw [Nat.add_left_comm, Nat.add_assoc],e ▸ Nat.le_add_right _ _,fun p q => ?_⟩
  rw [← e]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.lt_of_add_lt_add_left p) (Nat.lt_of_add_lt_add_left q))

private def Ind (a x y k : Nat) : Prop :=
  ∀ m n z, m+n = k → m*x+n*y+z = (k+1)*a → x^m*y^n*z ≤ a^(k+1)

private theorem takeOne {a x y k : Nat} (ih : Ind a x y k) {m n z w : Nat}
    (size : m+1+n = k+1) (sum : (m+1)*x+n*y+z = (k+1+1)*a)
    (s : x+z = a+w) (p : x*z ≤ a*w) : x^(m+1)*y^n*z ≤ a^(k+1+1) := by
  rw [Nat.succ_add] at size
  have eq : m*x+n*y+w = (k+1)*a := by
    rw [Nat.succ_mul,Nat.add_right_comm (m*x),Nat.add_assoc (m*x+n*y),s,
      Nat.add_left_comm (m*x+n*y) a,Nat.succ_mul (k+1), Nat.add_comm ((k+1)*a)] at sum
    exact addCancel sum
  have step := Nat.mul_le_mul_left (x^m*y^n) p
  rw [Nat.mul_comm a w,← mulAssoc (x^m*y^n) w] at step
  rw [Nat.pow_succ x, mulAssoc (x^m), Nat.mul_comm x (y^n),← mulAssoc,
    mulAssoc (x^m*y^n), Nat.pow_succ a (k+1)]
  exact Nat.le_trans step (Nat.mul_le_mul_right _ (ih _ _ _ (Nat.succ.inj size) eq))

private theorem bound {a x y : Nat} (l : x ≤ a) (h : a ≤ y) (k : Nat) : Ind a x y k := by
  induction k with
  | zero =>
    rintro (_|m) (_|n) z e f
    · rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.one_mul] at f
      rw [f,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      exact Nat.le_refl _
    · cases e
    · cases e
    · cases e
  | succ k ih =>
    have rev : Ind a y x k := by
      intro m n z e f
      rw [Nat.mul_comm (y^m)]
      exact ih _ _ _ ((Nat.add_comm _ _).trans e)
        ((congrArg (·+z) (Nat.add_comm _ _)).trans f)
    intro m n z size sum
    have right (u : a ≤ z) (v : 0 < m) : x^m*y^n*z ≤ a^(k+1+1) := by
      obtain ⟨w,s,p,_⟩ := smooth l u
      cases m with
      | zero => exact (Nat.lt_irrefl 0 v).elim
      | succ m => exact takeOne ih size sum s p
    have left (u : z ≤ a) (v : 0 < n) : x^m*y^n*z ≤ a^(k+1+1) := by
      obtain ⟨w,s,p,_⟩ := smooth u h
      rw [Nat.add_comm z y] at s
      rw [Nat.mul_comm z y] at p
      rw [Nat.mul_comm (x^m)]
      rw [Nat.add_comm m] at size
      rw [Nat.add_comm (m*x)] at sum
      cases n with
      | zero => exact (Nat.lt_irrefl 0 v).elim
      | succ n => exact takeOne rev size sum s p
    cases m with
    | zero =>
      rw [Nat.zero_add] at size
      subst n
      apply left _ (Nat.succ_pos k)
      rw [Nat.zero_mul,Nat.zero_add,Nat.succ_mul (k+1)] at sum
      exact Nat.le_of_not_gt fun lt => Nat.ne_of_lt
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ h) lt) sum.symm
    | succ m =>
      cases n with
      | zero =>
        rw [Nat.add_zero] at size
        injection size with mk
        subst m
        apply right _ (Nat.succ_pos k)
        rw [Nat.zero_mul,Nat.add_zero,Nat.succ_mul (k+1)] at sum
        exact Nat.le_of_not_gt fun lt => Nat.ne_of_lt
          (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ l) lt) sum
      | succ n =>
        exact (Nat.le_total a z).elim (fun u => right u (Nat.succ_pos _))
          (fun u => left u (Nat.succ_pos _))

private theorem strictMean {m n x y a : Nat} (hm : 0 < m) (hn : 0 < n)
    (hx : 0 < x) (hy : 0 < y) (l : x < a) (h : a < y)
    (e : m*x+n*y = (m+n)*a) : x^m*y^n < a^(m+n) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m =>
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n =>
      obtain ⟨z,s,_,p⟩ := smooth (Nat.le_of_lt l) (Nat.le_of_lt h)
      rw [Nat.succ_add m (n+1),Nat.add_succ m n,Nat.succ_mul m,Nat.succ_mul n,
        Nat.add_add_add_comm,s,Nat.add_comm a z,← Nat.add_assoc,
        Nat.succ_mul (m+n+1)] at e
      have f : m*x+n*y+z = (m+n+1)*a :=
        addCancel ((Nat.add_comm a _).trans (e.trans (Nat.add_comm _ a)))
      have q := bound (Nat.le_of_lt l) (Nat.le_of_lt h) (m+n) _ _ _ rfl f
      rw [Nat.succ_add m (n+1),Nat.add_succ m n,Nat.pow_succ x,Nat.pow_succ y,
        Nat.pow_succ a (m+n+1),mulAssoc (x^m),swap x (y^n),← mulAssoc]
      refine Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left (p l h) (Nat.mul_pos (Nat.pow_pos hx) (Nat.pow_pos hy))) ?_
      rw [Nat.mul_comm a z,← mulAssoc]
      exact Nat.mul_le_mul_right _ q

def fine (m n a b : Nat) := m^m*n^n*(a+b)^(m+n)
def coarse (m n a b : Nat) := a^m*b^n*(m+n)^(m+n)

private theorem common {m n a b : Nat} (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (l : a*n < b*m) :
    coarse m n a b < fine m n a b := by
  let x := (m+n)*a*n
  let y := (m+n)*b*m
  let A := (a+b)*m*n
  have hx : 0 < x := Nat.mul_pos (Nat.mul_pos (Nat.lt_add_right n hm) ha) hn
  have hy : 0 < y := Nat.mul_pos (Nat.mul_pos (Nat.lt_add_right n hm) hb) hm
  have low : x < A := by
    unfold x A
    apply Nat.mul_lt_mul_of_pos_right _ hn
    rw [addMul,addMul,Nat.mul_comm m a,Nat.mul_comm n a]
    exact Nat.add_lt_add_left l _
  have high : A < y := by
    unfold y A
    rw [mulAssoc,Nat.mul_comm m n,← mulAssoc]
    apply Nat.mul_lt_mul_of_pos_right _ hm
    rw [addMul,addMul,Nat.mul_comm n b,Nat.mul_comm m b]
    exact Nat.add_lt_add_right l _
  have e : m*x+n*y = (m+n)*A := by
    unfold x y A
    rw [addMul a b,addMul (a*m), Nat.mul_add (m+n)]
    conv => lhs; simp only [Nat.mul_comm,swap]
    conv => rhs; simp only [Nat.mul_comm,swap]
  have c := strictMean hm hn hx hy low high e
  have fineEq : A^(m+n) = n^m*m^n*fine m n a b := by
    unfold A fine
    rw [powers,powers,split m,split n]
    conv => lhs; simp only [mulAssoc,Nat.mul_comm,swap]
    conv => rhs; simp only [mulAssoc,Nat.mul_comm,swap]
  have coarseEq : x^m*y^n = n^m*m^n*coarse m n a b := by
    unfold x y coarse
    rw [powers,powers,powers,powers,split]
    conv => lhs; simp only [mulAssoc,Nat.mul_comm,swap]
    conv => rhs; simp only [mulAssoc,Nat.mul_comm,swap]
  rw [fineEq,coarseEq] at c
  exact Nat.lt_of_not_ge fun bad =>
    Nat.not_lt_of_ge (Nat.mul_le_mul_left _ bad) c

private theorem equality {m n a b : Nat} (e : a*n = b*m) :
    coarse m n a b = fine m n a b := by
  have p : a*(m+n) = m*(a+b) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm a m,e,Nat.mul_comm b m]
  have q : b*(m+n) = n*(a+b) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm b n,← e,Nat.mul_comm a n]
  have t : (a*(m+n))^m*(b*(m+n))^n = (m*(a+b))^m*(n*(a+b))^n := by rw [p,q]
  rw [powers,powers,powers,powers] at t
  unfold coarse fine
  rw [split, split (a+b)]
  simp only [mulAssoc,swap] at t ⊢
  exact t

variable {m n a b : Nat}

-- Strict data processing on two cells. The cross products differ exactly
-- when the two conditional distributions differ.
theorem merge (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    coarse m n a b ≤ fine m n a b ∧
    (coarse m n a b < fine m n a b ↔ m*b ≠ n*a) := by
  have step (h : m*b ≠ n*a) : coarse m n a b < fine m n a b := by
    rcases Nat.lt_trichotomy (a*n) (b*m) with l|e|r
    · exact common hm hn ha hb l
    · exact (h ((Nat.mul_comm m b).trans (e.symm.trans (Nat.mul_comm _ _)))).elim
    · have c := common hn hm hb ha r
      unfold coarse fine at c
      rw [Nat.mul_comm (b^n),Nat.mul_comm (n^n),Nat.add_comm n m,Nat.add_comm b a] at c
      exact c
  have eq (h : m*b = n*a) := @equality m n a b
    ((Nat.mul_comm a n).trans (h.symm.trans (Nat.mul_comm m b)))
  refine ⟨?_,fun h e => Nat.ne_of_lt h (eq e),step⟩
  by_cases u : m*b = n*a
  · exact Nat.le_of_eq (eq u)
  · exact Nat.le_of_lt (step u)

-- Interpret the two sides as finite capacities. For every observer
-- satisfying the seven laws, the coarse block's guarantees survive at
-- the fine block. All fine guarantees survive the reverse comparison
-- exactly when the merged totals admit a single common decoder.
open Transport in
theorem observation {R : Finite.Moves} {D : Observer Nat}
    (h : Finite.Pass Finite.all R D)
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    Below D (coarse m n a b) (fine m n a b) ∧
    (Below D (fine m n a b) (coarse m n a b) ↔
      CommonSplit (Int.ofNat m) (Int.ofNat a) (Int.ofNat n) (Int.ofNat b)) := by
  have rel := (Finite.characterization.mp h).2
  obtain ⟨_,_,_,e,l,c,d⟩ := h
  have le := (Finite.orderIff (R := R)).mp ⟨e rfl,l rfl,c rfl,d rfl⟩
  have obs (x y) := (rel x y).trans (le x y)
  obtain ⟨u,v⟩ := merge hm hn ha hb
  have pos (i : Nat) (pi : 0 < i) : Hamilton.Positive (Int.ofNat i) :=
    ⟨⟨i,rfl⟩,fun z => Nat.ne_of_gt pi (Int.ofNat.inj z)⟩
  refine ⟨(obs _ _).mpr u,(obs _ _).trans (Iff.trans ?_
    (commonSplitIff (pos m hm) (pos n hn) (Int.ofNat a) (Int.ofNat b)).symm)⟩
  change fine m n a b ≤ coarse m n a b ↔ Int.ofNat (m*b) = Int.ofNat (n*a)
  constructor
  · intro rev
    by_cases t : m*b = n*a
    · exact congrArg Int.ofNat t
    · exact (Nat.not_lt_of_ge rev (v.mpr t)).elim
  · exact fun eq => Nat.le_of_not_gt (fun gt => v.mp gt (Int.ofNat.inj eq))

end FTN.Erasure.Entropy

/-! Gibbs' inequality and equality by entropy (738f3c9, lines 399–417).
For a finite histogram of positive counts, weight q is the product of
the proposed counts qᵢ raised to the observed multiplicities pᵢ.
The two-cell comparison telescopes when the tail is merged into one cell.
-/
namespace FTN.Erasure.Entropy
open Arithmetic

structure Cell where
  p : Nat
  q : Nat
  hp : 0 < p
  hq : 0 < q

open Cell

def total (f : Cell → Nat) : List Cell → Nat
  | [] => 0
  | i :: l => f i + total f l

def weight (f : Cell → Nat) : List Cell → Nat
  | [] => 1
  | i :: l => (f i)^i.p * weight f l

def Matches : List Cell → Prop
  | [] => True
  | i :: l => i.p = i.q ∧ Matches l

private theorem histogram (l : List Cell) :
    let m := total p l
    let a := total q l
    0 < weight p l ∧
    weight q l * m^m ≤ weight p l * a^m ∧
    (m = a → weight q l = weight p l → Matches l) := by
  induction l with
  | nil => exact ⟨by decide,Nat.le_refl _,fun _ _ => trivial⟩
  | cons i l ih =>
    obtain ⟨wp,bound,restore⟩ := ih
    refine ⟨Nat.mul_pos (Nat.pow_pos i.hp) wp,?_⟩
    cases l with
    | nil =>
      rw [weight,weight,weight,weight,total,total,total,total,Nat.add_zero,Nat.add_zero,
        Nat.mul_one,Nat.mul_one,Nat.mul_comm (i.q ^ i.p)]
      exact ⟨Nat.le_refl _,fun e _ => ⟨e,trivial⟩⟩
    | cons j t =>
      let n := total p (j::t)
      let b := total q (j::t)
      have hn : 0 < n := Nat.lt_add_right _ j.hp
      have hb : 0 < b := Nat.lt_add_right _ j.hq
      obtain ⟨weak,sharp⟩ := merge i.hp hn i.hq hb
      have mid := Nat.mul_le_mul_right (weight p (j::t)) weak
      have first := Nat.mul_le_mul_left (i.q^i.p * (i.p+n)^(i.p+n)) bound
      have turn (a b c : Nat) : a*(b*c) = b*(a*c) := by
        rw [← mulAssoc,Nat.mul_comm a b,mulAssoc]
      have exchange (x y u v : Nat) : x*y*(u*v) = v*(x*u*y) := by
        conv => lhs; simp only [mulAssoc,Nat.mul_comm,turn]
        conv => rhs; simp only [mulAssoc,Nat.mul_comm,turn]
      have eq (x y u v : Nat) : x*y*(u*v) = x*v*y*u := by
        conv => lhs; simp only [mulAssoc,Nat.mul_comm,turn]
        conv => rhs; simp only [mulAssoc,Nat.mul_comm,turn]
      rw [exchange,eq] at first
      have last : fine i.p n i.q b * weight p (j::t) =
          n^n * (weight p (i::j::t) * total q (i::j::t) ^ total p (i::j::t)) := by
        change i.p^i.p*n^n*(i.q+b)^(i.p+n)*weight p (j::t) =
          n^n*(i.p^i.p*weight p (j::t)*(i.q+b)^(i.p+n))
        conv => lhs; simp only [mulAssoc,Nat.mul_comm,turn]
        conv => rhs; simp only [mulAssoc,Nat.mul_comm,turn]
      rw [last] at mid
      have cmp := Nat.le_trans first mid
      refine ⟨Nat.le_of_mul_le_mul_left cmp (Nat.pow_pos hn),?_⟩
      intro totals agree
      have ratio : i.p*b = n*i.q := by
        by_cases e : i.p*b = n*i.q
        · exact e
        have lt := Nat.lt_of_le_of_lt first (Nat.mul_lt_mul_of_pos_right (sharp.mpr e) wp)
        rw [last] at lt
        apply False.elim
        apply Nat.ne_of_lt lt
        exact congrArg (n^n * ·) ((congrArg (· * total p (i::j::t)^total p (i::j::t)) agree).trans
          (congrArg (fun z => weight p (i::j::t)*z^total p (i::j::t)) totals))
      have head : i.p = i.q := by
        apply mulCancel (Nat.lt_add_right n i.hp)
        change (i.p+n)*i.p = (i.p+n)*i.q
        change i.p+n = i.q+b at totals
        conv => lhs; rw [totals]
        rw [addMul,addMul,Nat.mul_comm i.q i.p,Nat.mul_comm b i.p,ratio]
      change i.p+n = i.q+b at totals
      change i.q^i.p * weight q (j::t) = i.p^i.p * weight p (j::t) at agree
      rw [← head] at totals agree
      exact ⟨head,restore (addCancel totals) (mulCancel (Nat.pow_pos i.hp) agree)⟩

theorem gibbs (l : List Cell) (h : total p l = total q l) :
    weight q l ≤ weight p l ∧ (weight q l = weight p l ↔ Matches l) := by
  obtain ⟨wp,bound,restore⟩ := histogram l
  rw [← h,Nat.mul_comm (weight q l),Nat.mul_comm (weight p l)] at bound
  have pos : 0 < total p l ^ total p l := by
    cases l with
    | nil => exact Nat.succ_pos _
    | cons i _ => exact Nat.pow_pos (Nat.lt_add_right _ i.hp)
  refine ⟨Nat.le_of_mul_le_mul_left bound pos,restore h,?_⟩
  clear wp bound restore h pos
  intro m
  induction l with
  | nil => rfl
  | cons i l ih => rw [weight,weight,m.1,ih m.2]

end FTN.Erasure.Entropy

/-! ## Theory of N

The FTN result keeps its own statement. The common claims below concern
expressions, rational points and geometry. An empirical identification of
these operations with propagation or a measured clock is outside the claim.
-/
namespace ToN
open N N.Category N.Source FTN.Chains FTN.Hamilton

structure Theory (root : Category) : Prop where
  assembled : root = parallel m_FTN (parallel m_branches m_Motion)
  mathematics : FTN.Fundamental.{u} m_FTN
  ordered : ∀ {ι : Type} {f : (ι → Category) → Category}, Express (fun _ => true) f →
    (Preserves f ↔ ∃ i n, ∀ x, f x = advance n (x i))
  reversed : ∀ {ι : Type} {f : (ι → Category) → Category}, Express (fun _ => true) f →
    (Reverses f ↔ ∃ i n, ∀ x, f x = dual (advance n (x i)))
  polarity : ∀ {g}, Definable g →
    ((Reverses (unary g) ∧ ∀ x, g (g x) = x) ↔ ∀ x, g x = dual x)
  evolution : ∀ {g}, Definable g →
    ((Preserves (unary g) ∧ Indivisible g) ↔ ∀ x, g x = τ x)
  future : ∀ a x y, Futures.before (act a x) (act a y) ↔ Futures.before x y
  reference : ∀ a x z, Futures.Reference.Sync a x z ↔ z = graft a x
  execution : ∀ {f}, Futures.Reference.Execution f → ∀ a x, f a x = act a x
  both : ∀ f, Futures.Causal f ∧ Futures.Laws.Transports f ↔
    ∀ x, f x = x ∨ f x = Spin.changeSign x
  negative : ∀ a, ((∀ y, ∃ x, act a x = y) ∧ ¬Futures.Laws.extra a ∧ ¬Identity (act a)) ↔ a = refute
  sequenceTest : ∀ a, Futures.Laws.extra a ↔ ¬Plain a
  clockInput : ∀ a, act a (τ construct) = τ a ↔ Plain a
  compass : ∀ {g}, Definable g → (Futures.Elementary g ↔ ∀ x, g x = τ x)
  stage : ∀ x s t, FTN.Edge s t ↔ Futures.Settles (advance s x) (advance t x)
  ends : ∀ {g}, Clock.Atom g ↔ (∀ x, g x = tick x) ∨ (∀ x, g x = τ x)
  measurements : ∀ x y, (∀ p, Content.Test p → p x = p y) ↔
    (Clock.orderMatters x ↔ Clock.orderMatters y) ∧ (Clock.moreTicks x ↔ Clock.moreTicks y)
  interaction : ∀ {F}, Coupling.Law F → ∀ {f}, Shell.Reading f →
    Coupling.coefficient F ≠ scalar 0 → ∀ x,
      F (f x).1 (f x).2 ≠ scalar 0 ↔ Clock.orderMatters x ∧ Clock.moreTicks x
  shells : ∀ {R : Content.History.Record → Content.History.Record → Prop},
    (∀ a b, FTN.Transport.Reach R a b ↔
      Futures.before (Content.History.encode true a) (Content.History.encode true b)) →
    FTN.Transport.Least R Content.History.commitShell
  actions : ∀ g : Category → Category, (∃ r, ∀ x, act r x = g x) ↔
    Plain (g construct) ∧ ∀ x b, g (graft x b) = graft (g x) b
  changes : ∀ g, (Preserves (unary g) ∧ ∀ r x, g (act r x) = act r (g x)) ↔
    ∀ x, g x = graft x (g construct)
  substitutions : ∀ b, Writable (fun x => graft x b) ↔ ∃ n, b = advance n construct
  branches : m_branches = parallel (parallel (τ m_ordered) (dual (τ m_ordered)))
    (parallel (graft m_ordered refute) (dual m_ordered)) ∧ m_inPlace ≠ m_opposite
  lattice : ∀ {P}, Exact.IntegralFamily P →
    ((∃ u, P u ∧ Exact.Cycles u) ↔ ∀ q, P q ↔ ∃ r, Exact.same q (Exact.value r))
  split : ∀ {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R]
    [Scalar R] [OrderedScalar R] (q c v : Q R),
    (Axes.Central c ∧ Axes.shell v = scalar 0 ∧ add c v = q) ↔
      c = scalar q.w ∧ v = Axes.vector q
  transverse : ∀ {g}, Forward g → Indivisible g →
    ∀ {a b}, Motion.Faithful a b → ∀ {x} (h : Chain x), ∃ k : Chain (g x),
      add (value a b (tick x) h.next) (neg (value a b (g x) k)) =
        scale 2 (Motion.cross b (value a b x h)) ∧
      (scale 2 (Motion.cross b (value a b x h)) = scalar 0 ↔ Motion.TicksOnly x)
  samples : m_Motion = parallel (parallel (tick m_lift) (τ m_lift))
      (parallel (tick m_evolveLift) (τ m_evolveLift)) ∧
    Motion.delta B (value A B m_lift (.up .yes)) = ⟨0,0,0,-8⟩ ∧
    Motion.delta B (value A B m_evolveLift (Chain.up .yes).evolve) = ⟨0,16,0,-8⟩

theorem theory : Theory.{u} m_ToN where
  assembled := rfl
  mathematics := FTN.ftn
  ordered := orderedBranches
  reversed := reversedBranches
  polarity := fundamentalPolarity
  evolution := fundamentalEvolution
  future := Futures.Laws.transport
  reference := Futures.Reference.read
  execution := Futures.Reference.unique
  both := Futures.Laws.overlap
  negative := Futures.Laws.negative
  sequenceTest := Futures.Laws.serial
  clockInput := Futures.Laws.tickAsInput
  compass := Futures.oneStep
  stage := Futures.guard
  ends := Clock.atoms
  measurements := Clock.completeTests
  interaction := Clock.activeResponse
  shells := Futures.minimalRule
  actions := nativeActions
  changes := uniformChanges
  substitutions := writableGraft
  branches := ⟨rfl,fun e => Category.noConfusion (sequence.inj e).1⟩
  lattice := Exact.IntegralFamily.rigidity
  split := Axes.decomposition
  transverse := Motion.rootAndLeaf
  samples := ⟨rfl,Motion.twoInputs⟩

end ToN

/-! ## Which parts of an open mint can be inferred?

In the prefix declaration `𝒩 twice kira near   kira near near`, near fills both
inputs and kira supplies their relation. Work in the existing model of open
expressions. Instantiating a definition preserves its alphabet, even with
repeated inputs. Here we investigate mathematical meaning and identification
from unfolded trees. The two rank proofs concern the prefix grammar.
-/
namespace N

theorem Express.instantiate {ι κ : Type} {u : Alphabet}
    {f : (ι → Category) → Category} (body : Express u f)
    {g : ι → (κ → Category) → Category} (args : ∀ i, Express u (g i)) :
    Express u (fun x => f (fun i => g i x)) := by
  induction body with
  | var i => exact args i
  | yes p => exact .yes p
  | no p => exact .no p
  | up p _ h => exact .up p h
  | next p _ h => exact .next p h
  | both p _ _ h k => exact .both p h k
  | chain p _ _ h k => exact .chain p h k
  | flip p _ h => exact .flip p h
  | evolve p _ h => exact .evolve p h
  | apply p _ _ h k => exact .apply p h k

end N

namespace N.OpenRules
open Category

/-! ### When a name can supply either an input or a rule

Read the arities of a prefix body backwards. Each occurrence consumes its
arity in completed trees and puts one tree back. This tests the shape of
one body for a fixed assignment of arities. Every occurrence of a given
parameter uses the same arity. -/

private def stack : List Nat → Nat → Prop
  | [], n => n = 1
  | k :: ks, n => k ≤ n ∧ stack ks (n - k + 1)

def parses (arities : List Nat) := stack arities.reverse 0

-- The last x must be a tree. This forces f to be binary.
theorem twiceRanks (f x : Nat) : parses [f,x,x] ↔ f = 2 ∧ x = 0 := by
  constructor
  · intro h
    have hx : x = 0 := Nat.eq_zero_of_le_zero h.1
    cases hx
    match f with
    | 0 | 1 => exact Nat.noConfusion (Nat.succ.inj h.2.2.2)
    | 2 => exact ⟨rfl,rfl⟩
    | n+3 => exact (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 n) h.2.2.1)).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨Nat.le_refl _,Nat.zero_le _,Nat.le_refl _,rfl⟩

-- The body ∥ f a b f b a has exactly two legal signatures. The first
-- gives ∥ (f a b) (f b a). The second gives ∥ (f a) (b (f (b a))).
theorem exchangeRanks (f a b : Nat) :
    parses [2,f,a,b,f,b,a] ↔ a = 0 ∧ ((f = 2 ∧ b = 0) ∨ (f = 1 ∧ b = 1)) := by
  constructor
  · intro h
    have ha : a = 0 := Nat.eq_zero_of_le_zero h.1
    cases ha
    refine ⟨rfl,?_⟩
    match b with
    | 0 =>
      match f with
      | 0 | 1 => exact Nat.noConfusion (Nat.succ.inj h.2.2.2.2.2.2.2)
      | 2 => exact .inl ⟨rfl,rfl⟩
      | n+3 => exact (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 n) h.2.2.1)).elim
    | 1 =>
      match f with
      | 0 => exact Nat.noConfusion (Nat.succ.inj h.2.2.2.2.2.2.2)
      | 1 => exact .inr ⟨rfl,rfl⟩
      | n+2 => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 n) h.2.2.1)).elim
    | n+2 => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 n) h.2.1)).elim
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,rfl⟩

-- The two uses of the input must agree, even when the rule itself is supplied.
def twice {A B : Type} (f : A → A → B) (x : A) : B := f x x

-- Even a user-supplied binary rule can be specialized to its diagonal.
theorem repeated {u : Alphabet} {f : Category → Category → Category}
    (h : Express u (fun r : Bool → Category => f (r false) (r true))) :
    Express u (unary (twice f)) :=
  h.instantiate (g := fun _ (r : Unit → Category) => r ()) (fun _ => .var ())

-- Allow a change of both the inputs and the outputs that respects
-- the combining rule. Uniform use should respect the same change.
abbrev Scheme := {A B : Type} → (A → A → B) → A → B

def Uniform (t : Scheme) : Prop :=
  ∀ {A B C D : Type} (f : A → A → B) (g : C → C → D)
    (i : A → C) (o : B → D), (∀ a b, o (f a b) = g (i a) (i b)) →
    ∀ a, o (t f a) = t g (i a)

theorem twiceUniform : Uniform (@twice) := fun _ _ _ _ h x => h x x

-- A structure-preserving map from a one-element example forces the answer.
theorem forced (t : Scheme) (h : Uniform t) {A B : Type}
    (f : A → A → B) (x : A) : t f x = f x x :=
  (h (fun (_ _ : Unit) => ()) f (fun _ => x) (fun _ => f x x) (fun _ _ => rfl) ()).symm

-- Supplying the same input twice hides the order of the two roles.
theorem orderHidden :
    (∀ x, twice sequence x = twice (fun a b => sequence b a) x) ∧
    sequence construct refute ≠ sequence refute construct :=
  ⟨fun _ => rfl, fun e => Category.noConfusion (sequence.inj e).1⟩

def thenRun (a b : Category) := act (sequence a b) construct

-- An exact boundary, on arbitrary finite N categories.
theorem agreeExactly (x : Category) :
    twice act x = twice thenRun x ↔ Plain x := by
  change act x x = act x (act x construct) ↔ Plain x
  exact ⟨fun e => (Futures.Laws.boundary x).1.mpr (Content.Compass.cancelAction x e).symm,
    fun h => congrArg (act x) ((Futures.Laws.boundary x).1.mp h).symm⟩

theorem counterexample :
    twice act Source.m_selfDual = Source.m_selfDual ∧
    twice thenRun Source.m_selfDual = construct ∧
    act (twice act Source.m_selfDual) construct = refute ∧
    act (twice thenRun Source.m_selfDual) construct = construct :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem chainPlain {x : Category} (h : FTN.Chains.Chain x) : Plain x := by
  induction h with
  | yes | no => trivial
  | up _ ih | next _ ih => exact ih

-- On all signed words, including both signs and any number of lifts and ticks.
theorem wordAgreement {x} (h : FTN.Chains.Chain x) :
    twice act x = twice thenRun x :=
  (agreeExactly x).mpr (chainPlain h)

theorem doubling (n) :
    twice act (FTN.numeral n) = FTN.numeral (n+n) :=
  FTN.addition n n

open FTN.Chains FTN.Hamilton in
theorem squaring (A B : Q Int) {x} (h : Chain x) :
    value A B (twice act x) (h.apply h) = mul (value A B x h) (value A B x h) :=
  valueAct A B h h

theorem dualInput (x y : Category) : act x (dual y) = dual (act x y) := by
  induction x generalizing y with
  | construct | refute => rfl
  | pile _ p => exact congrArg pile (p y)
  | tick _ p => exact congrArg tick (p y)
  | parallel _ _ p q => exact paired parallel (p y) (q y)
  | sequence a b p q => exact (congrArg (act a) (q y)).trans (p (act b y))

-- The two signs already compute through the same rule in this fragment.
theorem signedSquare (x : Category) (h : Plain x) :
    twice act (dual x) = twice act x := by
  change act (dual x) (dual x) = act x x
  rw [plainFlip h, dualInput, involution]

-- An arbitrary case split would add expressive power even to the full vocabulary.
theorem noSignDispatch {f : Category → Category} (p : Definable f)
    (pos : f construct = construct) (neg : f refute = tick construct) : False := by
  have trace := Macros.originate p (fun _ => refute)
  have t : Macros.has .tick (f refute) := neg.symm ▸ (show Macros.has .tick (tick construct) from .inl rfl)
  rcases trace.2 .tick t with h | ⟨_,h,_⟩
  · change Macros.has .tick (f construct) at h
    rw [pos] at h
    exact h
  · exact h

end N.OpenRules

/-! ### Inferring a structural pattern from two observations

The shapes themselves can be inferred. Each input may be copied, dropped,
permuted, or used in either polarity. All finite constants are allowed. -/
namespace N.OpenRules
open Category

private theorem together {A B C : Type} (f : A → B → C) {a b c d} (p : a = b) (q : c = d) :
    f a c = f b d := by cases p; cases q; rfl

inductive Pattern where
  | fixedYes | fixedNo
  | pos (i : Nat) | neg (i : Nat)
  | lift (p : Pattern) | next (p : Pattern)
  | both (p q : Pattern) | seq (p q : Pattern)

def fill : Pattern → (Nat → Category) → Category
  | .fixedYes, _ => construct
  | .fixedNo, _ => refute
  | .pos i, r => r i
  | .neg i, r => dual (r i)
  | .lift p, r => pile (fill p r)
  | .next p, r => tick (fill p r)
  | .both p q, r => parallel (fill p r) (fill q r)
  | .seq p q, r => sequence (fill p r) (fill q r)

-- A tick at a fixed position wraps the root of the substituted subtree.
theorem structural (p : Pattern) : Express Vocabulary.six.alphabet (fill p) := by
  have neg : Express Vocabulary.six.alphabet (fun _ : Nat → Category => refute) := .no rfl
  have pos : Express Vocabulary.six.alphabet (fun _ : Nat → Category => construct) :=
    .apply rfl neg neg
  induction p with
  | fixedYes => exact pos
  | fixedNo => exact neg
  | pos i => exact .var i
  | neg i => exact .apply rfl neg (.var i)
  | lift _ h => exact .up rfl h
  | next _ h => exact .apply rfl (.evolve rfl pos) h
  | both _ _ h k => exact .both rfl h k
  | seq _ _ h k => exact .chain rfl h k

def blank (_ : Nat) := construct
def mark (i : Nat) := tick (FTN.numeral i)

-- The first answer supplies the exact tree shape. The second labels its
-- leaves. Return an arbitrary candidate on malformed input, then check it.
def guess : Category → Category → Pattern
  | construct, t => match t with
    | tick y => .pos (height y)
    | construct | refute | pile _ | parallel _ _ | sequence _ _ => .fixedYes
  | refute, t => match t with
    | tick y => .neg (height y)
    | construct | refute | pile _ | parallel _ _ | sequence _ _ => .fixedNo
  | pile a, t => match t with
    | pile b => .lift (guess a b)
    | construct | refute | tick _ | parallel _ _ | sequence _ _ => .fixedYes
  | tick a, t => match t with
    | tick b => .next (guess a b)
    | construct | refute | pile _ | parallel _ _ | sequence _ _ => .fixedYes
  | parallel a b, t => match t with
    | parallel c d => .both (guess a c) (guess b d)
    | construct | refute | pile _ | tick _ | sequence _ _ => .fixedYes
  | sequence a b, t => match t with
    | sequence c d => .seq (guess a c) (guess b d)
    | construct | refute | pile _ | tick _ | parallel _ _ => .fixedYes

theorem readNegative (i) : height (dual (FTN.numeral i)) = i := by
  induction i with
  | zero => rfl
  | succ _ h => exact congrArg Nat.succ h

theorem recover (p : Pattern) : guess (fill p blank) (fill p mark) = p := by
  induction p with
  | fixedYes | fixedNo => rfl
  | pos i => exact congrArg Pattern.pos (FTN.readNumeral i)
  | neg i => exact congrArg Pattern.neg (readNegative i)
  | lift _ h => exact congrArg Pattern.lift h
  | next _ h => exact congrArg Pattern.next h
  | both _ _ h k => exact together Pattern.both h k
  | seq _ _ h k => exact together Pattern.seq h k

-- Sound acceptance criterion for a possibly inconsistent pair of observations.
-- If the replay fails, no other pattern could repair it.
def Matches (p : Pattern) (a b : Category) := fill p blank = a ∧ fill p mark = b

theorem unique {p a b} (h : Matches p a b) : p = guess a b :=
  (recover p).symm.trans (together guess h.1 h.2)

theorem infer (a b) : Matches (guess a b) a b ↔ ∃ p, Matches p a b := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨p,h⟩
    exact unique h ▸ h

-- Return the unique pattern or report failure. The caller supplies the
-- full results of the blank and marked runs, in that order.
def identify (a b : Category) : Option Pattern :=
  let p := guess a b
  if Futures.matchesTree (fill p blank) a = true ∧ Futures.matchesTree (fill p mark) b = true
  then some p else none

theorem identified (p a b) : identify a b = some p ↔ Matches p a b := by
  let q := guess a b
  have test (x y) : Futures.matchesTree x y = true ↔ x = y :=
    ⟨Futures.hit,fun e => e ▸ Futures.self x⟩
  unfold identify
  dsimp only
  split
  · rename_i h
    have m : Matches q a b := ⟨(test _ _).mp h.1,(test _ _).mp h.2⟩
    constructor
    · intro e
      exact Option.some.inj e ▸ m
    · intro r
      exact congrArg some (unique r).symm
  · rename_i h
    constructor
    · intro e
      cases e
    · intro r
      have m : Matches (guess a b) a b := unique r ▸ r
      exact (h ⟨(test _ _).mpr m.1,(test _ _).mpr m.2⟩).elim

-- The two outputs recover the body of reverseCopy a b = ∘ b ∥ a ⊙ flip b.
-- They retain both occurrences of b, including the one in the other polarity.
theorem reverseCopy :
    identify (sequence construct (parallel construct refute))
      (sequence (mark 1) (parallel (mark 0) (dual (mark 1)))) =
      some (.seq (.pos 1) (.both (.pos 0) (.neg 1))) ∧
    identify construct (parallel construct construct) = none :=
  ⟨rfl,rfl⟩

def literal : Category → Pattern
  | construct => .fixedYes
  | refute => .fixedNo
  | pile a => .lift (literal a)
  | tick a => .next (literal a)
  | parallel a b => .both (literal a) (literal b)
  | sequence a b => .seq (literal a) (literal b)

theorem literalFill (t : Category) (x) : fill (literal t) x = t := by
  induction t with
  | construct | refute => rfl
  | pile _ h => exact congrArg pile h
  | tick _ h => exact congrArg tick h
  | parallel _ _ h k => exact together parallel h k
  | sequence _ _ h k => exact together sequence h k

-- No single experiment can do this, even with one parameter used once.
-- At the tested value a, pairing x with a hides which side x was on.
theorem oneInsufficient (r : Nat → Category) :
    ∃ p q, fill p r = fill q r ∧ ∃ s, fill p s ≠ fill q s := by
  let a := r 0
  refine ⟨.both (.pos 0) (literal a), .both (literal a) (.pos 0), ?_, fun _ => τ a, ?_⟩
  · change parallel a (fill (literal a) r) = parallel (fill (literal a) r) a
    rw [literalFill]
  · intro e
    have h : τ a = a := (parallel.inj e).1.trans (literalFill a _)
    exact Nat.succ_ne_self (height a) ((progress a).symm.trans (congrArg height h))

-- Two structural probes cannot be silently promoted to a test for all dynamics.
-- The two rules even coincide on arbitrarily many sequence-free probes.
theorem limit :
    (∀ x, Plain x → twice act x = twice thenRun x) ∧
    (∃ y, twice act y ≠ twice thenRun y) :=
  ⟨fun x => (agreeExactly x).mpr,
   Source.m_selfDual, fun h => (agreeExactly _).mp h⟩

end N.OpenRules

/-! ### Recovering a fixed action from one observed input and output

Here we know the missing rule occurs as the left input of ⊙. Identify it
up to agreement on every argument. Distinct stored sequences can implement
the same action.
-/
namespace N.OpenRules
open Category Vocabulary

theorem edgesDual (x) : edges (dual x) = edges x := by
  induction x with
  | construct | refute => rfl
  | pile _ h | tick _ h => exact congrArg Nat.succ h
  | parallel a b h k =>
    change edges (dual a) + edges (dual b) + 2 = edges a + edges b + 2
    rw [h,k]
  | sequence a b h k =>
    change edges (dual b) + edges (dual a) + 2 = edges a + edges b + 2
    rw [h,k,Nat.add_comm (edges b)]

theorem atLeast (x a) : edges x ≤ edges (graft a x) := by
  induction a with
  | construct => exact Nat.le_refl _
  | refute => exact Nat.le_of_eq (edgesDual x).symm
  | pile _ h | tick _ h => exact Nat.le.step h
  | parallel _ _ h _ | sequence _ _ h _ =>
    exact Nat.le.step (Nat.le.step (Nat.le_trans h (Nat.le_add_right _ _)))

-- The argument and its dual have equally many edges. A strict parent
-- has more. Cut at exactly that size and read the sign by comparison.
def cut (x z rest : Category) : Category :=
  if edges z = edges x then if Futures.matchesTree z x = true then construct else refute else rest

def readBack (x : Category) : Category → Category
  | construct => cut x construct construct
  | refute => cut x refute refute
  | pile a => cut x (pile a) (pile (readBack x a))
  | tick a => cut x (tick a) (tick (readBack x a))
  | parallel a b => cut x (parallel a b) (parallel (readBack x a) (readBack x b))
  | sequence a b => cut x (sequence a b) (sequence (readBack x a) (readBack x b))

theorem endCut (x z) (e : edges z = edges x) :
    readBack x z = if Futures.matchesTree z x = true then construct else refute := by
  cases z <;> rw [readBack,cut,ite_eq_left e]

theorem longer (x a) : edges (graft a x) + 1 ≠ edges x :=
  (Nat.ne_of_lt (Nat.lt_succ_of_le (atLeast x a))).symm

theorem wider (x a b) : edges (graft a x) + edges (graft b x) + 2 ≠ edges x :=
  (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le.step
    (Nat.le_trans (atLeast x a) (Nat.le_add_right _ _))))).symm

theorem undo (x) (hx : dual x ≠ x) (a) : readBack x (graft a x) = a := by
  induction a with
  | construct => exact (endCut x x rfl).trans (ite_eq_left (Futures.self x))
  | refute => exact (endCut x (dual x) (edgesDual x)).trans (ite_eq_right (fun e => hx (Futures.hit e)))
  | pile a h =>
    change readBack x (pile (graft a x)) = pile a
    rw [readBack,cut,ite_eq_right (show edges (pile (graft a x)) ≠ edges x from longer x a),h]
  | tick a h =>
    change readBack x (tick (graft a x)) = tick a
    rw [readBack,cut,ite_eq_right (show edges (tick (graft a x)) ≠ edges x from longer x a),h]
  | parallel a b h k =>
    change readBack x (parallel (graft a x) (graft b x)) = parallel a b
    rw [readBack,cut,ite_eq_right (show edges (parallel (graft a x) (graft b x)) ≠ edges x from wider x a b),h,k]
  | sequence a b h k =>
    change readBack x (sequence (graft a x) (graft b x)) = sequence a b
    rw [readBack,cut,ite_eq_right (show edges (sequence (graft a x) (graft b x)) ≠ edges x from wider x a b),h,k]

theorem readAction (x) (hx : dual x ≠ x) (r) :
    readBack x (act r x) = act r construct :=
  (congrArg (readBack x) (superposition r x)).trans (undo x hx _)

theorem oneExample (x) :
    (∀ a b, act a x = act b x → sameAction a b) ↔ dual x ≠ x := by
  constructor
  · intro h eq
    have e : refute = construct := h refute construct eq construct
    exact Category.noConfusion e
  · intro hx a b e
    exact (oneObservation a b).mpr ((readAction x hx a).symm.trans
      ((congrArg (readBack x) e).trans (readAction x hx b)))

-- If a fixed native action can explain the example, this is its normal form.
-- Replaying on that argument tests existence. Uniqueness is up to sameAction.
theorem fits (x z) (hx : dual x ≠ x) :
    (∃ r, act r x = z) ↔ act (readBack x z) x = z := by
  constructor
  · rintro ⟨r,rfl⟩
    rw [readAction x hx r]
    exact plainCompose r (x := construct) trivial x
  · intro e
    exact ⟨_,e⟩

end N.OpenRules

/-! ### Which input distinguishes four readings of twice? -/
namespace N.OpenRules
open Category Vocabulary

theorem signed {x} (h : Plain x) : dual x ≠ x := by
  induction x with
  | construct | refute => exact fun e => Category.noConfusion e
  | tick _ p => exact fun e => p h (tick.inj e)
  | pile _ p => exact fun e => p h (pile.inj e)
  | parallel _ _ p _ => exact fun e => p h.1 (parallel.inj e).1
  | sequence => exact h.elim

-- Only copy itself hides all three choices at once.
theorem triple (x) : (twice parallel x = twice act x ∧ twice act x = twice thenRun x) ↔
    x = Source.m_copy := by
  constructor
  · rintro ⟨e,d⟩
    have p := (agreeExactly x).mp d
    have same : sameAction x Source.m_copy :=
      (oneExample x).mpr (signed p) x Source.m_copy e.symm
    exact ((Futures.Laws.boundary x).1.mp p).symm.trans (same construct)
  · rintro rfl
    exact ⟨rfl,rfl⟩

-- Ask for distinct unfolded outputs before any further interaction.
def Separates (x : Category) :=
  twice parallel x ≠ twice sequence x ∧
  twice parallel x ≠ twice act x ∧
  twice parallel x ≠ twice thenRun x ∧
  twice sequence x ≠ twice act x ∧
  twice sequence x ≠ twice thenRun x ∧
  twice act x ≠ twice thenRun x

theorem selfDualSeparates : Separates Source.m_selfDual := by
  unfold Separates
  exact ⟨fun e => Category.noConfusion e, fun e => Category.noConfusion e,
    fun e => Category.noConfusion e, fun e => Category.noConfusion (sequence.inj e).1,
    fun e => Category.noConfusion e, fun e => Category.noConfusion e⟩

theorem sizeOfSequence {x} (p : ¬Plain x) : 2 ≤ edges x := by
  induction x with
  | construct | refute => exact (p trivial).elim
  | pile _ h | tick _ h => exact Nat.le.step (h p)
  | parallel a b _ _ | sequence a b _ _ => exact Nat.le_add_left 2 _

-- A shortest test among all finite inputs for this family of four.
theorem shortest : Separates Source.m_selfDual ∧
    ∀ x, Separates x → edges Source.m_selfDual ≤ edges x :=
  ⟨selfDualSeparates,fun x h =>
    sizeOfSequence (fun p => h.2.2.2.2.2 ((agreeExactly x).mpr p))⟩

end N.OpenRules

/-! ### Inferring roles from a family of examples

Within one use of an open mint, every occurrence of a parameter shares
one choice. To identify a structural rule, we can vary the arguments and
observe whole unfolded results. Repeating the same argument in two roles
can hide their difference forever. -/
namespace N.OpenRules
open Category

-- A context preserves exactly those arguments which occur in it.
def uses : Pattern → Nat → Prop
  | .fixedYes | .fixedNo => fun _ => False
  | .pos j | .neg j => fun i => j = i
  | .lift p | .next p => uses p
  | .both p q | .seq p q => fun i => uses p i ∨ uses q i

theorem visible (p : Pattern) (r s : Nat → Category) :
    fill p r = fill p s ↔ ∀ i, uses p i → r i = s i := by
  induction p with
  | fixedYes | fixedNo => exact ⟨fun _ _ h => h.elim, fun _ => rfl⟩
  | pos j => exact ⟨fun e _ h => (show j = _ from h) ▸ e, fun h => h j rfl⟩
  | neg j =>
    have cancel {a b} (h : dual a = dual b) : a = b :=
      (involution a).symm.trans ((congrArg dual h).trans (involution b))
    exact ⟨fun e _ h => (show j = _ from h) ▸ cancel e, fun h => congrArg dual (h j rfl)⟩
  | lift _ h => exact ⟨fun e => h.mp (pile.inj e), fun k => congrArg pile (h.mpr k)⟩
  | next _ h => exact ⟨fun e => h.mp (tick.inj e), fun k => congrArg tick (h.mpr k)⟩
  | both _ _ h k =>
    exact ⟨fun e i u => u.elim (h.mp (parallel.inj e).1 i) (k.mp (parallel.inj e).2 i),
      fun f => paired parallel (h.mpr (fun i u => f i (.inl u))) (k.mpr (fun i u => f i (.inr u)))⟩
  | seq _ _ h k =>
    exact ⟨fun e i u => u.elim (h.mp (sequence.inj e).1 i) (k.mp (sequence.inj e).2 i),
      fun f => paired sequence (h.mpr (fun i u => f i (.inl u))) (k.mpr (fun i u => f i (.inr u)))⟩

-- Compare one choice repeated with two independent choices. In every
-- pattern using both slots they give the same possibilities exactly
-- when at most one input tree is allowed.
theorem shared (p : Pattern) (l : uses p 0) (r : uses p 1) (allow : Category → Prop) :
    (∀ a b, allow a → allow b → ∃ c, allow c ∧
      fill p (fun i => if i = 0 then a else b) = fill p (fun _ => c)) ↔
    (∀ a b, allow a → allow b → a = b) := by
  constructor
  · intro h a b ha hb
    obtain ⟨c,_,e⟩ := h a b ha hb
    have k := (visible _ _ _).mp e
    exact (show a = c from k 0 l).trans (show b = c from k 1 r).symm
  · intro h a b ha hb
    cases h a b ha hb
    exact ⟨a,ha,(visible _ _ _).mpr (fun i _ => by split <;> rfl)⟩

def Within (n : Nat) (p : Pattern) := ∀ i, uses p i → i < n

variable {E : Type}

-- The rows give inputs, and the experiment records the full output of
-- the unknown rule at each row. The result concerns rule identity.
def Identifies (n : Nat) (rows : E → Nat → Category) :=
  ∀ p q, Within n p → Within n q → (∀ e, fill p (rows e) = fill q (rows e)) → p = q

-- The test can be reduced to checking the two kinds of variable leaf.
-- Composite structures have disjoint heads and injective constructors.
def Independent (n : Nat) (rows : E → Nat → Category) :=
  ∀ i, i < n → ∀ q, Within n q →
    ((∀ e, rows e i = fill q (rows e)) → Pattern.pos i = q) ∧
    ((∀ e, dual (rows e i) = fill q (rows e)) → Pattern.neg i = q)

theorem roles {n} {rows : E → Nat → Category} (e₀ : E) :
    Identifies n rows ↔ Independent n rows := by
  constructor
  · intro h i hi q hq
    exact ⟨h (.pos i) q (fun j e => (show i = j from e) ▸ hi) hq,
           h (.neg i) q (fun j e => (show i = j from e) ▸ hi) hq⟩
  intro h p q hp hq eq
  induction p generalizing q with
  | pos i => exact (h i (hp i rfl) q hq).1 eq
  | neg i => exact (h i (hp i rfl) q hq).2 eq
  | fixedYes | fixedNo | lift _ ih | next _ ih | both _ _ ih jh | seq _ _ ih jh =>
    cases q <;> first
      | rfl
      | exact ((h _ (hq _ rfl) _ hp).1 (fun e => (eq e).symm)).symm
      | exact ((h _ (hq _ rfl) _ hp).2 (fun e => (eq e).symm)).symm
      | exact Category.noConfusion (eq e₀)
      | exact congrArg Pattern.lift (ih _ hp hq (fun e => pile.inj (eq e)))
      | exact congrArg Pattern.next (ih _ hp hq (fun e => tick.inj (eq e)))
      | apply together Pattern.both
        · exact ih _ (fun i u => hp i (.inl u)) (fun i u => hq i (.inl u))
            (fun e => (parallel.inj (eq e)).1)
        · exact jh _ (fun i u => hp i (.inr u)) (fun i u => hq i (.inr u))
            (fun e => (parallel.inj (eq e)).2)
      | apply together Pattern.seq
        · exact ih _ (fun i u => hp i (.inl u)) (fun i u => hq i (.inl u))
            (fun e => (sequence.inj (eq e)).1)
        · exact jh _ (fun i u => hp i (.inr u)) (fun i u => hq i (.inr u))
            (fun e => (sequence.inj (eq e)).2)

-- Give each argument a column of two possible values, keep or step.
-- A role must vary, and two roles must never have identical columns.
def DistinctCodes (n : Nat) (codes : E → Nat → Bool) :=
  (∀ i, i < n → ∀ b, (∀ e, codes e i = b) → False) ∧
  (∀ i j, i < n → j < n → (∀ e, codes e i = codes e j) → i = j)

def tag : Bool → Category
  | false => construct
  | true => tick construct

private def branch : Category → Bool
  | construct | refute => false
  | pile _ | tick _ | parallel _ _ | sequence _ _ => true

private theorem readTag (b) : branch (tag b) = b := by cases b <;> rfl
private theorem readOpposite (b) : branch (dual (tag b)) = b := by cases b <;> rfl
private theorem apart (b c) : tag b ≠ dual (tag c) := by
  cases b <;> cases c <;> intro h <;> first
    | exact Category.noConfusion h
    | exact Category.noConfusion (tick.inj h)

-- Exact experiment design for any finite number of roles, any pattern size.
theorem twoTags {n} {codes : E → Nat → Bool} (e₀ : E) :
    Identifies n (fun e i => tag (codes e i)) ↔ DistinctCodes n codes := by
  refine (roles e₀).trans ?_
  constructor
  · intro h
    constructor
    · intro i hi b hc
      cases b
      · exact Pattern.noConfusion ((h i hi .fixedYes (fun _ h => h.elim)).1
          (fun e => congrArg tag (hc e)))
      · exact Pattern.noConfusion ((h i hi (.next .fixedYes) (fun _ h => h.elim)).1
          (fun e => congrArg tag (hc e)))
    · intro i j hi hj eq
      exact Pattern.pos.inj ((h i hi (.pos j) (fun k u => (show j = k from u) ▸ hj)).1
        (fun e => congrArg tag (eq e)))
  · rintro ⟨vary,sep⟩ i hi q hq
    have locate {j} (hj : j < n) (e : ∀ t, codes t i = codes t j) : i = j :=
      sep i j hi hj e
    constructor
    · intro eq
      have r := fun t => (readTag _).symm.trans (congrArg branch (eq t))
      cases q with
      | pos j => exact congrArg Pattern.pos (locate (hq j rfl) (fun t => (r t).trans (readTag _)))
      | neg j => exact (apart _ _ (eq e₀)).elim
      | fixedYes | fixedNo => exact (vary i hi false r).elim
      | lift _ | next _ | both _ _ | seq _ _ => exact (vary i hi true r).elim
    · intro eq
      have r := fun t => (readOpposite _).symm.trans (congrArg branch (eq t))
      cases q with
      | neg j => exact congrArg Pattern.neg (locate (hq j rfl) (fun t => (r t).trans (readOpposite _)))
      | pos j => exact (apart _ _ (eq e₀).symm).elim
      | fixedYes | fixedNo => exact (vary i hi false r).elim
      | lift _ | next _ | both _ _ | seq _ _ => exact (vary i hi true r).elim

-- Two runs that exchange keep and step suffice for every binary pattern.
def swapRoles (e : Bool) (i : Nat) : Bool := if i = 0 then e else !e

theorem exchangeRoles : Identifies 2 (fun e i => tag (swapRoles e i)) := by
  apply (twoTags false).mpr
  constructor
  · intro i _ b eq
    have same := (eq false).trans (eq true).symm
    cases i <;> contradiction
  · intro i j hi hj eq
    have h := eq false
    match i,j with
    | 0,0 => rfl
    | 0,_+1 | _+1,0 => contradiction
    | i+1,j+1 =>
      have bound {k} (h : k+1 < 2) : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h))
      exact congrArg Nat.succ ((bound hi).trans (bound hj).symm)

/-! ### Two experiments with an unknown binary rule

A binary rule can place either argument, an interaction, or an executed
sequence at any number of positions in a structural pattern. The indices
below label these ten expressions, all available in N. To infer the rule,
compare two output trees from the root down. A shared constructor belongs
to the pattern. A mismatch identifies a slot. The two probes make all
ten pairs and their duals distinct, each with different root constructors.
This identifies the pattern within this fragment, including repeated
uses of a slot. It does not recover names or a unique source spelling.
-/
namespace Binary
open Category Source

def pieces (a b : Category) : Nat → Category
  | 0 => a
  | 1 => b
  | 2 => act a a
  | 3 => act a b
  | 4 => act b a
  | 5 => act b b
  | 6 => thenRun a a
  | 7 => thenRun a b
  | 8 => thenRun b a
  | 9 => thenRun b b
  | _+10 => construct

-- Parameterizing the rule and recovering it adds no required symbol
-- to the six used by the resulting construction.
theorem usesSix (p : Pattern) :
    Express Vocabulary.six.alphabet
      (fun x : Bool → Category => fill p (pieces (x false) (x true))) := by
  apply (structural p).instantiate (g := fun i (x : Bool → Category) => pieces (x false) (x true) i)
  have a : Express Vocabulary.six.alphabet (fun x : Bool → Category => x false) := .var false
  have b : Express Vocabulary.six.alphabet (fun x : Bool → Category => x true) := .var true
  have k : Express Vocabulary.six.alphabet (fun _ : Bool → Category => construct) :=
    .apply rfl (.no rfl) (.no rfl)
  intro i
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact .apply rfl a a
  | 3 => exact .apply rfl a b
  | 4 => exact .apply rfl b a
  | 5 => exact .apply rfl b b
  | 6 => exact .apply rfl (.chain rfl a a) k
  | 7 => exact .apply rfl (.chain rfl a b) k
  | 8 => exact .apply rfl (.chain rfl b a) k
  | 9 => exact .apply rfl (.chain rfl b b) k
  | _+10 => exact k

-- Both rows are already expressible in the language. Wrapping lift in
-- a sequence preserves its immediate action, while exposing its structure.
def first := pieces m_I m_selfDual
def second := pieces (sequence m_lift m_I) m_copy

-- At a disagreement between constructors, read the input or interaction
-- occupying this position, including its polarity. Malformed observations
-- are rejected by replay below.
def findSlot (x y : Category) : Nat → Pattern
  | 0 => .fixedYes
  | i+1 =>
    if Futures.matchesTree x (first i) && Futures.matchesTree y (second i) then .pos i
    else if Futures.matchesTree x (dual (first i)) && Futures.matchesTree y (dual (second i))
      then .neg i
    else findSlot x y i

def decode (x y : Category) : Pattern :=
  match x with
  | construct => match y with
    | construct => .fixedYes
    | refute | pile _ | tick _ | parallel _ _ | sequence _ _ => findSlot x y 10
  | refute => match y with
    | refute => .fixedNo
    | construct | pile _ | tick _ | parallel _ _ | sequence _ _ => findSlot x y 10
  | pile a => match y with
    | pile b => .lift (decode a b)
    | construct | refute | tick _ | parallel _ _ | sequence _ _ => findSlot x y 10
  | tick a => match y with
    | tick b => .next (decode a b)
    | construct | refute | pile _ | parallel _ _ | sequence _ _ => findSlot x y 10
  | parallel a b => match y with
    | parallel c d => .both (decode a c) (decode b d)
    | construct | refute | pile _ | tick _ | sequence _ _ => findSlot x y 10
  | sequence a b => match y with
    | sequence c d => .seq (decode a c) (decode b d)
    | construct | refute | pile _ | tick _ | parallel _ _ => findSlot x y 10

theorem signatures (i) (hi : i < 10) :
    decode (first i) (second i) = .pos i ∧
    decode (dual (first i)) (dual (second i)) = .neg i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl,rfl⟩
  | j+10 => exact (Nat.not_lt_of_ge (Nat.le_add_left 10 j) hi).elim

theorem recover (p : Pattern) (h : Within 10 p) :
    decode (fill p first) (fill p second) = p := by
  induction p with
  | fixedYes | fixedNo => rfl
  | pos i => exact (signatures i (h i rfl)).1
  | neg i => exact (signatures i (h i rfl)).2
  | lift _ ih => exact congrArg Pattern.lift (ih h)
  | next _ ih => exact congrArg Pattern.next (ih h)
  | both _ _ l r => exact together Pattern.both (l (fun i u => h i (.inl u))) (r (fun i u => h i (.inr u)))
  | seq _ _ l r => exact together Pattern.seq (l (fun i u => h i (.inl u))) (r (fun i u => h i (.inr u)))

private theorem slotsBound (x y : Category) (n) : Within n (findSlot x y n) := by
  induction n with
  | zero => exact fun _ h => h.elim
  | succ n ih =>
    rw [findSlot]
    split
    · exact fun i h => (show n = i from h) ▸ Nat.lt_succ_self n
    split
    · exact fun i h => (show n = i from h) ▸ Nat.lt_succ_self n
    exact fun i h => Nat.lt_succ_of_lt (ih i h)

theorem bounded (a b : Category) : Within 10 (decode a b) := by
  induction a generalizing b with
  | construct | refute => cases b <;> first | exact slotsBound _ _ _ | exact fun _ h => h.elim
  | pile _ ih | tick _ ih => cases b <;> first | exact slotsBound _ _ _ | exact ih _
  | parallel _ _ l r | sequence _ _ l r =>
    cases b <;> first | exact slotsBound _ _ _ | exact fun i u => u.elim (l _ i) (r _ i)

-- Accept only after checking both observations by substitution.
def inferRule (a b : Category) : Option Pattern :=
  let p := decode a b
  if Futures.matchesTree (fill p first) a = true ∧ Futures.matchesTree (fill p second) b = true
  then some p else none

theorem exactInference (p a b) : inferRule a b = some p ↔
    Within 10 p ∧ fill p first = a ∧ fill p second = b := by
  have test (x y) : Futures.matchesTree x y = true ↔ x = y :=
    ⟨Futures.hit,fun e => e ▸ Futures.self x⟩
  unfold inferRule
  dsimp only
  constructor
  · split
    · rintro h
      cases Option.some.inj h
      rename_i e
      exact ⟨bounded a b,(test _ _).mp e.1,(test _ _).mp e.2⟩
    · intro h; cases h
  · rintro ⟨valid,rfl,rfl⟩
    rw [recover p valid]
    exact ite_eq_left ⟨Futures.self _,Futures.self _⟩

-- One example cannot suffice, even without any interaction. Put a
-- literal equal to the observed first argument on either side.
private theorem fixed (a) : Within 10 (literal a) := by
  induction a with
  | construct | refute => exact fun _ h => h.elim
  | pile _ h | tick _ h => exact h
  | parallel _ _ h k | sequence _ _ h k => exact fun i u => u.elim (h i) (k i)

theorem oneFails (a b) :
    ∃ p q, Within 10 p ∧ Within 10 q ∧ fill p (pieces a b) = fill q (pieces a b) ∧
      fill p (pieces (τ a) b) ≠ fill q (pieces (τ a) b) := by
  have h : Within 10 (.pos 0) := fun i e => (show 0 = i from e) ▸ (by decide : 0 < 10)
  refine ⟨.both (.pos 0) (literal a),.both (literal a) (.pos 0),
    fun i u => u.elim (h i) (fixed a i),fun i u => u.elim (fixed a i) (h i),?_,?_⟩
  · exact paired parallel (literalFill a _).symm (literalFill a _)
  · exact fun e => noFixedPoint a ((parallel.inj e).1.trans (literalFill a _))

-- An inferred body can combine, reverse and reuse results of interactions.
-- Given f a b = ∘ (⊙ b a) (∥ a (⊙ flip (⊙ b a))), recover all three roles.
theorem exampleBody :
    inferRule (sequence refute (parallel construct construct))
      (sequence (parallel (second 0) (second 0))
        (parallel (second 0) (dual (parallel (second 0) (second 0))))) =
      some (.seq (.pos 4) (.both (.pos 0) (.neg 4))) ∧
    inferRule construct refute = none :=
  ⟨rfl,rfl⟩

-- Nesting a variable interaction inside another exceeds this fragment.
-- Executing after interaction agrees with thenRun on the two probes,
-- yet disagrees on the associativity example from `N.Source`.
def after (a b : Category) := act (act a b) construct

theorem nestedBoundary :
    inferRule (after (first 0) (first 1)) (after (second 0) (second 1)) = some (.pos 7) ∧
    after m_no m_storedIdentity = m_I ∧ thenRun m_no m_storedIdentity = m_no :=
  ⟨rfl,rfl,rfl⟩

end Binary

/-! ### Which open mints are already actions?

The S combinator specializes in two ways. A fixed left action realizes
`S ∥ s`. In `S ⊙ f`, the input itself acts on its image. Two existing
sequences distinguish this family from every fixed left action, regardless
of the unary rule f. -/
open Source

theorem edgeAction (x : Category) :
    rule_0_S parallel rule_0_s x = act m_firstEdge x ∧
    τ (rule_0_S parallel rule_0_s x) = rule_0_S parallel rule_0_s (τ x) := ⟨rfl, actCommutes m_firstEdge x⟩

-- If we know the input, the output determines what the supplied rule
-- returned there. This says nothing about its behavior on other inputs.
theorem againstAgreement (f g : Category → Category) (x : Category) :
    rule_0_S act f x = rule_0_S act g x ↔ f x = g x :=
  ⟨fun h => Content.Compass.cancelAction x h, congrArg (act x)⟩

-- As inputs both probes have a sequence at the root. Grafting them
-- into a fixed tree gives the same outer form in both cases. Executing
-- the probes as actions gives a lift in one case and a tick in the other.
theorem againstSeparation (f : Category → Category) (r : Category) :
    ¬ (act r m_ordered = rule_0_S act f m_ordered ∧
       act r m_opposite = rule_0_S act f m_opposite) := by
  rintro ⟨h, k⟩
  rw [superposition] at h k
  generalize act r construct = a at h k
  cases a
  · exact Category.noConfusion h
  · exact Category.noConfusion h
  · exact Category.noConfusion k
  · exact Category.noConfusion h
  · exact Category.noConfusion h
  · exact Category.noConfusion h

-- No single probe works uniformly. With the identity rule the probe
-- itself supplies a matching fixed action on that input.
theorem againstOneProbe (x : Category) :
    ∃ r, act r x = rule_0_S act id x := ⟨x, rfl⟩

end N.OpenRules

/-! ### Time and the boundary of a mint

The alternatives now have separate names. Only their action on trees
enters these comparisons. No alternative definition of addition is needed.
-/
namespace N.OpenRules
open Category Source FTN

-- Two readings agree at zero. Numeral shape alone cannot pick one.
theorem paceReadings (n : Nat) :
    rule_0_paceTwice (numeral n) = numeral (n+n) ∧ rule_0_paceOnce (numeral n) = numeral n :=
  ⟨addition n n,rfl⟩

-- Even away from numerals, evolution separates these readings whenever
-- their current outputs coincide.
theorem nextPace (x : Category) (eq : rule_0_paceTwice x = rule_0_paceOnce x) :
    ticks (rule_0_paceOnce (τ x)) < ticks (rule_0_paceTwice (τ x)) := by
  have h := ((grows x).operator (τ x)).strict
  change act x x = x at eq
  rw [← actCommutes, eq] at h
  exact h

-- Moving evolution from the output to the operator produces the two atoms.
theorem clockReadings (f : Category → Category) :
    ToN.Clock.Atom f ↔
      (∀ x, f x = rule_0_clockOutside x) ∨ (∀ x, f x = rule_0_clockInside x) :=
  ToN.Clock.atoms

theorem sameClock (x : Category) :
    rule_0_clockOutside x = rule_0_clockInside x ↔ ToN.Motion.TicksOnly x :=
  ToN.Motion.coincide x

theorem clockNumerals (n : Nat) :
    rule_0_clockInside (numeral n) = numeral (n+1) ∧ rule_0_clockOutside (numeral n) = numeral (n+1) :=
  ⟨successor n,rfl⟩

theorem probe :
    m_clockProbe = parallel (rule_0_clockInside m_lift) (rule_0_clockOutside m_lift) ∧
    m_innerTick ≠ m_outerTick :=
  ⟨rfl,fun e => Category.noConfusion e⟩

-- Compare putting D in the middle block with adding it after the block.
-- Binary composition makes the two choices explicit.
private def leftDepth : Category → Nat
  | sequence l _ => (leftDepth l).succ
  | construct | refute | pile _ | tick _ | parallel _ _ => 0

private theorem overSequence (k a b) :
    advance k (sequence a b) = sequence (advance k a) (advance k b) := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg τ h

theorem globalScope (a mid d : Category) (k : Nat) :
    let l := advance k (sequence (sequence d mid) a)
    let r := advance k (sequence d (sequence mid a))
    l ≠ r ∧ sameAction l r := by
  dsimp only
  rw [overSequence,overSequence,overSequence,overSequence]
  refine ⟨fun e => ?_,fun _ => rfl⟩
  exact Nat.succ_ne_self _ (congrArg leftDepth e)

-- Moving the boundary changes which operators evolve. For every input,
-- the longer block contributes strictly more ticks after one local step.
theorem localScope (a mid d x : Category) :
    ticks (act (sequence d (sequence (τ mid) a)) x) <
      ticks (act (sequence (τ (sequence d mid)) a) x) :=
  ((grows d).operator (act (τ mid) (act a x))).strict

theorem runProbe :
    m_nowBoth = parallel (numeral 0) (numeral 0) ∧
    m_globalBoth = parallel (numeral 4) (numeral 4) ∧
    m_localBoth = parallel (numeral 3) (numeral 2) :=
  ⟨rfl,rfl,rfl⟩

end N.OpenRules

/-! ### Reading elapsed time from the endpoints

Travel is generated by calibrated translations at the root and leaves.
For a particular input, impose the Compass only at that input. It fixes
the resulting tree even when more than one clock can yield that tree. -/
namespace ToN.Clock
open N N.Category N.Futures

private theorem advanceTick (n x) : advance n (tick x) = tick (advance n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg τ ih

private theorem runTick (l r x) : run l r (tick x) = tick (run l r x) := by
  induction l with
  | zero => exact advanceTick r x
  | succ l ih => exact congrArg tick ih

private theorem signedRun (l r x) (e : tick x = τ x) :
    run l r x = advance (r+l) x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have step (n) : tick (advance n x) = τ (advance n x) := by
      induction n with
      | zero => exact e
      | succ n h => exact congrArg τ h
    exact (congrArg tick ih).trans (step _)

theorem directedRun (l r x) : before x (run l r x) ↔ run l r x = advance (r+l) x := by
  refine ⟨fun h => ?_,fun e => (extension ..).mpr ⟨_,e.trans (graftAdvance x _).symm⟩⟩
  cases l with
  | zero => rfl
  | succ l =>
    obtain ⟨a,e⟩ := (extension ..).mp h
    clear h
    induction x with
    | construct | refute => exact signedRun _ _ _ rfl
    | pile _ _ | parallel _ _ _ _ | sequence _ _ _ _ => exact Category.noConfusion e
    | tick x ih =>
      rw [runTick] at e
      exact (runTick ..).trans ((congrArg tick (ih (tick.inj e))).trans (advanceTick ..).symm)

theorem directedTravel {f} (h : Travel f) (x : Category) :
    before x (f x) ↔ f x = advance (height (f construct)) x := by
  obtain ⟨l,r,u⟩ := generated.mp h
  rw [u x,u construct,depth]
  change before x (run l r x) ↔ run l r x = advance (0+r+l) x
  rw [Nat.zero_add]
  exact directedRun l r x

-- Cancel the starting height constructively.
private theorem elapsedDifference (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => exact Nat.zero_add b
  | succ a ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]; exact ih

def Reach (x y : Category) := ∃ f, Travel f ∧ f x = y

theorem durationRecovered (x y : Category) :
    Reach x y ∧ before x y ↔ y = advance (height y - height x) x := by
  constructor
  · rintro ⟨⟨f,h,rfl⟩,u⟩
    have e := (directedTravel h x).mp u
    have diff := (congrArg height e).trans (elapsed _ _)
    rw [diff,elapsedDifference]
    exact e
  · intro e
    exact ⟨⟨advance (height y - height x),generated.mpr ⟨0,_,fun _ => rfl⟩,e.symm⟩,
      (extension ..).mpr ⟨_,e.trans (graftAdvance x _).symm⟩⟩

theorem atomicResult {f} (h : Atom f) (x : Category) :
    before x (f x) ↔ f x = τ x := by
  have e : height (f construct) = 1 := by
    rcases atoms.mp h with a|a <;> rw [a] <;> rfl
  have p := directedTravel h.1 x
  rw [e] at p
  exact p
end ToN.Clock

/-! ### Two observations on one clock

Keep each reading fixed. After substituting any supplied rules, the
remaining expression acts on categories. Start any collection of inputs
on their own τ orbits and keep any others still. At each position in
the full output tree, the number of ticks is a constant plus a fixed
number per time step. This holds even when the body executes sequences.
Agreement at times zero and one therefore decides agreement along this
trajectory. It need not determine the expression on other inputs. -/
namespace N.OpenRules
open Category

-- One tick around the result of an action is different from evolution
-- at each leaf. Count a run of ticks at a single location.
def wrap : Nat → Category → Category
  | 0, x => x
  | n+1, x => tick (wrap n x)

theorem wrapTick (k x) : wrap k (tick x) = tick (wrap k x) := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg tick h

-- Frame n a b c relates a tree at times 0, 1 and n. At each location
-- a tick can be present from the start, or contributed once per step.
inductive Frame (n : Nat) : Category → Category → Category → Prop
  | yes : Frame n construct construct construct
  | no : Frame n refute refute refute
  | up {a b c} : Frame n a b c → Frame n (pile a) (pile b) (pile c)
  | fixed {a b c} : Frame n a b c → Frame n (tick a) (tick b) (tick c)
  | growing {a b c} : Frame n a b c → Frame n a (tick b) (wrap n c)
  | pair {a b c x y z} : Frame n a b c → Frame n x y z →
      Frame n (parallel a x) (parallel b y) (parallel c z)
  | chain {a b c x y z} : Frame n a b c → Frame n x y z →
      Frame n (sequence a x) (sequence b y) (sequence c z)

namespace Frame
variable {n : Nat} {a b c d x y z : Category}

-- The two kinds of ticks can coincide in the same run. Remove a
-- constant tick first even if the derivation introduced it earlier.
private theorem strip (f : Frame n a b c) :
    ∀ u, a = tick u → ∃ v w, b = tick v ∧ c = tick w ∧ Frame n u v w := by
  induction f with
  | fixed h =>
    intro u e
    cases e
    exact ⟨_,_,rfl,rfl,h⟩
  | growing _ ih =>
    intro u e
    obtain ⟨v,w,rfl,rfl,h⟩ := ih u e
    exact ⟨_,_,rfl,wrapTick _ _,.growing h⟩
  | _ => intro u e; cases e

theorem unique (f : Frame n a b c) (g : Frame n a b d) : c = d := by
  induction b generalizing a c d with
  | construct | refute => cases f; cases g; rfl
  | pile _ ih => cases f; cases g; exact congrArg pile (ih ‹_› ‹_›)
  | parallel _ _ l r =>
    cases f; cases g
    exact paired parallel (l ‹_› ‹_›) (r ‹_› ‹_›)
  | sequence _ _ l r =>
    cases f; cases g
    exact paired sequence (l ‹_› ‹_›) (r ‹_› ‹_›)
  | tick b ih =>
    cases a with
    | tick x =>
      obtain ⟨_,_,e,rfl,p⟩ := strip f x rfl
      obtain ⟨_,_,k,rfl,q⟩ := strip g x rfl
      cases e; cases k
      exact congrArg tick (ih p q)
    | _ => cases f; cases g; exact congrArg (wrap n) (ih ‹_› ‹_›)

theorem frozen (u) : Frame n u u u := by
  induction u with
  | construct => exact .yes
  | refute => exact .no
  | pile _ h => exact .up h
  | tick _ h => exact .fixed h
  | parallel _ _ l r => exact .pair l r
  | sequence _ _ l r => exact .chain l r

private theorem mapWrap (f : Category → Category)
    (h : ∀ x, f (tick x) = tick (f x)) (k x) : f (wrap k x) = wrap k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h _).trans (congrArg tick ih)

theorem polarity (f : Frame n a b c) : Frame n (dual a) (dual b) (dual c) := by
  induction f with
  | yes => exact .no
  | no => exact .yes
  | up _ h => exact .up h
  | fixed _ h => exact .fixed h
  | growing _ h => rw [mapWrap dual (fun _ => rfl)]; exact .growing h
  | pair _ _ l r => exact .pair l r
  | chain _ _ l r => exact .chain r l

theorem evolve (f : Frame n a b c) : Frame n (τ a) (τ b) (τ c) := by
  induction f with
  | yes => exact .fixed .yes
  | no => exact .fixed .no
  | up _ h => exact .up h
  | fixed _ h => exact .fixed h
  | growing _ h => rw [mapWrap τ (fun _ => rfl)]; exact .growing h
  | pair _ _ l r => exact .pair l r
  | chain _ _ l r => exact .chain l r

theorem interact (f : Frame n a b c) (g : Frame n x y z) :
    Frame n (act a x) (act b y) (act c z) := by
  induction f generalizing x y z with
  | yes => exact g
  | no => exact g.polarity
  | up _ h => exact .up (h g)
  | fixed _ h => exact .fixed (h g)
  | @growing a b c _ h =>
    have e := mapWrap (fun t => act t z) (fun _ => rfl) n c
    change act (wrap n c) z = _ at e
    rw [e]
    exact .growing (h g)
  | pair _ _ l r => exact .pair (l g) (r g)
  | chain _ _ l r => exact l (r g)

theorem through {ι : Type} {u : Alphabet} {body : (ι → Category) → Category}
    (h : Express u body) {p q r : ι → Category} (args : ∀ i, Frame n (p i) (q i) (r i)) :
    Frame n (body p) (body q) (body r) := by
  induction h with
  | var i => exact args i
  | yes _ => exact .yes
  | no _ => exact .no
  | up _ _ h => exact .up h
  | next _ _ h => exact .fixed h
  | both _ _ _ l r => exact .pair l r
  | chain _ _ _ l r => exact .chain l r
  | flip _ _ h => exact h.polarity
  | evolve _ _ h => exact h.evolve
  | apply _ _ _ l r => exact l.interact r

private theorem substitute (p) (f : Frame n a b c) :
    Frame n (graft p a) (graft p b) (graft p c) := by
  induction p with
  | construct => exact f
  | refute => exact f.polarity
  | pile _ h => exact .up h
  | tick _ h => exact .fixed h
  | parallel _ _ l r => exact .pair l r
  | sequence _ _ l r => exact .chain l r

theorem clock (k x) : Frame k x (τ x) (advance k x) := by
  have seed : advance k construct = wrap k construct := by
    induction k with
    | zero => rfl
    | succ k h => rw [advance,h,mapWrap τ (fun _ => rfl)]; exact wrapTick _ _
  have s : Frame k construct (tick construct) (advance k construct) := by
    rw [seed]
    exact .growing .yes
  have e := substitute x s
  rw [graftUnit,graftStep,graftAdvance] at e
  exact e

end Frame

-- A single time axis may feed many arguments, including frozen inputs.
-- The result is determined pointwise along this trajectory only.
def Affine (f : Nat → Category) := ∀ k, Frame k (f 0) (f 1) (f k)

theorem closure {ι : Type} {u : Alphabet} {body : (ι → Category) → Category}
    (h : Express u body) (inputs : ι → Nat → Category) (laws : ∀ i, Affine (inputs i)) :
    Affine (fun k => body (fun i => inputs i k)) :=
  fun k => Frame.through h (fun i => laws i k)

theorem twoFrames {f g} (hf : Affine f) (hg : Affine g) :
    (∀ k, f k = g k) ↔ f 0 = g 0 ∧ f 1 = g 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, ?_⟩
  rintro ⟨p,q⟩ k
  have r := hf k
  rw [p,q] at r
  exact r.unique (hg k)

theorem onOrbit {f g} (hf : Definable f) (hg : Definable g) (x) :
    (∀ k, f (advance k x) = g (advance k x)) ↔ f x = g x ∧ f (τ x) = g (τ x) :=
  twoFrames (f := fun k => f (advance k x)) (g := fun k => g (advance k x))
    (closure hf (fun _ k => advance k x) (fun _ k => Frame.clock k x))
    (closure hg (fun _ k => advance k x) (fun _ k => Frame.clock k x))


-- One step of agreement with the output clock suffices at this input.
theorem clockMatch {f} (h : Definable f) (x) :
    (∀ k, f (advance k x) = advance k (f x)) ↔ f (τ x) = τ (f x) := by
  have a : Affine (fun k => f (advance k x)) :=
    closure h (fun _ k => advance k x) (fun _ k => Frame.clock k x)
  have b : Affine (fun k => advance k (f x)) := fun k => Frame.clock k _
  exact (twoFrames a b).trans ⟨fun p => p.2,fun p => ⟨rfl,p⟩⟩

-- A fixed argument can be used instead of inspecting the operator.
-- Two calls with keep settle the entire future action on *all* inputs.
theorem futureAction (r s : Category) :
    (∀ k, sameAction (advance k r) (advance k s)) ↔
    act r construct = act s construct ∧ act (τ r) construct = act (τ s) construct := by
  have law (t) : Affine (fun k => act (advance k t) construct) :=
    fun k => (Frame.clock k t).interact (.frozen _)
  refine Iff.trans ?_ (twoFrames (law r) (law s))
  exact ⟨fun h k => h k construct,fun h k x =>
    (superposition _ _).trans ((congrArg (fun z => graft z x) (h k)).trans
      (superposition _ _).symm)⟩

theorem oneFails : sameAction keep keepTwice ∧ ¬sameAction (τ keep) (τ keepTwice) :=
  ⟨agree,fun h => distinguish construct (h construct)⟩
end N.OpenRules

/-! ### When output shape can settle an instruction boundary

The sequence-only part of the emitter, ignoring overflow. Here small
combines rejected shapes and sub-byte fragments. Neither can participate
in a valid sequence. A block can hold one or more whole instructions. -/
namespace N.OpenRules.Emission

inductive Size where
  | small | byte | half | block

open Size

def join (a b : Size) : Size :=
  a.casesOn small
    (b.casesOn small half small small)
    (b.casesOn small small block small)
    (b.casesOn small small small block)

def whole (a : Size) : Bool := a.casesOn false false false true

-- Read "run word A B C D E" using a four- or three-argument word.
def four (a b c d e) := whole (join e (join (join a b) (join c d)))
def three (a b c d e) := whole (join e (join d (join a (join b c))))

theorem byteCase : four byte byte byte byte block = true ∧
    three byte byte byte byte block = false := ⟨rfl,rfl⟩

-- Test the five shapes, allowing arbitrary instruction counts in a block.
theorem overlap (a b c d e) :
    (four a b c d e && three a b c d e) =
      (whole a && whole b && whole c && whole d && whole e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

end N.OpenRules.Emission

/-! ### Which ambiguities can the Compass settle?

A unary reading constrained on every tree has a single duration. Compare
this with a reading constrained only on the current argument, even if we
know its height increase and the total number of ticks in the result.
-/
namespace N.OpenRules
open Category Futures Source

theorem uniformTime {f} (h : Definable f) (c : Causal f) (x) :
    f x = advance (height (f construct)) x := by
  obtain ⟨n,e⟩ := (powers h).mp c
  have t : height (f construct) = n :=
    (congrArg height (e construct)).trans ((elapsed n construct).trans (Nat.zero_add n))
  rw [t]
  exact e x

-- Pairwise over all surviving readings. Agreement at one input is
-- sufficient for agreement on every input under these hypotheses.
theorem sameDuration {f g} (hf : Definable f) (cf : Causal f)
    (hg : Definable g) (cg : Causal g) (x) :
    f x = g x ↔ height (f construct) = height (g construct) := by
  rw [uniformTime hf cf x,uniformTime hg cg x]
  exact FTN.durationFaithful ..

theorem anyDuration (n) : Definable (advance n) ∧ Causal (advance n) ∧
    height (advance n construct) = n :=
  ⟨(forwardAdvance n).1, (powers (forwardAdvance n).1).mpr ⟨n,fun _ => rfl⟩,
    (elapsed n construct).trans (Nat.zero_add n)⟩

namespace Fork

-- Evolve the result or the operator at the same fixed argument.
-- Both choices have explicit definitions in `N.Source`.
theorem readings (x) :
    rule_0_forkDeep x = τ (act x m_lift) ∧ rule_0_forkShallow x = act (τ x) m_lift ∧
    m_forkProbe = parallel (rule_0_forkDeep construct) (rule_0_forkShallow construct) ∧
    m_forkProbe = parallel m_evolveLift m_tickLift := ⟨rfl,rfl,rfl,rfl⟩

private theorem evolvePlain {a} (h : Plain a) : Plain (τ a) := by
  induction a with
  | construct | refute => trivial
  | pile _ p | tick _ p => exact p h
  | parallel _ _ p q => exact ⟨p h.1,q h.2⟩
  | sequence => exact h

private theorem inside (x) (h : Plain x) : rule_0_forkDeep x = graft x m_evolveLift :=
  (actCommutes x m_lift).trans (graftPlain h _).symm

private theorem outside (x) (h : Plain x) : rule_0_forkShallow x = graft x m_tickLift := by
  change act (τ x) m_lift = _
  rw [← graftPlain (evolvePlain h),← graftStep,graftAssoc]
  rfl

private theorem recover {x y} (h : before x y) (p : Plain y) : Plain x := by
  obtain ⟨c,e⟩ := (extension ..).mp h
  exact Laws.plainSource (x := c) (e ▸ p)

theorem admissible (x) :
    (before x (rule_0_forkDeep x) ↔ Plain x) ∧ (before x (rule_0_forkShallow x) ↔ Plain x) :=
  ⟨⟨fun h => recover h (evolvePlain (plainAction x (x := m_lift) trivial)),
     fun h => (extension ..).mpr ⟨_,inside x h⟩⟩,
   ⟨fun h => recover h (plainAction (τ x) (x := m_lift) trivial),
     fun h => (extension ..).mpr ⟨_,outside x h⟩⟩⟩

theorem equalTimes (x) (h : Plain x) :
    height (rule_0_forkDeep x) = (height x).succ ∧ height (rule_0_forkShallow x) = (height x).succ ∧
    ticks (rule_0_forkDeep x) = ticks (rule_0_forkShallow x) := by
  rw [inside x h,outside x h,Recoding.depth,Recoding.depth,ToN.Clock.cost,ToN.Clock.cost]
  exact ⟨rfl,rfl,rfl⟩

theorem incompatible (x) (h : Plain x) :
    ¬ ∃ z, before (rule_0_forkDeep x) z ∧ before (rule_0_forkShallow x) z := by
  rintro ⟨z,p,q⟩
  obtain ⟨a,e⟩ := (extension ..).mp p
  obtain ⟨b,f⟩ := (extension ..).mp q
  rw [inside x h,graftAssoc] at e
  rw [outside x h,graftAssoc] at f
  exact Category.noConfusion (Vocabulary.graftCancel x (e.symm.trans f))

-- A specified intermediate state can select a reading.
theorem throughStep (x) (h : Plain x) :
    ¬ before (τ x) (rule_0_forkDeep x) ∧ before (τ x) (rule_0_forkShallow x) := by
  rw [inside x h,outside x h,← graftStep]
  constructor
  · intro p
    obtain ⟨c,e⟩ := (extension ..).mp p
    rw [graftAssoc] at e
    exact Category.noConfusion (Vocabulary.graftCancel x e)
  · exact (extension ..).mpr ⟨m_lift,(graftAssoc x (tick construct) m_lift).symm⟩

-- Any finite number of shared steps can still be followed by the fork.
theorem afterPrefix (x) (h : Plain x) (k : Nat) :
    let a := advance k x
    before a (rule_0_forkDeep a) ∧ before a (rule_0_forkShallow a) ∧
    ¬ ∃ z, before (rule_0_forkDeep a) z ∧ before (rule_0_forkShallow a) z := by
  have p : Plain (advance k x) := by
    induction k with
    | zero => exact h
    | succ _ ih => exact evolvePlain ih
  exact ⟨(admissible _).1.mpr p, (admissible _).2.mpr p, incompatible _ p⟩

end Fork
end N.OpenRules

#print axioms N.OpenRules.uniformTime
#print axioms N.OpenRules.sameDuration
#print axioms N.OpenRules.anyDuration
#print axioms N.OpenRules.Fork.readings
#print axioms N.OpenRules.Fork.admissible
#print axioms N.OpenRules.Fork.equalTimes
#print axioms N.OpenRules.Fork.incompatible
#print axioms N.OpenRules.Fork.throughStep
#print axioms N.OpenRules.Fork.afterPrefix

/-! ### What a client can observe across a boundary

Treat the imported category as one input. A client can reuse it, apply it,
evolve it or reverse it, but cannot reach inside and edit one child.
The final observation is the client's action on any external argument.
-/
namespace N.OpenRules
open Category Futures Vocabulary

-- One change of grouping, closed under the structural constructors.
private inductive Bracket : Category → Category → Prop where
  | same (a) : Bracket a a
  | move (a b c) : Bracket (sequence (sequence a b) c) (sequence a (sequence b c))
  | back {a b} : Bracket a b → Bracket b a
  | up {a b} : Bracket a b → Bracket (pile a) (pile b)
  | next {a b} : Bracket a b → Bracket (tick a) (tick b)
  | pair {a b c d} : Bracket a b → Bracket c d → Bracket (parallel a c) (parallel b d)
  | seq {a b c d} : Bracket a b → Bracket c d → Bracket (sequence a c) (sequence b d)

private theorem Bracket.flip {a b} (h : Bracket a b) : Bracket (dual a) (dual b) := by
  induction h with
  | same => exact .same _
  | move => exact .back (.move ..)
  | back _ p => exact .back p
  | up _ p => exact .up p
  | next _ p => exact .next p
  | pair _ _ p q => exact .pair p q
  | seq _ _ p q => exact .seq q p

private theorem Bracket.step {a b} (h : Bracket a b) : Bracket (τ a) (τ b) := by
  induction h with
  | same => exact .same _
  | move => exact .move ..
  | back _ p => exact .back p
  | up _ p => exact .up p
  | next _ p => exact .next p
  | pair _ _ p q => exact .pair p q
  | seq _ _ p q => exact .seq p q

private theorem Bracket.argument (a) {x y} (h : Bracket x y) : Bracket (act a x) (act a y) := by
  induction a generalizing x y with
  | construct => exact h
  | refute => exact h.flip
  | pile _ p => exact .up (p h)
  | tick _ p => exact .next (p h)
  | parallel _ _ p q => exact .pair (p h) (q h)
  | sequence _ _ p q => exact p (q h)

private theorem Bracket.execute {a b} (h : Bracket a b) : sameAction a b := by
  induction h with
  | same | move => exact fun _ => rfl
  | back _ p => exact fun x => (p x).symm
  | up _ p => exact fun x => congrArg pile (p x)
  | next _ p => exact fun x => congrArg tick (p x)
  | pair _ _ p q => exact fun x => paired parallel (p x) (q x)
  | seq _ _ p q => exact fun x => (p _).trans (congrArg (act _) (q x))

theorem intact {f} (h : Definable f) (a b c) :
    sameAction (f (sequence (sequence a b) c)) (f (sequence a (sequence b c))) := by
  apply Bracket.execute
  exact h.preserves Bracket (fun _ => .same _) (fun _ => .same _)
    (fun _ => .up) (fun _ => .next) (fun _ => .pair) (fun _ => .seq)
    (fun _ => Bracket.flip) (fun _ => Bracket.step)
    (fun _ p q => (p.execute _).symm ▸ Bracket.argument _ q)
    (x := fun _ => sequence (sequence a b) c) (y := fun _ => sequence a (sequence b c))
    (fun _ => .move ..)

private theorem graftMonotone (a) {x y} (h : edges x ≤ edges y) :
    edges (graft a x) ≤ edges (graft a y) := by
  induction a with
  | construct => exact h
  | refute =>
    change edges (dual x) ≤ edges (dual y)
    rw [edgesDual,edgesDual]
    exact h
  | pile _ p | tick _ p => exact Nat.succ_le_succ p
  | parallel _ _ p q | sequence _ _ p q => exact Nat.add_le_add_right (Nat.add_le_add p q) 2

-- Whichever continuation is larger, one child would have to fit its
-- own extension and a second tree into the smaller space.
theorem disjointGroupings (a b c) :
    ¬ ∃ z, before (sequence (sequence a b) c) z ∧ before (sequence a (sequence b c)) z := by
  rintro ⟨z,l,r⟩
  obtain ⟨x,e⟩ := (extension ..).mp l
  obtain ⟨y,d⟩ := (extension ..).mp r
  obtain ⟨p,q⟩ := sequence.inj (e.symm.trans d)
  rcases Nat.le_total (edges x) (edges y) with h|h
  · have lt : edges (graft c x) < edges (sequence (graft b y) (graft c y)) :=
      Nat.lt_succ_of_lt (Nat.succ_le_succ (Nat.le_trans (graftMonotone c h) (Nat.le_add_left ..)))
    exact Nat.ne_of_lt lt (congrArg edges q)
  · have lt : edges (graft a y) < edges (sequence (graft a x) (graft b x)) :=
      Nat.lt_succ_of_lt (Nat.succ_le_succ (Nat.le_trans (graftMonotone a h) (Nat.le_add_right ..)))
    exact Nat.ne_of_lt lt (congrArg edges p.symm)

end N.OpenRules
#print axioms N.OpenRules.intact
#print axioms N.OpenRules.disjointGroupings

/-! ### A root selects a scope

A key names a resolved declaration, including its defining environment.
Its ordered dependencies include the alternatives visible at each use.
The folder, line number and spelling need not identify the key. The
replay theorem starts after binding, so it cannot justify concatenating
unresolved text.
-/
namespace N.Scope

variable {Key Result : Type} {deps : Key → List Key} {roots : Key → Prop}

inductive Needed (deps : Key → List Key) (roots : Key → Prop) : Key → Prop where
  | root {a} : roots a → Needed deps roots a
  | uses {a b} : Needed deps roots a → b ∈ deps a → Needed deps roots b

def Contains (deps : Key → List Key) (roots S : Key → Prop) :=
  (∀ k, roots k → S k) ∧ (∀ k, S k → ∀ j ∈ deps k, S j)

-- Least by inclusion among slices keeping the dependency lists intact.
theorem least (deps : Key → List Key) (roots : Key → Prop) :
    Contains deps roots (Needed deps roots) ∧
    ∀ S, Contains deps roots S → ∀ k, Needed deps roots k → S k := by
  refine ⟨⟨fun _ r => .root r, fun _ n _ d => .uses n d⟩,?_⟩
  intro S h k n
  induction n with
  | root r => exact h.1 _ r
  | uses _ d ih => exact h.2 _ ih _ d

-- Once bindings are fixed, requesting two views together can never
-- introduce a third dependency absent from both individual views.
theorem merge (deps : Key → List Key) (a b : Key → Prop) (k : Key) :
    Needed deps (fun i => a i ∨ b i) k ↔ Needed deps a k ∨ Needed deps b k := by
  constructor
  · intro h
    induction h with
    | root h => exact h.imp Needed.root Needed.root
    | uses _ d h => exact h.imp (fun p => .uses p d) (fun p => .uses p d)
  · have inc (r : Key → Prop) (h : ∀ i, r i → a i ∨ b i) :=
      (least deps r).2 (Needed deps (fun i => a i ∨ b i))
        ⟨fun i p => .root (h i p), fun _ n _ d => .uses n d⟩
    exact fun h => h.elim (inc a (fun _ => Or.inl) k) (inc b (fun _ => Or.inr) k)

-- A recipe may produce a tree, a family of readings, or a diagnostic.
-- Two layouts need only agree on the reachable recipes. They may give
-- their keys different positions and differ arbitrarily elsewhere.
theorem replay (level : Key → Nat)
    (earlier : ∀ k, Needed deps roots k → ∀ j ∈ deps k, level j < level k)
    (recipe : Key → List Result → Result) (x y : Key → Result)
    (left : ∀ k, Needed deps roots k → x k = recipe k ((deps k).map x))
    (right : ∀ k, Needed deps roots k → y k = recipe k ((deps k).map y)) :
    ∀ k, Needed deps roots k → x k = y k := by
  suffices bound : ∀ n k, level k < n → Needed deps roots k → x k = y k from
    fun k h => bound _ k (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro k lt h
    rw [left k h, right k h]
    apply congrArg (recipe k)
    have agree : ∀ j ∈ deps k, x j = y j :=
      fun j d => ih j (Nat.lt_of_lt_of_le (earlier k h j d) (Nat.le_of_lt_succ lt)) (.uses h d)
    generalize deps k = js at agree ⊢
    induction js with
    | nil => rfl
    | cons j js tail =>
      change x j :: js.map x = y j :: js.map y
      exact congr (congrArg List.cons (agree j (.head _))) (tail (fun i p => agree i (.tail j p)))

end N.Scope
#print axioms N.Scope.least
#print axioms N.Scope.merge
#print axioms N.Scope.replay

/-! ### When is unfolding backwards along the Compass?

Assume each dependency is strictly earlier than its user. The number of
edges in a finite unfolded tree then gives exactly the ranking needed
for replay. A dependency rank also yields one possible clock assignment.
This is about existence, with no uniqueness or physical interpretation.
-/
namespace N.Scope
open Category Futures Vocabulary

def Earlier (x y : Category) := before x y ∧ ¬ before y x

private theorem more (x y) (pos : 0 < edges y) : edges x < edges (graft x y) := by
  induction x with
  | construct => exact pos
  | refute => exact Nat.lt_of_lt_of_le pos (Nat.le_of_eq (OpenRules.edgesDual y).symm)
  | pile _ p | tick _ p => exact Nat.succ_lt_succ p
  | parallel _ _ p q | sequence _ _ p q => exact Nat.add_lt_add_right (Nat.add_lt_add p q) 2

theorem Earlier.rank {x y} (t : Earlier x y) : edges x < edges y := by
  obtain ⟨a,rfl⟩ := (extension ..).mp t.1
  cases a with
  | construct => exact (t.2 ((Laws.sameFutures ..).mpr (.inl (graftUnit _))).2).elim
  | refute => exact (t.2 ((Laws.sameFutures ..).mpr (.inr rfl)).2).elim
  | _ => exact more _ _ (Nat.zero_lt_succ _)

-- In a finite web, is there *some* way to assign Compass states so that
-- every dependency goes strictly backwards? The same criterion works
-- on infinite webs if each selected key has a finite rank.
theorem ranking {Key : Type} (uses : Key → Key → Prop) :
    (∃ state : Key → Category, ∀ i j, uses i j → Earlier (state j) (state i)) ↔
    (∃ level : Key → Nat, ∀ i j, uses i j → level j < level i) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨fun i => edges (s i),fun i j e => (h i j e).rank⟩
  · rintro ⟨n,h⟩
    refine ⟨fun i => advance (n i) construct,fun i j e => ?_⟩
    let lt := h i j e
    refine ⟨monotone _ (Nat.le_of_lt lt),fun rev => ?_⟩
    obtain ⟨p,cut⟩ := threshold construct (n j)
    exact Nat.not_le_of_lt lt ((cut _).mp (rev p ((cut _).mpr (Nat.le_refl _))))

theorem replayByTime {Key Result : Type} {deps : Key → List Key} {roots : Key → Prop}
    (state : Key → Category)
    (earlier : ∀ k, Needed deps roots k → ∀ j ∈ deps k, Earlier (state j) (state k))
    (recipe : Key → List Result → Result) (x y : Key → Result)
    (left : ∀ k, Needed deps roots k → x k = recipe k ((deps k).map x))
    (right : ∀ k, Needed deps roots k → y k = recipe k ((deps k).map y)) :
    ∀ k, Needed deps roots k → x k = y k :=
  replay (fun i => edges (state i)) (fun k p j d => (earlier k p j d).rank) recipe x y left right

end N.Scope
#print axioms N.Scope.Earlier.rank
#print axioms N.Scope.ranking
#print axioms N.Scope.replayByTime

/-! ### Undoing evolution

Every finite tree has a unique number of whole τ steps that can be
removed. This describes one trajectory. It does not recover the mints
used to construct the tree.
-/
namespace N.Rewind
open Category

theorem stepCancel {x y} (h : τ x = τ y) : x = y := by
  obtain ⟨f,e⟩ := Content.Compass.recoverTime
  exact (e x).symm.trans ((congrArg f h).trans (e y))

def First (x) := ∀ y, x ≠ τ y

-- A failed inverse leaves a verifiable witness of irreducibility.
private theorem stepOrStop (x : Category) : First x ∨ ∃ a, x = τ a := by
  induction x with
  | construct | refute => left; intro y; cases y <;> intro e <;> cases e
  | pile x h =>
    rcases h with p|⟨y,rfl⟩
    · left; intro y e; cases y <;> cases e; exact p _ rfl
    · exact .inr ⟨pile y,rfl⟩
  | tick x h =>
    rcases h with p|⟨y,rfl⟩
    · cases x with
      | construct => exact .inr ⟨construct,rfl⟩
      | refute => exact .inr ⟨refute,rfl⟩
      | _ => left; intro y e; cases y <;> first | exact p _ (tick.inj e) | cases e
    · exact .inr ⟨tick y,rfl⟩
  | parallel x y h k | sequence x y h k =>
    rcases h with p|⟨u,rfl⟩
    · left; intro z e; cases z <;> first | exact p _ (parallel.inj e).1 | exact p _ (sequence.inj e).1 | cases e
    rcases k with q|⟨v,rfl⟩
    · left; intro z e; cases z <;> first | exact q _ (parallel.inj e).2 | exact q _ (sequence.inj e).2 | cases e
    first | exact .inr ⟨parallel u v,rfl⟩ | exact .inr ⟨sequence u v,rfl⟩

theorem existsOrigin (x) : ∃ y n, First y ∧ x = advance n y := by
  suffices h : ∀ k, ∀ z, height z < k → ∃ y n, First y ∧ z = advance n y from h _ x (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => exact fun _ t => (Nat.not_lt_zero _ t).elim
  | succ k ih =>
    intro z lt
    rcases stepOrStop z with p|⟨w,rfl⟩
    · exact ⟨z,0,p,rfl⟩
    rw [progress] at lt
    obtain ⟨y,n,f,e⟩ := ih w (Nat.lt_of_succ_lt_succ lt)
    exact ⟨y,n+1,f,congrArg τ e⟩

theorem uniqueOrigin {x y s t} (hx : First x) (hy : First y)
    (e : advance s x = advance t y) : x = y ∧ s = t := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => exact ⟨e,rfl⟩
    | succ j => exact (hx (advance j y) e).elim
  | succ i h =>
    cases t with
    | zero => exact (hy (advance i x) e.symm).elim
    | succ j => exact (h (t := j) (stepCancel e)).imp_right (congrArg Nat.succ)

end N.Rewind
#print axioms N.Rewind.stepCancel
#print axioms N.Rewind.existsOrigin
#print axioms N.Rewind.uniqueOrigin

namespace N.Rewind
open Category Futures

-- A proposed inverse need only work *somewhere* in each input's future.
-- The choice of continuation can vary arbitrarily with the input.
theorem decoder {f} (h : Definable f) :
    (∀ x, ∃ y, before x y ∧ f y = x) ↔ Identity f := by
  constructor
  · intro p
    let s := sequence (pile construct) construct
    obtain ⟨a,ha,ea⟩ := p s
    obtain ⟨b,_,eb⟩ := p construct
    obtain ⟨c,rfl⟩ := (extension ..).mp ha
    have hs : seqHead (f (graft s c)) := ea.symm ▸ (show seqHead s from trivial)
    have hn : ¬seqHead (f b) := eb.symm ▸ (show ¬seqHead construct from id)
    obtain ⟨_,n,e|e⟩ := Express.tracks h (x := fun _ => graft s c) (y := fun _ => b)
      (fun _ t => t.1) hs hn
    · cases n with
      | zero => exact fun x => e (fun _ => x)
      | succ n =>
        have z : τ (advance n b) = construct := (e (fun _ => b)).symm.trans eb
        exact (noSignsAfter _ (z.symm ▸ (show Signs construct from trivial))).elim
    · have z : advance n (graft s c) = dual s :=
        (involution _).symm.trans (congrArg dual ((e (fun _ => graft s c)).symm.trans ea))
      rw [← graftAdvance, graftAssoc] at z
      exact Category.noConfusion (sequence.inj z).1
  · exact fun p x => ⟨x,fun _ => id,p x⟩

theorem undoIff (g) (h : Causal g) :
    (∃ f, Definable f ∧ ∀ x, f (g x) = x) ↔ Identity g := by
  constructor
  · rintro ⟨f,k,e⟩
    have a := (decoder k).mp (fun x => ⟨_,h x,e x⟩)
    exact fun x => (a _).symm.trans (e x)
  · exact fun e => ⟨id,.var (),e⟩

theorem inverseStep :
    (∃ undo : Category → Category, ∀ x, undo (τ x) = x) ∧
    ¬ ∃ f, Definable f ∧ ∀ x, f (τ x) = x :=
  ⟨Content.Compass.recoverTime, fun h =>
    noFixedPoint construct ((undoIff τ (fun x => (strict x).1)).mp h construct)⟩

end N.Rewind
#print axioms N.Rewind.decoder
#print axioms N.Rewind.undoIff
#print axioms N.Rewind.inverseStep

/-! ### When different pasts converge

Without a stored sequence the predecessors are comparable. A self-dual
continuation can erase which signs the earlier branches had.
-/
namespace N.Rewind
open Category Futures Vocabulary OpenRules

-- If two continuation cuts give the same final tree, the shorter
-- continuation is a right factor of the longer one.
private theorem longerThanSuffix (b y) (k : 0 < edges b) : edges y < edges (graft b y) := by
  cases b with
  | construct | refute => exact (Nat.lt_irrefl 0 k).elim
  | pile a | tick a => exact Nat.lt_succ_of_le (atLeast _ _)
  | parallel a b | sequence a b =>
    exact Nat.lt_succ_of_le (Nat.le.step (Nat.le_trans (atLeast _ _) (Nat.le_add_right ..)))

theorem factor {a b x y} (e : graft a x = graft b y) (le : edges x ≤ edges y) :
    ∃ c, y = graft c x := by
  induction b generalizing a with
  | construct => exact ⟨_,e.symm⟩
  | refute =>
    exact ⟨dual a,(involution y).symm.trans
      ((congrArg dual e.symm).trans (graftDual _ _).symm)⟩
  | pile b ih | tick b ih | parallel b _ ih _ | sequence b _ ih _ =>
    have ne : edges (graft a x) ≠ edges x :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt le (e.symm ▸ longerThanSuffix _ _ (Nat.zero_lt_succ _)))
    cases a with
    | construct => exact (ne rfl).elim
    | refute => exact (ne (edgesDual _)).elim
    | _ => first | exact ih (pile.inj e) | exact ih (tick.inj e) |
                   exact ih (parallel.inj e).1 | exact ih (sequence.inj e).1 | cases e

theorem orderedPast {a b x y} (e : graft a x = graft b y) (le : edges x ≤ edges y)
    (h : dual x ≠ x) : before b a := by
  obtain ⟨c,rfl⟩ := factor e le
  rw [←graftAssoc] at e
  exact (extension ..).mpr ⟨_,(undo x h a).symm.trans
    ((congrArg (readBack x) e).trans (undo x h _))⟩

private theorem tailPlain {a x} (h : Plain (graft a x)) : Plain x := by
  induction a with
  | construct => exact h
  | refute => exact (involution x) ▸ plainDual (x := dual x) h
  | pile _ ih | tick _ ih => exact ih h
  | parallel _ _ ih _ => exact ih h.1
  | sequence => exact h.elim

-- All the Compass predecessors of a sequence-free tree form a chain.
theorem comparable {a b z} (h : Plain z) (p : before a z) (q : before b z) :
    before a b ∨ before b a := by
  obtain ⟨x,rfl⟩ := (extension ..).mp p
  obtain ⟨y,e⟩ := (extension ..).mp q
  rcases Nat.le_total (edges x) (edges y) with l|l
  · exact .inr (orderedPast e l (signed (tailPlain h)))
  · exact .inl (orderedPast e.symm l (signed (tailPlain (e ▸ h))))

open Source

-- copy and leaves differ at the sign on the second branch.
theorem twoPasts (x) : before m_leaves (graft m_copy x) ↔ dual x = x := by
  refine (extension ..).trans ?_
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨a,b⟩ := parallel.inj h
    change x = y at a
    exact (congrArg dual a).trans b.symm
  · exact fun e => ⟨x,paired parallel rfl e.symm⟩

theorem sameResult : m_pastCopy = m_pastLeaves ∧ m_pastCopy = graft m_copy m_selfDual :=
  ⟨rfl,rfl⟩

theorem diamond :
    ¬ before m_copy m_leaves ∧ ¬ before m_leaves m_copy ∧
    ∃ z, before m_copy z ∧ before m_leaves z := by
  refine ⟨fun p => ?_,fun p => ?_,graft m_copy m_selfDual,
    (extension ..).mpr ⟨_,rfl⟩,(twoPasts m_selfDual).mpr rfl⟩
  · obtain ⟨x,e⟩ := (extension ..).mp p
    obtain ⟨l,r⟩ := parallel.inj e
    exact Category.noConfusion (l.trans r.symm)
  · exact Category.noConfusion ((twoPasts construct).mp p)

open ToN.Clock

private theorem thin {a b x} (e : graft a x = graft b x) (h : width a ≤ 1) :
    a = b ∨ a = graft b refute := by
  have leaf {u v} (eq : graft u x = graft v x) (p : 0 < edges v) (l : edges (graft u x) = edges x) :
      False := Nat.ne_of_lt (longerThanSuffix v x p) (l.symm.trans (congrArg edges eq))
  induction a generalizing b with
  | construct | refute =>
    cases b with
    | construct | refute => first | exact Or.inl rfl | exact Or.inr rfl
    | _ => first | exact (leaf e (Nat.zero_lt_succ _) rfl).elim | exact (leaf e (Nat.zero_lt_succ _) (edgesDual x)).elim
  | pile a ih | tick a ih =>
    cases b with
    | construct => exact (leaf e.symm (Nat.zero_lt_succ _) rfl).elim
    | refute => exact (leaf e.symm (Nat.zero_lt_succ _) (edgesDual x)).elim
    | _ => first
      | exact (ih (pile.inj e) h).imp (congrArg pile) (congrArg pile)
      | exact (ih (tick.inj e) h).imp (congrArg tick) (congrArg tick)
      | cases e
  | parallel a k _ _ | sequence a k _ _ =>
    have s : 2 ≤ width a + width k := Nat.add_le_add (wide a) (wide k)
    exact (Nat.not_succ_le_self 1 (Nat.le_trans s h)).elim

/-- Two predecessors of the same result, neither earlier than the other. -/
def Merge (z : Category) := ∃ a b, before a z ∧ before b z ∧ ¬before a b ∧ ¬before b a

private def Overlap (z : Category) :=
  ∃ a x, z = graft a x ∧ 1 < width a ∧ dual x = x

private theorem mergeNeed {a b x y} (e : graft a x = graft b y) (le : edges x ≤ edges y)
    (nb : ¬before b a) : Overlap (graft a x) := by
  have sx : dual x = x := by
    by_cases h : dual x = x
    · exact h
    · exact (nb (orderedPast e le h)).elim
  refine ⟨a,x,rfl,Nat.lt_of_not_ge (fun low => ?_),sx⟩
  obtain ⟨c,rfl⟩ := factor e le
  rw [←graftAssoc] at e
  rcases thin e low with p|p
  · exact nb ((extension ..).mpr ⟨_,p⟩)
  · exact nb ((extension ..).mpr ⟨_,p.trans (graftAssoc ..)⟩)

private theorem forkMerge (l r x : Category) (h : dual x = x)
    (op : Category → Category → Category)
    (inj : ∀ {a b c d}, op a b = op c d → a = c ∧ b = d)
    (subst : ∀ a b y, graft (op a b) y = op (graft a y) (graft b y)) :
    Merge (graft (op l r) x) := by
  refine ⟨op l r, op l (graft r refute), (extension ..).mpr ⟨_,rfl⟩,
    (extension ..).mpr ⟨x,?_⟩,?_,?_⟩
  · rw [subst,subst,graftAssoc]
    exact paired op rfl (congrArg (graft r) h.symm)
  · intro p
    obtain ⟨v,f⟩ := (extension ..).mp p
    rw [subst] at f
    obtain ⟨a,b⟩ := inj f
    have e := graftCancel l ((graftUnit l).trans a)
    exact Category.noConfusion (e.trans (graftCancel r b).symm)
  · intro p
    obtain ⟨v,f⟩ := (extension ..).mp p
    rw [subst] at f
    obtain ⟨a,b⟩ := inj f
    have e := graftCancel l ((graftUnit l).trans a)
    rw [← e,graftUnit] at b
    exact Category.noConfusion (graftCancel r ((graftUnit r).trans b))

private theorem under {x} (op : Category → Category)
    (inj : ∀ {a b}, op a = op b → a = b)
    (subst : ∀ a y, graft (op a) y = op (graft a y)) (h : Merge x) :
    Merge (op x) := by
  have reflect (a b) : before (op a) (op b) ↔ before a b := by
    constructor
    · intro p
      obtain ⟨v,f⟩ := (extension ..).mp p
      exact (extension ..).mpr ⟨_,inj (f.trans (subst ..))⟩
    · intro p
      obtain ⟨v,f⟩ := (extension ..).mp p
      exact (extension ..).mpr ⟨_,(congrArg op f).trans (subst ..).symm⟩
  obtain ⟨a,b,s,t,u,v⟩ := h
  exact ⟨op a,op b,(reflect ..).mpr s,(reflect ..).mpr t,fun p => u ((reflect ..).mp p),
    fun p => v ((reflect ..).mp p)⟩

/-- A branching prefix can forget relative signs exactly at a self-dual suffix. -/
theorem mergeExactly (z) :
    Merge z ↔ ∃ a x, z = graft a x ∧ 1 < width a ∧ dual x = x := by
  constructor
  · rintro ⟨a,b,p,q,m,n⟩
    obtain ⟨x,rfl⟩ := (extension ..).mp p
    obtain ⟨y,e⟩ := (extension ..).mp q
    rcases Nat.le_total (edges x) (edges y) with l|l
    · exact mergeNeed e l n
    · rw [e]
      exact mergeNeed e.symm l m
  · rintro ⟨a,x,rfl,h,s⟩
    induction a with
    | construct | refute => exact (Nat.lt_irrefl 1 h).elim
    | pile a ih => exact under pile pile.inj (fun _ _ => rfl) (ih h)
    | tick a ih => exact under tick tick.inj (fun _ _ => rfl) (ih h)
    | parallel a b _ _ => exact forkMerge a b x s parallel parallel.inj (fun _ _ _ => rfl)
    | sequence a b _ _ => exact forkMerge a b x s sequence sequence.inj (fun _ _ _ => rfl)

end N.Rewind
#print axioms N.Rewind.mergeExactly
#print axioms N.Rewind.factor
#print axioms N.Rewind.orderedPast
#print axioms N.Rewind.comparable
#print axioms N.Rewind.twoPasts
#print axioms N.Rewind.diamond
#print axioms N.Rewind.sameResult

/-! ### Does one definition determine one result?

The straight and crossed mints have the same four parameters. Each occurs
once. At a binary first argument the two middle slots can trade roles.
The two readings of each derived unary rule below come from a single
line with a single category parameter.
-/
namespace N.Singular
open Category Source Futures

-- Once the first slot is binary, the remaining ranks must be 1,0,0
-- or 0,1,0. This holds for either order of the middle two parameters.
theorem middle (l m x : Nat) :
    OpenRules.parses [2,l,m,x] ↔ (l = 1 ∧ m = 0 ∧ x = 0) ∨ (l = 0 ∧ m = 1 ∧ x = 0) := by
  constructor
  · intro h
    have k : x = 0 := Nat.eq_zero_of_le_zero h.1
    cases k
    match m with
    | 0 =>
      match l with
      | 0 => exact Nat.noConfusion (Nat.succ.inj h.2.2.2.2)
      | 1 => exact .inl ⟨rfl,rfl,rfl⟩
      | 2 => exact (Nat.not_succ_le_self 1 h.2.2.2.1).elim
      | n+3 => exact (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 n) h.2.2.1)).elim
    | 1 =>
      match l with
      | 0 => exact .inr ⟨rfl,rfl,rfl⟩
      | 1 => exact (Nat.not_succ_le_self 1 h.2.2.2.1).elim
      | n+2 => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 n) h.2.2.1)).elim
    | n+2 => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 n) h.2.1)).elim
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> exact ⟨by decide,by decide,by decide,by decide,rfl⟩

-- Read the same tokens B f x g y, with cuts after f or after f x.
theorem straight (B : Category → Category → Category) (f g : Category → Category) (x y) :
    rule_3_straight B f x (g y) = rule_2_straight B (f x) g y := rfl

theorem crossed (B : Category → Category → Category) (f g : Category → Category) (x y) :
    rule_2_crossed B f x (g y) = B x (f (g y)) ∧
    rule_3_crossed B (f x) g y = B (g (f x)) y := ⟨rfl,rfl⟩

-- The same signature and even the same argument can leave two readings.
theorem outputs (x) :
    rule_0_together x = rule_1_together x ∧
    rule_0_together x = parallel (pile x) (pile x) ∧
    rule_0_apart x = parallel (pile (pile x)) x ∧
    rule_1_apart x = parallel x (pile (pile x)) := ⟨rfl,rfl,rfl,rfl⟩

-- A common future would require each extended branch to contain two
-- more lifts than the other. Counting edges rules this out.
theorem noCommonFuture (x) :
    ¬ ∃ z, before (rule_0_apart x) z ∧ before (rule_1_apart x) z := by
  rintro ⟨z,p,q⟩
  obtain ⟨a,rfl⟩ := (extension ..).mp p
  obtain ⟨b,e⟩ := (extension ..).mp q
  rw [(outputs x).2.2.1,(outputs x).2.2.2] at e
  obtain ⟨left,right⟩ := parallel.inj e
  change pile (pile (graft x a)) = graft x b at left
  change graft x a = pile (pile (graft x b)) at right
  rw [←left] at right
  have h : Vocabulary.edges (graft x a) = Vocabulary.edges (graft x a) + 4 :=
    congrArg Vocabulary.edges right
  exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h

-- The seven explicit rules are specializations of a single higher-order mint.
theorem specialize (x : Category) (f : Category → Category) :
    rule_0_paceTwice x = rule_1_straight rule_0_M act m_0 x ∧
    rule_0_paceOnce x = rule_3_straight act rule_0_M m_0 x ∧
    rule_0_clockInside x = rule_1_straight τ act m_0 x ∧
    rule_0_clockOutside x = rule_3_straight act τ m_0 x ∧
    rule_0_forkHigher f = rule_0_straight τ τ f m_lift ∧
    rule_0_forkDeep x = rule_1_straight τ act x m_lift ∧
    rule_0_forkShallow x = rule_3_straight act τ x m_lift :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end N.Singular
#print axioms N.Singular.middle
#print axioms N.Singular.straight
#print axioms N.Singular.crossed
#print axioms N.Singular.outputs
#print axioms N.Singular.noCommonFuture
#print axioms N.Singular.specialize

/-! ### Determinacy of closed prefix input

A row identifies a particular reading of a declaration, including its
body. In the source reader, rank zero is `value` and rank n+1 is
`rule n`. A table supplies every inferred reading after binding.
Two rows clash when consuming one stream would require a single
token to be bare rules of two different arities. A category against
a bare rule of arity k leaves k new categories on the first side.
We allow arbitrary tables, even rows of different lengths.
-/
namespace N.Determinacy

inductive Need where
  | value
  | rule (extra : Nat)

open Need

def V (n : Nat) := List.replicate n value

private theorem assoc {α} (l m r : List α) : (l ++ m) ++ r = l ++ (m ++ r) := by
  induction l with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

private theorem vadd (n m : Nat) : V n ++ V m = V (n+m) := by
  induction n with
  | zero => exact congrArg V (Nat.zero_add m).symm
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (List.cons value) ih

private theorem swapV (n m : Nat) : V n ++ V m = V m ++ V n :=
  (vadd ..).trans ((congrArg V (Nat.add_comm n m)).trans (vadd ..).symm)

inductive Clash : List Need → List Need → Prop where
  | arity {i j : Nat} {xs ys} (h : i ≠ j) : Clash (rule i :: xs) (rule j :: ys)
  | skip {i xs ys} (tail : Clash xs ys) : Clash (i :: xs) (i :: ys)
  | vr {n : Nat} {xs ys} (h : Clash (V n.succ ++ xs) ys) : Clash (value :: xs) (rule n :: ys)
  | rv {n : Nat} {xs ys} (h : Clash xs (V n.succ ++ ys)) : Clash (rule n :: xs) (value :: ys)

theorem Clash.append {xs ys} (h : Clash xs ys) (l r) : Clash (xs ++ l) (ys ++ r) := by
  induction h with
  | arity e => exact .arity e
  | skip _ ih => exact .skip ih
  | vr _ ih => exact .vr (by rw [assoc] at ih; exact ih)
  | rv _ ih => exact .rv (by rw [assoc] at ih; exact ih)

theorem Clash.irrefl {xs ys} (h : Clash xs ys) : xs ≠ ys := by
  induction h with
  | arity e => exact fun p => e (Need.rule.inj (List.cons.inj p).1)
  | skip _ ih => exact fun p => ih (List.cons.inj p).2
  | vr | rv => exact fun p => Need.noConfusion (List.cons.inj p).1

private def plain : List Need → Prop
  | [] => True
  | value :: xs => plain xs
  | rule _ :: _ => False

private theorem plainV (n : Nat) : plain (V n) := by
  induction n with
  | zero => trivial
  | succ _ h => exact h

private theorem plainAdd (n : Nat) {xs} (h : plain xs) : plain (V n ++ xs) := by
  induction n with
  | zero => exact h
  | succ _ h => exact h

private theorem Clash.mixed {xs ys} (h : Clash xs ys) : ¬plain xs ∧ ¬plain ys := by
  induction h with
  | arity => exact ⟨id,id⟩
  | @skip i _ _ _ ih =>
    cases i with
    | value => exact ih
    | rule => exact ⟨id,id⟩
  | vr _ ih => exact ⟨fun b => ih.1 (plainAdd _ b),id⟩
  | rv _ ih => exact ⟨id,fun b => ih.2 (plainAdd _ b)⟩

variable {Token Row : Type}

structure Table (Token Row : Type) where
  has : Token → Row → Prop
  inputs : Row → List Need

variable {t : Table Token Row}

def Offers (t : Table Token Row) (n : Nat) := ∃ a d, t.has a d ∧ t.inputs d = V n

def Ready (t : Table Token Row) : List Need → Prop
  | [] => True
  | value :: xs => Ready t xs
  | rule n :: xs => Offers t n.succ ∧ Ready t xs

structure Separated (t : Table Token Row) : Prop where
  split : ∀ {a d e}, t.has a d → t.has a e →
    Ready t (t.inputs d) → Ready t (t.inputs e) → d = e ∨ Clash (t.inputs d) (t.inputs e)

-- Successful paths of the closed-input reader. A bare argument is one
-- token, regardless of the arity it will have when the body uses it.
inductive Reads (t : Table Token Row) : List Need → List Token → List Row → Prop where
  | done : Reads t [] [] []
  | call {a d rest words path} (entry : t.has a d)
      (more : Reads t (t.inputs d ++ rest) words path) :
      Reads t (value :: rest) (a :: words) (d :: path)
  | bare {a d n rest words path} (entry : t.has a d)
      (shape : t.inputs d = List.replicate (Nat.succ n) value)
      (more : Reads t rest words path) :
      Reads t (rule n :: rest) (a :: words) (d :: path)

private theorem cut {xs ys} (h : Ready t (xs ++ ys)) : Ready t xs ∧ Ready t ys := by
  induction xs with
  | nil => exact ⟨trivial,h⟩
  | cons i _ ih =>
    cases i with
    | value => exact ih h
    | rule => exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

private theorem Reads.ready {xs w p} (h : Reads t xs w p) : Ready t xs := by
  induction h with
  | done => trivial
  | call _ _ ih => exact (cut ih).2
  | bare u r _ ih => exact ⟨⟨_,_,u,r⟩,ih⟩

private theorem offered {d : Row} {n : Nat} (r : t.inputs d = V n) : Ready t (t.inputs d) := by
  rw [r]
  clear r
  induction n with
  | zero => trivial
  | succ _ h => exact h

private theorem countArgs (n : Nat) : (List.replicate n value).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem Clash.push {xs ys} (h : Clash xs ys) (l) : Clash (l ++ xs) (l ++ ys) := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

-- Pending clashes survive any common call. At the first unequal rank
-- the same token would have to supply two different arities.
theorem Separated.excludes (s : Separated t) {xs ys words left right}
    (h : Reads t xs words left) (k : Reads t ys words right) (c : Clash xs ys) : False := by
  induction h generalizing ys right with
  | done => cases c
  | call a p ih =>
    cases k with
    | bare b rb rest =>
      cases c with
      | vr e =>
        rcases s.split a b (cut p.ready).1 (offered rb) with rfl|ne
        · rw [← show _ = V _ from rb] at e
          exact ih rest e
        · exact (ne.mixed.2 (by rw [rb]; exact plainV _)).elim
    | call b rest =>
      cases c with
      | skip tail =>
        rcases s.split a b (cut p.ready).1 (cut rest.ready).1 with rfl|e
        · exact ih rest (tail.push _)
        · exact ih rest (e.append _ _)
  | bare a ra _ ih =>
    cases k with
    | call b rest =>
      cases c with
      | rv e =>
        rcases s.split a b (offered ra) (cut rest.ready).1 with rfl|ne
        · rw [← show _ = V _ from ra] at e
          exact ih rest e
        · exact (ne.mixed.1 (by rw [ra]; exact plainV _)).elim
    | bare b rb rest =>
      cases c with
      | skip tail => exact ih rest tail
      | arity ne =>
        rcases s.split a b (offered ra) (offered rb) with rfl|e
        · have h := congrArg List.length (ra.symm.trans rb)
          rw [countArgs,countArgs] at h
          exact ne (Nat.succ.inj h)
        · exact e.mixed.1 (by rw [ra]; exact plainV _)

theorem Separated.unique (s : Separated t) {needs words left right}
    (h : Reads t needs words left) (k : Reads t needs words right) : left = right := by
  induction h generalizing right with
  | done =>
    cases k
    rfl
  | call a p ih =>
    cases k with
    | call b q =>
      rcases s.split a b (cut p.ready).1 (cut q.ready).1 with rfl|e
      · exact congrArg (List.cons _) (ih q)
      · exact (s.excludes p q (e.append _ _)).elim
  | bare a ra _ ih =>
    cases k with
    | bare b rb q =>
      rcases s.split a b (offered ra) (offered rb) with rfl|e
      · exact congrArg (List.cons _) (ih q)
      · exact (e.irrefl (ra.trans rb.symm)).elim

-- Build two readings on the same tokens. Steps records the ability to
-- put a prefix in front of any compatible continuation. Meet pads each
-- side with the same number of category requests. After the common
-- prefix, each side has only category requests, possibly unequal counts.
private def Steps (t : Table Token Row) (xs ys : List Need) (w : List Token) :=
  ∀ ⦃tail words path⦄, Reads t (ys ++ tail) words path →
    ∃ result, Reads t (xs ++ tail) (w ++ words) result

private theorem Steps.frame {xs ys w} (p : Steps t xs ys w) (n m : Nat)
    (h : ys = V m) : Steps t (xs ++ V n) (V (m+n)) w := by
  subst ys
  intro tail words path e
  rw [←vadd,assoc] at e
  rw [assoc]
  exact p e

private def Meet (t : Table Token Row) (xs ys : List Need) :=
  ∃ (w : List Token) (n i j : Nat), Steps t (xs ++ V n) (V i) w ∧ Steps t (ys ++ V n) (V j) w

private theorem Meet.flip {xs ys} (p : Meet t xs ys) : Meet t ys xs := by
  obtain ⟨w,n,i,j,f,g⟩ := p
  exact ⟨w,n,j,i,g,f⟩

private theorem Steps.use {a d xs ys w k} (h : t.has a d) (r : t.inputs d = V k)
    (p : Steps t (V k ++ xs) ys w) : Steps t (value :: xs) ys (a :: w) := by
  intro tail words path e
  obtain ⟨_,v⟩ := p e
  rw [assoc,←r] at v
  exact ⟨_,.call h v⟩

private theorem Steps.arg {a d xs ys w} {n : Nat} (h : t.has a d) (r : t.inputs d = V n.succ)
    (p : Steps t xs ys w) : Steps t (rule n :: xs) ys (a :: w) := by
  intro tail words path e
  obtain ⟨_,v⟩ := p e
  exact ⟨_,.bare h r v⟩

private theorem emptyMeet (zero : Offers t 0) {xs} (h : Ready t xs) : Meet t xs [] := by
  induction xs with
  | nil => exact ⟨[],0,0,0,fun _ _ _ e => ⟨_,e⟩,fun _ _ _ e => ⟨_,e⟩⟩
  | cons x xs ih =>
    cases x with
    | value =>
      obtain ⟨a,d,u,v⟩ := zero
      obtain ⟨w,n,i,j,p,q⟩ := ih h
      exact ⟨a::w,n+1,i+1,j,Steps.use u v (by
        have f := p.frame 1 i rfl
        rw [assoc,vadd] at f
        exact f),Steps.use u v q⟩
    | rule k =>
      obtain ⟨a,d,u,v⟩ := h.1
      obtain ⟨w,n,i,j,p,q⟩ := ih h.2
      have f := p.frame 1 i rfl
      rw [assoc,vadd] at f
      refine ⟨a::w,n+1,i+1,j+k.succ,Steps.arg u v f,Steps.use u v ?_⟩
      change Steps t (V k.succ ++ V n) _ _
      rw [swapV]
      exact q.frame k.succ j rfl

private def cost : List Need → Nat
  | [] => 0
  | value :: xs => (cost xs).succ
  | rule n :: xs => (cost xs + n.succ).succ

private theorem charge (n) (xs : List Need) :
    cost (V n ++ xs) = cost xs + n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem readyV (n) {xs} (x : Ready t xs) : Ready t (V n ++ xs) := by
  induction n with
  | zero => exact x
  | succ _ ih => exact ih

-- This comparison terminates even when a category facing a bare rule
-- gains requests. A rule of arity k costs one more than k categories.
private theorem align (zero : Offers t 0) {xs ys}
    (a : Ready t xs) (b : Ready t ys) : Clash xs ys ∨ Meet t xs ys := by
  generalize hn : cost xs + cost ys = k
  induction k using Nat.strongRecOn generalizing xs ys with
  | ind k ih =>
    subst k
    cases xs with
    | nil => exact .inr (emptyMeet zero b).flip
    | cons x xs =>
    cases ys with
    | nil => exact .inr (emptyMeet zero a)
    | cons y ys =>
    cases x <;> cases y
    · obtain ⟨c,d,u,v⟩ := zero
      rcases ih _ (Nat.add_lt_add (Nat.lt_succ_self (cost xs)) (Nat.lt_succ_self (cost ys)))
        (xs := xs) (ys := ys) a b rfl with h|⟨w,n,i,j,p,q⟩
      · exact .inl (.skip h)
      · exact .inr ⟨c::w,n,i,j,Steps.use u v p,Steps.use u v q⟩
    · rename_i m
      obtain ⟨c,d,u,v⟩ := b.1
      rcases ih _ (Nat.add_lt_add (Nat.lt_succ_self (cost xs)) (Nat.lt_succ_self (cost ys+m.succ)))
        (readyV m.succ (xs:=xs) a) b.2 (by rw [charge,Nat.add_right_comm,Nat.add_assoc]) with h|⟨w,n,i,j,p,q⟩
      · exact .inl (.vr h)
      · rw [assoc] at p
        exact .inr ⟨c::w,n,i,j,Steps.use u v p,Steps.arg u v q⟩
    · rename_i m
      obtain ⟨c,d,u,v⟩ := a.1
      rcases ih _ (Nat.add_lt_add (Nat.lt_succ_self (cost xs+m.succ)) (Nat.lt_succ_self (cost ys)))
        a.2 (readyV m.succ (xs:=ys) b) (by rw [charge,Nat.add_right_comm,Nat.add_assoc]) with h|⟨w,n,i,j,p,q⟩
      · exact .inl (.rv h)
      · rw [assoc] at q
        exact .inr ⟨c::w,n,i,j,Steps.arg u v p,Steps.use u v q⟩
    · rename_i k m
      by_cases ne : k = m
      · subst m
        obtain ⟨c,d,u,v⟩ := a.1
        rcases ih _ (Nat.add_lt_add (Nat.lt_succ_of_le (Nat.le_add_right (cost xs) k.succ))
          (Nat.lt_succ_of_le (Nat.le_add_right (cost ys) k.succ))) a.2 b.2 rfl with h|⟨w,n,i,j,p,q⟩
        · exact .inl (.skip h)
        · exact .inr ⟨c::w,n,i,j,Steps.arg u v p,Steps.arg u v q⟩
      · exact .inl (.arity ne)

def Unique (t : Table Token Row) :=
  ∀ {words p q}, Reads t [value] words p → Reads t [value] words q → p = q

private theorem oneRoot (two : Offers t 2) (u : Unique t) {n : Nat} {words p q}
    (a : Reads t (V n.succ) words p) (b : Reads t (V n.succ) words q) : p = q := by
  induction n generalizing words p q with
  | zero => exact u a b
  | succ n ih =>
    obtain ⟨f,d,h,s⟩ := two
    have l : Reads t (V n.succ) (f::words) (d::p) :=
      .call (rest:=V n) h (by rw [s]; exact a)
    have r : Reads t (V n.succ) (f::words) (d::q) :=
      .call (rest:=V n) h (by rw [s]; exact b)
    exact (List.cons.inj (ih l r)).2

private theorem fill (zero : Offers t 0) (n : Nat) : ∃ w p, Reads t (V n) w p := by
  induction n with
  | zero => exact ⟨[],[],.done⟩
  | succ n ih =>
    obtain ⟨a,d,u,v⟩ := zero
    obtain ⟨w,p,q⟩ := ih
    exact ⟨a::w,d::p,.call (rest := V n) u (by rw [v]; exact q)⟩

-- Run a shared prefix twice, swapping the roles the second time.
-- Thus one reading needs i+j categories and the other needs j+i.
private theorem swapRead {a d e w i j n r path} (u : t.has a d) (v : t.has a e)
    (p : Steps t (t.inputs d ++ V n) (V i) w) (q : Steps t (t.inputs e ++ V n) (V j) w)
    (h : Reads t (V j ++ V i) r path) :
    ∃ l, Reads t (V ((n + n.succ).succ)) (a::w ++ (a::w ++ r)) (d::l) := by
  obtain ⟨z,hz⟩ := q h
  rw [assoc] at hz
  have h₂ : Reads t (V i ++ V n.succ) (a::w ++ r) (e::z) := by
    rw [swapV]
    exact .call (rest:=V n ++ V i) v hz
  obtain ⟨l,hl⟩ := p h₂
  rw [assoc,vadd] at hl
  exact ⟨l,.call (rest:=V (n+n.succ)) u hl⟩

-- A constant fills any remaining slots. A binary primitive lets us
-- ask for arbitrarily many categories in a single closed expression.
-- N supplies these two witnesses through ⊥ and ∥. Uniqueness here
-- concerns the path before evaluation. The reader can reject two
-- different paths even when they unfold to the same tree.
theorem uniqueIff (zero : Offers t 0) (two : Offers t 2) :
    Unique t ↔ Separated t := by
  constructor
  · intro u
    refine ⟨?_⟩
    intro a d e l r ld re
    rcases align zero ld re with c|⟨w,n,i,j,p,q⟩
    · exact .inr c
    · obtain ⟨tokens,path,h⟩ := fill zero (j+i)
      rw [←vadd] at h
      obtain ⟨_,left⟩ := swapRead l r p q h
      rw [swapV] at h
      obtain ⟨_,right⟩ := swapRead r l q p h
      exact .inl (List.cons.inj (oneRoot two u left right)).1
  · exact fun s _ _ _ => s.unique

-- A direct application to the two signatures of OpenRules.exchangeRanks.
-- Either the first operand is a bare binary rule or it is a bare unary rule.
theorem exchange : Clash [rule 1, value, value] [rule 0, value, rule 0] :=
  .arity (by decide)

-- In the two binary-first signatures of straight and crossed, the
-- category-vs-unary disagreement disappears when the unary rule is
-- applied. Either remaining category can start with another unary rule.
theorem overlap :
    ¬ Clash [rule 1, rule 0, value, value] [rule 1, value, rule 0, value] := by
  intro c
  cases c with
  | arity h => exact h rfl
  | skip r =>
    cases r with
    | rv s => exact s.mixed.1 (plainV 2)

-- A later argument can resolve a difference at an earlier position.
-- For [0,1,2] and [1,0,2] one token would have to supply both a
-- unary and a binary rule. This case is safe even with a leading value.
theorem delayed : Clash [value,rule 0,rule 1] [rule 0,value,rule 1] :=
  .vr (.skip (.arity (by decide)))

end N.Determinacy
#print axioms N.Determinacy.Separated.unique
#print axioms N.Determinacy.uniqueIff
#print axioms N.Determinacy.exchange
#print axioms N.Determinacy.overlap
#print axioms N.Determinacy.delayed

#print axioms N.OpenRules.paceReadings
#print axioms N.OpenRules.nextPace
#print axioms N.OpenRules.clockReadings
#print axioms N.OpenRules.sameClock
#print axioms N.OpenRules.clockNumerals
#print axioms N.OpenRules.probe
#print axioms N.OpenRules.globalScope
#print axioms N.OpenRules.localScope
#print axioms N.OpenRules.runProbe
#print axioms ToN.Clock.directedRun
#print axioms ToN.Clock.directedTravel
#print axioms ToN.Clock.durationRecovered
#print axioms ToN.Clock.atomicResult
#print axioms N.OpenRules.Frame.unique
#print axioms N.OpenRules.closure
#print axioms N.OpenRules.twoFrames
#print axioms N.OpenRules.onOrbit
#print axioms N.OpenRules.clockMatch
#print axioms N.OpenRules.futureAction
#print axioms N.OpenRules.oneFails
#print axioms N.OpenRules.Emission.overlap
#print axioms N.OpenRules.Emission.byteCase

#print axioms N.OpenRules.edgeAction
#print axioms N.OpenRules.againstAgreement
#print axioms N.OpenRules.againstSeparation
#print axioms N.OpenRules.againstOneProbe
#print axioms N.Express.instantiate
#print axioms N.OpenRules.twiceRanks
#print axioms N.OpenRules.exchangeRanks
#print axioms N.OpenRules.repeated
#print axioms N.OpenRules.twiceUniform
#print axioms N.OpenRules.forced
#print axioms N.OpenRules.orderHidden
#print axioms N.OpenRules.agreeExactly
#print axioms N.OpenRules.counterexample
#print axioms N.OpenRules.wordAgreement
#print axioms N.OpenRules.doubling
#print axioms N.OpenRules.squaring
#print axioms N.OpenRules.signedSquare
#print axioms N.OpenRules.noSignDispatch
#print axioms N.OpenRules.structural
#print axioms N.OpenRules.recover
#print axioms N.OpenRules.infer
#print axioms N.OpenRules.identified
#print axioms N.OpenRules.reverseCopy
#print axioms N.OpenRules.oneInsufficient
#print axioms N.OpenRules.limit
#print axioms N.OpenRules.undo
#print axioms N.OpenRules.oneExample
#print axioms N.OpenRules.fits
#print axioms N.OpenRules.triple
#print axioms N.OpenRules.shortest
#print axioms N.OpenRules.visible
#print axioms N.OpenRules.shared
#print axioms N.OpenRules.roles
#print axioms N.OpenRules.twoTags
#print axioms N.OpenRules.exchangeRoles
#print axioms N.OpenRules.Binary.signatures
#print axioms N.OpenRules.Binary.recover
#print axioms N.OpenRules.Binary.bounded
#print axioms N.OpenRules.Binary.exactInference
#print axioms N.OpenRules.Binary.oneFails
#print axioms N.OpenRules.Binary.exampleBody
#print axioms N.OpenRules.Binary.nestedBoundary
#print axioms N.OpenRules.Binary.usesSix
#print axioms ToN.theory
#print axioms N.Futures.Laws.tickAsInput
#print axioms N.Futures.Laws.overlap
#print axioms N.Futures.Laws.causalAction
#print axioms N.Futures.Laws.onto
#print axioms N.Futures.Laws.evolution
#print axioms N.Futures.Laws.boundary
#print axioms N.Futures.Laws.lastingIdentity
#print axioms N.Futures.Laws.serial
#print axioms N.Futures.Laws.three
#print axioms N.Futures.Laws.independent
#print axioms N.Futures.Laws.reversibleLeaf
#print axioms N.Futures.Laws.negative
#print axioms N.Futures.Reference.unique
#print axioms N.Futures.Reference.roles
#print axioms N.Futures.Reference.blank
#print axioms N.Futures.Reference.temporalLimit
#print axioms N.Futures.Reference.faithful
#print axioms N.Futures.Reference.eitherWire
#print axioms N.Futures.Exchange.twice
#print axioms N.Futures.Exchange.polarity
#print axioms N.Futures.Exchange.continuation
#print axioms N.Futures.Exchange.sign
#print axioms N.Futures.Exchange.interaction
#print axioms N.Futures.Exchange.questions
#print axioms N.Futures.Exchange.order
#print axioms N.Futures.Exchange.profiles
#print axioms N.Futures.Exchange.conjugate
#print axioms N.Futures.Exchange.tickCover
#print axioms N.Futures.Exchange.alternative
#print axioms N.Futures.Exchange.exactlyTwo
#print axioms N.Futures.Exchange.oneBit
#print axioms N.Futures.Serial.compass
#print axioms N.Futures.Serial.clock
#print axioms N.Futures.Serial.sign
#print axioms N.Futures.Serial.profile
#print axioms N.Futures.Serial.sameFamily
#print axioms N.Futures.Serial.sameOutsideSequences
#print axioms N.Futures.Serial.sameContent
#print axioms N.Futures.Serial.conjugate
#print axioms N.Futures.Serial.obstruction
#print axioms N.Futures.Serial.both
#print axioms N.Futures.Serial.orient
#print axioms N.Futures.Recoding.twice
#print axioms N.Futures.Recoding.signs
#print axioms N.Futures.Recoding.substitution
#print axioms N.Futures.Recoding.clocks
#print axioms N.Futures.Recoding.order
#print axioms N.Futures.Recoding.histories
#print axioms N.Futures.Recoding.splitProfile
#print axioms N.Futures.Recoding.questions
#print axioms N.Futures.Recoding.plainAction
#print axioms N.Futures.Observation.Probe.accumulate
#print axioms N.Futures.Observation.Probe.execute
#print axioms N.Futures.Observation.exactTests
#print axioms N.Futures.Observation.four
#print axioms N.Content.History.Transport.exactBoundary
#print axioms N.Content.History.Transport.realized
#print axioms N.Content.History.Transport.oneBit
#print axioms N.Content.History.Transport.unmarked
#print axioms N.Content.History.Transport.twoClocks
#print axioms FTN.Erasure.Entropy.merge
#print axioms FTN.Erasure.Entropy.observation
#print axioms FTN.Erasure.Entropy.gibbs
#print axioms N.Futures.Laws.directions
#print axioms N.Futures.Laws.transport
#print axioms N.Futures.Laws.range
#print axioms N.Futures.Laws.sameFutures
#print axioms N.Futures.Laws.clockTest
#print axioms N.Futures.Laws.identity
#print axioms N.Futures.Reference.read
#print axioms N.Futures.Reference.actual
#print axioms N.Futures.Exchange.otherCover
#print axioms N.Futures.Observation.Probe.test
#print axioms N.Futures.Recoding.levels
#print axioms N.Content.History.Transport.alternative
#print axioms N.Futures.threshold
#print axioms N.Futures.guard
#print axioms N.Futures.reflection
#print axioms ToN.Clock.readClocks
#print axioms ToN.Clock.combined
#print axioms ToN.Clock.orderLoss
#print axioms ToN.Clock.completeTests
#print axioms ToN.Clock.twoReadings
#print axioms ToN.Clock.activeResponse
#print axioms N.Content.History.snapshotBasis
#print axioms N.Content.History.finishedBasis
#print axioms N.Content.History.exactLibrary
#print axioms N.Content.History.origins
#print axioms N.Content.History.looseComplete
#print axioms N.Content.History.vacuumRight
#print axioms N.Content.History.simultaneous
#print axioms N.Content.History.fourSuffice
#print axioms N.Content.History.fourNeeded
#print axioms N.Content.History.independentBranches
#print axioms N.Content.History.fragmentIff
#print axioms N.Content.History.tradeClock
#print axioms N.Content.History.irrespective
#print axioms N.Content.History.continuation
#print axioms N.Content.History.reachShell
#print axioms N.Content.History.leastShell
#print axioms N.Content.History.compulsory
#print axioms N.Content.History.progressIsNotEnough
#print axioms N.Futures.extension
#print axioms N.Futures.probes
#print axioms N.Futures.powers
#print axioms N.Futures.branches
#print axioms N.Futures.oneStep
#print axioms N.Futures.strict
#print axioms N.Futures.onHistories
#print axioms N.Futures.minimalRule
#print axioms N.Futures.headFails
#print axioms N.Content.History.Bits.capacity
#print axioms N.Content.History.Bits.fixedSign
#print axioms N.Content.History.Bits.freeSign
#print axioms N.Content.Compass.cancelAction
#print axioms N.Content.Compass.decoder
#print axioms N.Content.Compass.reach
#print axioms N.Content.Compass.potentials
#print axioms N.Content.Compass.noSingleScale
#print axioms N.Content.Compass.ambiguity
#print axioms N.Content.Compass.balance
#print axioms N.Content.Compass.irreversible
#print axioms N.Content.Compass.advancement
#print axioms N.Content.Compass.erasureWithoutTick
#print axioms N.Content.Compass.twoScales
#print axioms N.Content.Compass.recoverTime
#print axioms N.Content.Compass.histories
#print axioms N.Content.Compass.minimum
#print axioms ToN.Clock.cost
#print axioms ToN.Clock.center
#print axioms ToN.Clock.linear
#print axioms ToN.Clock.rightAction
#print axioms ToN.Clock.head
#print axioms ToN.Clock.leaf
#print axioms ToN.Clock.compose
#print axioms ToN.Clock.count
#print axioms ToN.Clock.depth
#print axioms ToN.Clock.separate
#print axioms ToN.Clock.generated
#print axioms ToN.Clock.atoms
#print axioms ToN.Clock.historyWidth
#print axioms ToN.Clock.historyCost
#print axioms ToN.Clock.historyInteraction
#print axioms ToN.Clock.throughInput
#print axioms ToN.Clock.throughOperator
#print axioms ToN.Clock.select
#print axioms ToN.Coupling.existsLaw
#print axioms ToN.Coupling.onePair
#print axioms ToN.Coupling.rigid
#print axioms ToN.Coupling.scalarIff
#print axioms ToN.Coupling.independentIff
#print axioms ToN.Coupling.angularForm
#print axioms ToN.Coupling.mixedOnly
#print axioms ToN.Coupling.normalized
#print axioms ToN.Coupling.noGainIff
#print axioms ToN.Coupling.rightIffNoGain
#print axioms ToN.Coupling.noDirection
#print axioms ToN.Coupling.recoverVelocity
#print axioms ToN.Coupling.arbitrary
#print axioms ToN.Compass.orderBalance
#print axioms ToN.Compass.orderCost
#print axioms ToN.Compass.bestOrder
#print axioms ToN.Compass.orderOrthogonal
#print axioms ToN.Compass.orderRecovery
#print axioms ToN.Compass.orderStrict
#print axioms ToN.Compass.firstLifts
#print axioms ToN.Compass.midpoint
#print axioms ToN.Compass.meanBalance
#print axioms ToN.Compass.uniqueMean
#print axioms ToN.Compass.meanStrict
#print axioms ToN.Compass.cyclic
#print axioms ToN.Compass.torque
#print axioms ToN.Compass.perpendicular
#print axioms ToN.Compass.reversedTorque
#print axioms ToN.Compass.gainBalance
#print axioms ToN.Compass.uniqueDrive
#print axioms ToN.Compass.strictAlignment
#print axioms N.Futures.coarse
#print axioms N.Futures.strictIsInvisible
#print axioms N.Futures.atomDirection
#print axioms N.Futures.exactBudget
#print axioms N.Futures.balance
#print axioms N.Futures.twoBits
#print axioms N.Futures.autonomous
#print axioms ToN.Notation.shells
#print axioms ToN.Notation.distinct
#print axioms ToN.Notation.sameTick
#print axioms ToN.Notation.allFour
#print axioms ToN.Compass.twoEnds
#print axioms ToN.Compass.lockedAxisFails
#print axioms ToN.Compass.hurwitzActions
#print axioms N.Spin.classification
#print axioms N.Spin.fixedInEveryProfile
#print axioms N.Spin.preservesContent
#print axioms N.Spin.polarityNotCentral
#print axioms FTN.Hamilton.Exact.Units.unique
#print axioms FTN.Hamilton.Exact.Units.antipode
#print axioms FTN.Hamilton.Exact.Units.unit
#print axioms FTN.Hamilton.Exact.Units.exhaustive
#print axioms FTN.Hamilton.Exact.Units.sectors
#print axioms ToN.Compass.geometric
#print axioms ToN.Compass.covariance
#print axioms ToN.Compass.noRadialContribution
#print axioms ToN.Compass.antipodalActions
#print axioms ToN.Compass.centralAction
#print axioms ToN.Compass.spinFlip
#print axioms ToN.Compass.coupled
#print axioms ToN.Compass.tickScale
#print axioms ToN.Compass.notDecreasing
#print axioms ToN.Shell.orientations
#print axioms ToN.Shell.examples
#print axioms ToN.Shell.visibleSign
#print axioms ToN.Shell.polarityFails
#print axioms ToN.Shell.choose
#print axioms ToN.Shell.chainSign
#print axioms ToN.Shell.signedMotion
#print axioms ToN.Shell.forcedByMotion
#print axioms ToN.Shell.compatible
#print axioms ToN.Shell.concrete
#print axioms ToN.Shell.mixed
#print axioms ToN.Shell.oppositeMotions
#print axioms N.Content.distinguishIff
#print axioms N.Content.realizes
#print axioms N.Content.combine
#print axioms N.Content.History.recover
#print axioms N.Content.History.advance
#print axioms N.Content.History.invert
#print axioms N.Content.History.interact
#print axioms N.Content.History.sameTests
#print axioms N.Content.History.birthAndEmpty
#print axioms N.Macros.finiteSeeds
#print axioms N.Vocabulary.twoSides
#print axioms N.Vocabulary.sharedForms
#print axioms N.Vocabulary.exchange
#print axioms N.Vocabulary.noParallelMirror
#print axioms N.Vocabulary.noActionMirror
#print axioms N.Vocabulary.noGraftMirror
#print axioms N.Macros.six
#print axioms N.Macros.bothAttain
#print axioms N.Macros.incompatible
#print axioms FTN.Chains.mirrorValue
#print axioms FTN.Chains.reflectProduct
#print axioms FTN.Chains.reflectStep
#print axioms FTN.Chains.reflectTwice
#print axioms ToN.Motion.normal
#print axioms ToN.Motion.reflectionPlane
#print axioms ToN.Motion.faithfulNormal
#print axioms ToN.Motion.fixedPlane
#print axioms FTN.Stages.Checklist.exactCharacterization
#print axioms FTN.Stages.Checklist.maximalIff
#print axioms FTN.Stages.Checklist.exhaustive
#print axioms FTN.Stages.Checklist.Menu.exactIff
#print axioms FTN.Stages.Checklist.Menu.minimum
#print axioms FTN.Stages.Checklist.Menu.counts
#print axioms FTN.Stages.Checklist.timingUnderdetermined
#print axioms FTN.Transport.maximalIff
#print axioms FTN.Transport.sameGuarantees
#print axioms FTN.Capacity.strict
#print axioms FTN.Capacity.noLast
#print axioms FTN.Capacity.chuLift
#print axioms FTN.Capacity.timing
#print axioms FTN.Transport.three
#print axioms FTN.Capacity.independentAt
#print axioms FTN.Transport.exhaustiveIffReachability
#print axioms FTN.Transport.unrestrictedIncomplete
#print axioms FTN.Transport.enoughIff
#print axioms FTN.Transport.forcedIff
#print axioms FTN.Transport.leastIff
#print axioms FTN.Transport.minimalIsLeast
#print axioms FTN.Transport.Chain.minimalSteps
#print axioms N.forcedEvolution
#print axioms N.twoCovers
#print axioms FTN.Erasure.exactObservation
#print axioms FTN.Erasure.forgetTag
#print axioms FTN.Erasure.best
#print axioms FTN.Erasure.losslessIff
#print axioms FTN.Erasure.commonSplitIff
#print axioms FTN.Erasure.probesIff
#print axioms FTN.Erasure.binaryMinimum
#print axioms FTN.Erasure.sizeIndependent
#print axioms FTN.Erasure.binaryRate
#print axioms FTN.Erasure.oneBudget
#print axioms FTN.Finite.decoderIff
#print axioms FTN.Finite.leastSteps
#print axioms FTN.Finite.exhaustive
#print axioms FTN.Finite.independent
#print axioms FTN.Finite.realized
#print axioms FTN.Finite.characterization
#print axioms FTN.Finite.minimalChecklist
#print axioms N.Vocabulary.census
#print axioms N.Vocabulary.groundTest
#print axioms N.Vocabulary.uniformTest
#print axioms N.Vocabulary.shortest
#print axioms N.Vocabulary.shortestUniform
#print axioms N.signChangeOutside
#print axioms FTN.Hamilton.Exact.hurwitzFamily
#print axioms FTN.Hamilton.Exact.coordinateTests
#print axioms FTN.Hamilton.Exact.maximalCycle
#print axioms FTN.Tower.exactComposition
#print axioms FTN.Tower.allLevelsWitness
#print axioms FTN.Tower.isolatesIff
#print axioms FTN.ftn
#print axioms FTN.primeDuration
#print axioms FTN.Tower.commutatorToAssociator
#print axioms FTN.Tower.defectFormula
#print axioms FTN.Geometry.cocycle
#print axioms FTN.Geometry.determinant


/-! ### Library operations in the FTN witnesses -/
namespace FTN
open N N.Category N.Source

-- The binary digit and the truth value use opposite labels for each leaf.
-- With the bit labels, the very same operation is addition modulo two.
theorem bitReading (x y : Bool) :
    «rule_0_⊕» (Geometry.leaf (!x)) (Geometry.leaf (!y)) = Geometry.leaf (!(x ^^ y)) := by
  cases x <;> cases y <;> rfl

-- Check repeated translations and the archived stage certificates
-- against the independently minted arithmetic literals.
theorem sealReading :
    m_six = m_6 ∧ m_sixAgain = m_6 ∧
    m_beforeCheck = parallel (numeral 7) m_checkedAt ∧
    m_seals = m_literalSeals ∧
    m_literalSeals = parallel (parallel (numeral 8) (numeral 9))
                               (parallel (numeral 9) (numeral 10)) :=
  ⟨rfl, rfl, rfl, rfl, construction.certificates⟩

end FTN
#print axioms FTN.bitReading
#print axioms FTN.sealReading

/-! ### Arithmetic read from the standard library

Fix one finite expression on two categories. Giving its answers at
(0,0), (1,0) and (0,1) suffices to certify addition on all naturals.
The two axes can vary independently. No arithmetic rule for arbitrary
unfolded trees follows from these tests.
-/
namespace N.Naturals
open Category Source OpenRules FTN

theorem literals :
    m_0 = numeral 0 ∧ m_1 = numeral 1 ∧ m_2 = numeral 2 ∧ m_3 = numeral 3 ∧
    m_4 = numeral 4 ∧ m_5 = numeral 5 ∧ m_6 = numeral 6 ∧ m_7 = numeral 7 ∧
    m_8 = numeral 8 ∧ m_9 = numeral 9 ∧ m_10 = numeral 10 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Corners are the outputs at (0,0), (m,0), (0,n), (m,n).
-- Each varying tick comes from one axis and survives in the joint result.
private inductive Corners : Category → Category → Category → Category → Prop
  | yes : Corners construct construct construct construct
  | no : Corners refute refute refute refute
  | up {a b c d} : Corners a b c d → Corners (pile a) (pile b) (pile c) (pile d)
  | fixed {a b c d} : Corners a b c d → Corners (tick a) (tick b) (tick c) (tick d)
  | left {a b c d} : Corners a b c d → Corners a (tick b) c (tick d)
  | right {a b c d} : Corners a b c d → Corners a b (tick c) (tick d)
  | pair {a b c d p q r s} : Corners a b c d → Corners p q r s →
      Corners (parallel a p) (parallel b q) (parallel c r) (parallel d s)
  | chain {a b c d p q r s} : Corners a b c d → Corners p q r s →
      Corners (sequence a p) (sequence b q) (sequence c r) (sequence d s)

namespace Corners
variable {a b c d p q r s : Category}

private theorem polarity (h : Corners a b c d) : Corners (dual a) (dual b) (dual c) (dual d) := by
  induction h with
  | yes => exact .no
  | no => exact .yes
  | up _ f => exact .up f
  | fixed _ f => exact .fixed f
  | left _ f => exact .left f
  | right _ f => exact .right f
  | pair _ _ f g => exact .pair f g
  | chain _ _ f g => exact .chain g f

private theorem evolve (h : Corners a b c d) : Corners (τ a) (τ b) (τ c) (τ d) := by
  induction h with
  | yes => exact .fixed .yes
  | no => exact .fixed .no
  | up _ f => exact .up f
  | fixed _ f => exact .fixed f
  | left _ f => exact .left f
  | right _ f => exact .right f
  | pair _ _ f g => exact .pair f g
  | chain _ _ f g => exact .chain f g

private theorem interact (h : Corners a b c d) (z : Corners p q r s) :
    Corners (act a p) (act b q) (act c r) (act d s) := by
  induction h generalizing p q r s with
  | yes => exact z
  | no => exact z.polarity
  | up _ f => exact .up (f z)
  | fixed _ f => exact .fixed (f z)
  | left _ f => exact .left (f z)
  | right _ f => exact .right (f z)
  | pair _ _ f g => exact .pair (f z) (g z)
  | chain _ _ f g => exact f (g z)

private theorem through {ι : Type} {u : Alphabet} {f : (ι → Category) → Category}
    (h : Express u f) {x y z w : ι → Category} (args : ∀ i, Corners (x i) (y i) (z i) (w i)) :
    Corners (f x) (f y) (f z) (f w) := by
  induction h with
  | var i => exact args i
  | yes _ => exact .yes
  | no _ => exact .no
  | up _ _ f => exact .up f
  | next _ _ f => exact .fixed f
  | both _ _ _ f g => exact .pair f g
  | chain _ _ _ f g => exact .chain f g
  | flip _ _ f => exact f.polarity
  | evolve _ _ f => exact f.evolve
  | apply _ _ _ f g => exact f.interact g

private theorem combine (h : Corners a b c d) (e : a = construct) :
    d = act b c ∧ ∀ x, act b (tick x) = tick (act b x) := by
  induction h with
  | yes => exact ⟨rfl, fun _ => rfl⟩
  | left _ f => exact ⟨congrArg tick (f e).1, fun x => congrArg tick ((f e).2 x)⟩
  | right _ f => exact ⟨(congrArg tick (f e).1).trans ((f e).2 _).symm, (f e).2⟩
  | _ => cases e

end Corners

def TwoInputs (f : Category → Category → Category) :=
  Express Vocabulary.six.alphabet (fun x : Bool → Category => f (x false) (x true))

variable {f : Category → Category → Category}

private theorem grid (h : TwoInputs f) (m n : Nat) :
    Corners (f m_0 m_0) (f (numeral m) m_0) (f m_0 (numeral n)) (f (numeral m) (numeral n)) := by
  let args (l r : Category) : Bool → Category := fun i => if i then r else l
  exact Corners.through h (x := args m_0 m_0) (y := args (numeral m) m_0)
    (z := args m_0 (numeral n)) (w := args (numeral m) (numeral n)) (by
      intro i
      cases i with
      | false =>
        change Corners construct (numeral m) construct (numeral m)
        induction m with
        | zero => exact .yes
        | succ _ h => exact .left h
      | true =>
        change Corners construct construct (numeral n) (numeral n)
        induction n with
        | zero => exact .yes
        | succ _ h => exact .right h)

theorem split (h : TwoInputs f) (zero : f m_0 m_0 = m_0) (m n : Nat) :
    f (numeral m) (numeral n) = act (f (numeral m) m_0) (f m_0 (numeral n)) := by
  exact ((grid h m n).combine zero).1

private theorem line : Affine numeral := by
  intro n
  have h := Frame.clock n construct
  rw [show advance n construct = numeral n from (duration n 0).trans (congrArg numeral (Nat.zero_add n))] at h
  exact h

private theorem axes (h : TwoInputs f) :
    Affine (fun k => f (numeral k) m_0) ∧ Affine (fun k => f m_0 (numeral k)) := by
  have left : Affine (fun k => f (numeral k) m_0) :=
    closure h (fun i k => if i then m_0 else numeral k)
      (by intro i; cases i; exact line; exact fun _ => .frozen _)
  have right : Affine (fun k => f m_0 (numeral k)) :=
    closure h (fun i k => if i then numeral k else m_0)
      (by intro i; cases i; exact fun _ => .frozen _; exact line)
  exact ⟨left,right⟩

theorem threeTests (h : TwoInputs f) :
    (∀ m n, f (numeral m) (numeral n) = numeral (m+n)) ↔
      f m_0 m_0 = m_0 ∧ f m_1 m_0 = m_1 ∧ f m_0 m_1 = m_1 := by
  refine ⟨fun p => ⟨p 0 0,p 1 0,p 0 1⟩, ?_⟩
  rintro ⟨z,l,r⟩ m n
  obtain ⟨left,right⟩ := axes h
  rw [split h z, (twoFrames left line).mpr ⟨z,l⟩ m, (twoFrames right line).mpr ⟨z,r⟩ n]
  exact (addition m n).trans (congrArg numeral (Nat.add_comm _ _))

theorem plus (m n : Nat) :
    «rule_0_+» (numeral m) (numeral n) = numeral (m+n) :=
  (threeTests (f := «rule_0_+») (.apply rfl (.var false) (.var true))).mpr ⟨rfl,rfl,rfl⟩ m n

theorem successorLaw (n : Nat) :
    rule_0_s (numeral n) = numeral (n+1) ∧ rule_0_s (numeral n) = τ (numeral n) :=
  ⟨rfl,(successor n).symm⟩

theorem boundary :
    «rule_0_+» m_1 m_lift ≠ «rule_0_+» m_lift m_1 ∧ rule_0_s m_lift ≠ τ m_lift :=
  ⟨fun e => Category.noConfusion e,fun e => Category.noConfusion e⟩

theorem noProduct (h : TwoInputs f) :
    ¬ ∀ m n, f (numeral m) (numeral n) = numeral (m*n) := by
  intro p
  have bad := split h (p 0 0) 1 1
  change f (numeral 1) (numeral 1) = act (f (numeral 1) (numeral 0)) (f (numeral 0) (numeral 1)) at bad
  rw [p,p,p] at bad
  exact Category.noConfusion bad


/-! ### Which operations on two tick numerals are expressible?

An expression that always returns tick numerals determines a natural
function. Its output tick count has two independent coefficients and a
constant. Conversely every such combination comes from a finite expression.
-/
private theorem balance {a b c d} (h : Corners a b c d) :
    ticks d + ticks a = ticks b + ticks c := by
  induction h with
  | yes | no => rfl
  | up _ h => exact h
  | fixed _ h => rw [ticks,ticks,ticks,ticks,Nat.succ_add,Nat.succ_add,Nat.add_succ,Nat.add_succ,h]
  | left _ h => rw [ticks,ticks,Nat.succ_add,Nat.succ_add,h]
  | right _ h => rw [ticks,ticks,Nat.succ_add,Nat.add_succ,h]
  | pair _ _ p q | chain _ _ p q =>
    rw [ticks,ticks,ticks,ticks]
    rw [Nat.add_add_add_comm,p,q,Nat.add_add_add_comm]

private theorem rate {k a b c} (h : Frame k a b c) :
    ∃ r, ticks b = ticks a + r ∧ ticks c = ticks a + k*r := by
  have wraps (x) : ticks (wrap k x) = ticks x + k := by
    clear h
    induction k with
    | zero => rfl
    | succ _ h => exact congrArg Nat.succ h
  induction h with
  | yes | no => exact ⟨0,rfl,rfl⟩
  | up _ h => exact h
  | fixed _ h =>
    obtain ⟨r,p,q⟩ := h
    exact ⟨r,(congrArg Nat.succ p).trans (Nat.succ_add _ _).symm,
      (congrArg Nat.succ q).trans (Nat.succ_add _ _).symm⟩
  | growing _ h =>
    obtain ⟨r,p,q⟩ := h
    refine ⟨r+1,congrArg Nat.succ p,?_⟩
    rw [wraps,q,Nat.mul_succ,Nat.add_assoc]
  | pair _ _ h j | chain _ _ h j =>
    obtain ⟨r,p,q⟩ := h
    obtain ⟨s,u,v⟩ := j
    refine ⟨r+s,?_,?_⟩
    · rw [ticks,ticks,p,u,Nat.add_add_add_comm]
    · rw [ticks,ticks,q,v,Nat.mul_add,Nat.add_add_add_comm]

private theorem slope {f : Nat → Category} (h : Affine f) :
    ∃ r, ∀ k, ticks (f k) = ticks (f 0) + k*r := by
  obtain ⟨r,p,_⟩ := rate (h 1)
  refine ⟨r,fun k => ?_⟩
  obtain ⟨s,u,v⟩ := rate (h k)
  exact (FTN.Arithmetic.addCancel (u.symm.trans p)) ▸ v

private theorem count (k : Nat) : ticks (numeral k) = k := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg Nat.succ h

private def multiple : Nat → Category → Category
  | 0, _ => construct
  | n+1, x => act (multiple n x) x

private theorem represent (n : Nat) (i : Bool) :
    Express Vocabulary.six.alphabet (fun x : Bool → Category => multiple n (x i)) := by
  induction n with
  | zero => exact .apply rfl (.no rfl) (.no rfl)
  | succ _ h => exact .apply rfl h (.var i)

private theorem repeatValue (n k : Nat) : multiple n (numeral k) = numeral (k*n) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [multiple,h,addition,Nat.mul_succ,Nat.add_comm]

theorem classification (g : Nat → Nat → Nat) :
    (∃ f, TwoInputs f ∧ ∀ m n, f (numeral m) (numeral n) = numeral (g m n)) ↔
    ∃ c l r, ∀ m n, g m n = c + m*l + n*r := by
  constructor
  · rintro ⟨f,h,v⟩
    obtain ⟨left,right⟩ := axes h
    obtain ⟨l,a⟩ := slope left
    obtain ⟨r,b⟩ := slope right
    refine ⟨g 0 0,l,r,fun m n => ?_⟩
    have q := balance (grid h m n)
    rw [a,b,show m_0 = numeral 0 from rfl] at q
    rw [v,v,count,count] at q
    rw [Nat.add_comm,← Nat.add_assoc,Nat.add_right_comm (g 0 0 + m*l),Nat.add_comm _ (g 0 0)] at q
    exact Arithmetic.addCancel q
  · rintro ⟨c,l,r,H⟩
    have constant : Express Vocabulary.six.alphabet (fun _ : Bool → Category => numeral c) := by
      clear H
      induction c with
      | zero => exact .apply rfl (.no rfl) (.no rfl)
      | succ _ h => exact .apply rfl (.evolve rfl (.apply rfl (.no rfl) (.no rfl))) h
    refine ⟨fun x y => act (multiple r y) (act (multiple l x) (numeral c)),
      .apply rfl (represent r true) (.apply rfl (represent l false) constant), ?_⟩
    intro m n
    dsimp only
    rw [repeatValue,repeatValue,addition,addition,H]

end N.Naturals

#print axioms N.Naturals.literals
#print axioms N.Naturals.split
#print axioms N.Naturals.threeTests
#print axioms N.Naturals.plus
#print axioms N.Naturals.successorLaw
#print axioms N.Naturals.boundary
#print axioms N.Naturals.noProduct
#print axioms N.Naturals.classification

/-! ### Scaling a numeral by an open rule

A scale is characterized by its action on numerals. A product takes two
rules and a numeral. The same body accepts other unary rules, for which
the arithmetic interpretation needs separate evidence. -/
namespace N.Scale
open Category FTN Source

def Scales (k : Nat) (f : Category → Category) : Prop :=
  ∀ n, f (numeral n) = numeral (k * n)

theorem product {a b f g} (p : Scales a f) (q : Scales b g) :
    Scales (a*b) (rule_0_B f g) := by
  intro n
  change f (g (numeral n)) = _
  exact (congrArg f (q n)).trans ((p _).trans (congrArg numeral (Arithmetic.mulAssoc a b n).symm))

theorem increment {k f} (h : Scales k f) :
    Scales (k+1) (fun x => act x (f x)) := by
  intro n
  exact (congrArg (act (numeral n)) (h n)).trans
    ((addition _ _).trans (congrArg numeral (Nat.succ_mul k n).symm))

-- Two observations certify an arbitrary candidate scale over all naturals.
theorem test {f} (h : Definable f) (k : Nat) :
    Scales k f ↔ f (numeral 0) = numeral 0 ∧ f (numeral 1) = numeral k := by
  have line (n) : advance n construct = numeral n :=
    (duration n 0).trans (congrArg numeral (Nat.zero_add _))
  have witness (a : Nat) : ∃ g, Definable g ∧ Scales a g := by
    induction a with
    | zero =>
      exact ⟨fun _ => construct,.yes rfl,fun n => congrArg numeral (Nat.zero_mul n).symm⟩
    | succ a ih =>
      obtain ⟨g,hg,s⟩ := ih
      exact ⟨fun x => act x (g x),.apply rfl (.var ()) hg,increment s⟩
  refine ⟨fun e => ⟨e 0,(e 1).trans (congrArg numeral (Nat.mul_one _))⟩, ?_⟩
  rintro ⟨z,u⟩ n
  obtain ⟨g,hg,s⟩ := witness k
  have eq := (OpenRules.onOrbit h hg construct).mpr
    ⟨z.trans (s 0).symm,u.trans ((s 1).trans (congrArg numeral (Nat.mul_one _))).symm⟩ n
  exact (congrArg f (line n).symm).trans (eq.trans ((congrArg g (line n)).trans (s n)))

theorem examples :
    Scales 1 «rule_0_[1]» ∧ Scales 2 «rule_0_[2]» ∧ Scales 3 «rule_0_[3]» ∧
    Scales 6 «rule_0_[6]» ∧ Scales 7 «rule_0_[7]» ∧ m_scaleProbe = numeral 42 := by
  have one : Scales 1 «rule_0_[1]» := fun n => congrArg numeral (Nat.one_mul n).symm
  have two := increment one
  have three := increment two
  have six := product two three
  have seven := increment six
  exact ⟨one,two,three,six,seven,product seven six 1⟩

-- Follow an actual occurrence of the argument through an expanded
-- expression. Interactions can replicate ticks, but cannot erase one.
theorem actBound (a x) : ticks a + ticks x ≤ ticks (act a x) := by
  induction a generalizing x with
  | construct => exact Nat.le_of_eq (Nat.zero_add _)
  | refute => exact Nat.le_of_eq ((Nat.zero_add _).trans (ToN.Clock.dualCost _).symm)
  | pile _ h => exact h x
  | tick a h =>
    change (ticks a).succ + ticks x ≤ (ticks (act a x)).succ
    exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _)) (Nat.succ_le_succ (h x))
  | parallel a b p q =>
    change ticks a + ticks b + ticks x ≤ ticks (act a x) + ticks (act b x)
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _))
      (Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) (p x)) (q x))
  | sequence a b p q =>
    change ticks a + ticks b + ticks x ≤ ticks (act a (act b x))
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _))
      (Nat.le_trans (Nat.add_le_add_left (q x) _) (p _))

-- A path starts at the argument. At each binary node the other branch
-- can depend on the same input in any way.
inductive Path : (Category → Category) → Prop where
  | arg : Path (fun x => x)
  | up {f} : Path f → Path (fun x => pile (f x))
  | evolve {f} : Path f → Path (fun x => τ (f x))
  | pairL {f g : Category → Category} : Path f → Path (fun x => parallel (f x) (g x))
  | pairR {f g : Category → Category} : Path g → Path (fun x => parallel (f x) (g x))
  | seqL {f g : Category → Category} : Path f → Path (fun x => sequence (f x) (g x))
  | seqR {f g : Category → Category} : Path g → Path (fun x => sequence (f x) (g x))
  | applyL {f g : Category → Category} : Path f → Path (fun x => act (f x) (g x))
  | applyR {f g : Category → Category} : Path g → Path (fun x => act (f x) (g x))

theorem Path.bound {f} (h : Path f) (x) : ticks x ≤ ticks (f x) := by
  induction h with
  | arg => exact Nat.le_refl _
  | up _ h => exact h
  | evolve _ h => exact Nat.le_trans h (Nat.le_of_lt (grows _).strict)
  | pairL _ h | seqL _ h => exact Nat.le_trans h (Nat.le_add_right _ _)
  | pairR _ h | seqR _ h => exact Nat.le_trans h (Nat.le_add_left _ _)
  | applyL _ h => exact Nat.le_trans (Nat.le_trans h (Nat.le_add_right _ _)) (actBound _ _)
  | applyR _ h => exact Nat.le_trans (Nat.le_trans h (Nat.le_add_left _ _)) (actBound _ _)

theorem noZero {f} (h : Path f) : ¬ Scales 0 f := by
  intro s
  have w := h.bound (numeral 1)
  exact Nat.not_succ_le_zero 0 (Nat.le_trans w (Nat.le_of_eq (congrArg ticks (s 1))))

-- Every positive factor has an N expression in which the numeral is used.
-- The ambient relation Definable by itself also admits constant functions.
theorem available (k : Nat) :
    (∃ f, Definable f ∧ Path f ∧ Scales k f) ↔ 0 < k := by
  constructor
  · rintro ⟨f,_,h,s⟩
    cases k with
    | zero => exact (noZero h s).elim
    | succ k => exact Nat.zero_lt_succ _
  · intro pos
    cases k with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ k =>
      clear pos
      induction k with
      | zero =>
        exact ⟨fun x => x,.var (),.arg,fun n => congrArg numeral (Nat.one_mul n).symm⟩
      | succ k ih =>
        obtain ⟨f,d,_,s⟩ := ih
        exact ⟨fun x => act x (f x),.apply rfl (.var ()) d,.applyL .arg,increment s⟩
end N.Scale

#print axioms N.Scale.test
#print axioms N.Scale.product
#print axioms N.Scale.examples
#print axioms N.Scale.noZero
#print axioms N.Scale.available

/-! ### One natural probe when both inputs occur

Use a surviving path for each operand. The other argument is fixed
along the path. Without this condition even a constant two passes.
-/
namespace N.Naturals
open Category Source OpenRules FTN Scale

def Active (f : Category → Category → Category) :=
  ∀ x, Path (fun y => f y x) ∧ Path (f x)

variable {f : Category → Category → Category}

private theorem positiveRate {g : Category → Category} (path : Path g)
    (law : Affine (fun n => g (numeral n))) :
    ∃ l, 0 < l ∧ ∀ n, ticks (g (numeral n)) = ticks (g m_0) + n*l := by
  obtain ⟨l,h⟩ := slope law
  refine ⟨l,?_,h⟩
  cases l with
  | succ k => exact Nat.zero_lt_succ _
  | zero =>
    let k := ticks (g m_0)
    have p := path.bound (numeral (k+1))
    rw [count,h,Nat.mul_zero,Nat.add_zero] at p
    exact (Nat.lt_irrefl k p).elim

theorem activeCount (h : TwoInputs f) (used : Active f) :
    ∃ l r, 0 < l ∧ 0 < r ∧ ∀ m n, ticks (f (numeral m) (numeral n)) =
      ticks (f m_0 m_0) + m*l + n*r := by
  obtain ⟨left,right⟩ := axes h
  obtain ⟨l,hl,a⟩ := positiveRate (used m_0).1 left
  obtain ⟨r,hr,b⟩ := positiveRate (used m_0).2 right
  refine ⟨l,r,hl,hr,fun m n => ?_⟩
  have q := balance (grid h m n)
  rw [a,b] at q
  rw [Nat.add_comm,← Nat.add_assoc,Nat.add_right_comm (_ + m*l),Nat.add_comm _ (ticks (f m_0 m_0))] at q
  exact Arithmetic.addCancel q

-- A known joint numeral forces the other three corners to be numerals.
private theorem reflectShape {a b c d} (h : Corners a b c d) :
    ∀ k, d = numeral k →
    a = numeral (ticks a) ∧ b = numeral (ticks b) ∧ c = numeral (ticks c) := by
  induction h with
  | yes => exact fun _ _ => ⟨rfl,rfl,rfl⟩
  | fixed _ ih =>
    intro k e
    cases k with
    | zero => cases e
    | succ k =>
      obtain ⟨u,v,w⟩ := ih k (tick.inj e)
      exact ⟨congrArg tick u,congrArg tick v,congrArg tick w⟩
  | left _ ih =>
    intro k e
    cases k with
    | zero => cases e
    | succ k =>
      obtain ⟨u,v,w⟩ := ih k (tick.inj e)
      exact ⟨u,congrArg tick v,w⟩
  | right _ ih =>
    intro k e
    cases k with
    | zero => cases e
    | succ k =>
      obtain ⟨u,v,w⟩ := ih k (tick.inj e)
      exact ⟨u,v,congrArg tick w⟩
  | _ => intro k e; cases k <;> cases e

private theorem minimum {c l r : Nat} (hl : 0 < l) (hr : 0 < r)
    (eq : 2 = c + l + r) : c = 0 ∧ l = 1 ∧ r = 1 := by
  cases l with
  | zero => exact (Nat.lt_irrefl _ hl).elim
  | succ l =>
    cases r with
    | zero => exact (Nat.lt_irrefl _ hr).elim
    | succ r =>
      rw [Nat.add_succ,Nat.add_succ,Nat.succ_add] at eq
      have e := (Nat.succ.inj (Nat.succ.inj eq)).symm
      obtain ⟨p,t⟩ := Nat.add_eq_zero_iff.mp e
      obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp p
      exact ⟨u,congrArg Nat.succ v,congrArg Nat.succ t⟩

theorem oneProbe (h : TwoInputs f) (used : Active f) :
    (∀ m n, f (numeral m) (numeral n) = numeral (m+n)) ↔ f m_1 m_1 = m_2 := by
  refine ⟨fun p => p 1 1,fun eq => (threeTests h).mpr ?_⟩
  obtain ⟨l,r,hl,hr,w⟩ := activeCount h used
  have q := w 1 1
  change f (numeral 1) (numeral 1) = numeral 2 at eq
  rw [eq,count,Nat.one_mul,Nat.one_mul] at q
  obtain ⟨z,u,v⟩ := minimum hl hr q
  obtain ⟨a,b,c⟩ := reflectShape (grid h 1 1) 2 eq
  rw [z] at a
  rw [show m_0 = numeral 0 from rfl, w,z,u,Nat.one_mul,Nat.zero_mul] at b
  rw [show m_0 = numeral 0 from rfl, w,z,v,Nat.one_mul,Nat.zero_mul] at c
  exact ⟨a,b,c⟩

theorem activeClassification (g : Nat → Nat → Nat) :
    (∃ f, TwoInputs f ∧ Active f ∧ ∀ m n, f (numeral m) (numeral n) = numeral (g m n)) ↔
    ∃ c l r, 0 < l ∧ 0 < r ∧ ∀ m n, g m n = c + m*l + n*r := by
  constructor
  · rintro ⟨f,h,p,v⟩
    obtain ⟨l,r,hl,hr,w⟩ := activeCount h p
    refine ⟨ticks (f m_0 m_0),l,r,hl,hr,fun m n => ?_⟩
    have q := w m n
    rw [v,count] at q
    exact q
  · rintro ⟨c,l,r,hl,hr,H⟩
    have constant : Express Vocabulary.six.alphabet (fun _ : Bool → Category => numeral c) := by
      clear H
      induction c with
      | zero => exact .apply rfl (.no rfl) (.no rfl)
      | succ _ h => exact .apply rfl (.evolve rfl (.apply rfl (.no rfl) (.no rfl))) h
    have path (k : Nat) (hk : 0 < k) : Path (multiple k) := by
      cases k with
      | zero => exact (Nat.lt_irrefl _ hk).elim
      | succ k => exact .applyR (f := multiple k) .arg
    refine ⟨fun x y => act (multiple r y) (act (multiple l x) (numeral c)),
      .apply rfl (represent r true) (.apply rfl (represent l false) constant),?_,?_⟩
    · intro x
      exact ⟨.applyR (.applyL (path l hl)), .applyL (path r hr)⟩
    · intro m n
      dsimp only
      rw [repeatValue,repeatValue,addition,addition,H]

end N.Naturals
#print axioms N.Naturals.activeCount
#print axioms N.Naturals.oneProbe
#print axioms N.Naturals.activeClassification

namespace N.Naturals
open Category Source FTN Scale

theorem oneProbeForPlus :
    (∀ m n, «rule_0_+» (numeral m) (numeral n) = numeral (m+n)) ↔
    «rule_0_+» (numeral 1) (numeral 1) = numeral 2 :=
  oneProbe (.apply rfl (.var false) (.var true)) (fun _ => ⟨.applyL .arg,.applyR .arg⟩)

-- Both constant two and doubling the first input pass the probe if
-- the occurrence requirement is lifted. With both paths, zero probes
-- still cannot distinguish addition from adding an extra copy.
theorem tight :
    (∃ f, TwoInputs f ∧ f m_1 m_1 = m_2 ∧ f m_1 m_0 ≠ m_1) ∧
    (∃ f, TwoInputs f ∧ Active f ∧ f m_1 m_1 ≠ m_2) := by
  have duplicate : Express Vocabulary.six.alphabet
      (fun x : Bool → Category => act (x false) (x false)) :=
    .apply rfl (.var false) (.var false)
  exact ⟨⟨fun x _ => act x x,duplicate,rfl,fun h => Category.noConfusion (tick.inj h)⟩,
    ⟨fun x y => act (act x x) y,.apply rfl duplicate (.var true),
      fun _ => ⟨.applyL (.applyL .arg),.applyR .arg⟩,
      fun h => Category.noConfusion (tick.inj (tick.inj h))⟩⟩

end N.Naturals

#print axioms N.Naturals.oneProbeForPlus
#print axioms N.Naturals.tight

/-! ### Three observations on two independent clocks

The complete output tree is determined on a pair of forward orbits.
The origin may itself contain ticks, so we first peel common ticks,
then those contributed by either axis alone.
-/
namespace N.Naturals
open Category Source OpenRules FTN

namespace Corners
variable {a b c d e : Category}

private theorem swap (h : Corners a b c d) : Corners a c b d := by
  induction h with
  | yes => exact .yes
  | no => exact .no
  | up _ f => exact .up f
  | fixed _ f => exact .fixed f
  | left _ f => exact .right f
  | right _ f => exact .left f
  | pair _ _ f g => exact .pair f g
  | chain _ _ f g => exact .chain f g

private theorem stripBase (h : Corners a b c d) :
    ∀ u, a = tick u → ∃ v w z, b = tick v ∧ c = tick w ∧ d = tick z ∧ Corners u v w z := by
  induction h with
  | fixed h =>
    intro u p
    cases p
    exact ⟨_,_,_,rfl,rfl,rfl,h⟩
  | left _ ih =>
    intro u p
    obtain ⟨_,_,_,rfl,rfl,rfl,q⟩ := ih u p
    exact ⟨_,_,_,rfl,rfl,rfl,.left q⟩
  | right _ ih =>
    intro u p
    obtain ⟨_,_,_,rfl,rfl,rfl,q⟩ := ih u p
    exact ⟨_,_,_,rfl,rfl,rfl,.right q⟩
  | _ => intro u p; cases p

private theorem stripAxis (h : Corners a b c d) (bare : ∀ u, a ≠ tick u) :
    ∀ v, b = tick v → ∃ z, d = tick z ∧ Corners a v c z := by
  induction h with
  | fixed _ => exact False.elim (bare _ rfl)
  | left h => intro v p; cases p; exact ⟨_,rfl,h⟩
  | right _ ih =>
    intro v p
    obtain ⟨_,rfl,q⟩ := ih bare v p
    exact ⟨_,rfl,.right q⟩
  | _ => intro v p; cases p

private theorem unique (h : Corners a b c d) (k : Corners a b c e) : d = e := by
  induction d generalizing a b c e with
  | construct | refute => cases h; cases k; rfl
  | pile _ ih => cases h; cases k; exact congrArg pile (ih ‹_› ‹_›)
  | parallel _ _ l r => cases h; cases k; exact N.paired parallel (l ‹_› ‹_›) (r ‹_› ‹_›)
  | sequence _ _ l r => cases h; cases k; exact N.paired sequence (l ‹_› ‹_›) (r ‹_› ‹_›)
  | tick d ih =>
    have form : (∃ u, a = tick u) ∨ (∀ u, a ≠ tick u) := by
      cases a with
      | tick x => exact .inl ⟨x,rfl⟩
      | _ => exact .inr (fun _ h => Category.noConfusion h)
    rcases form with p | bare
    · obtain ⟨u,rfl⟩ := p
      obtain ⟨_,_,_,rfl,rfl,t,h'⟩ := h.stripBase u rfl
      obtain ⟨_,_,_,i,j,rfl,k'⟩ := k.stripBase u rfl
      cases t; cases i; cases j
      exact congrArg tick (ih h' k')
    cases h with
    | fixed _ => exact False.elim (bare _ rfl)
    | left h =>
      obtain ⟨_,rfl,q⟩ := k.stripAxis bare _ rfl
      exact congrArg tick (ih h q)
    | right h =>
      obtain ⟨_,rfl,q⟩ := k.swap.stripAxis bare _ rfl
      exact congrArg tick (ih h q.swap)

private theorem firstAxis {n} (h : Frame n a b c) : Corners a c a c := by
  induction h with
  | yes => exact .yes
  | no => exact .no
  | up _ f => exact .up f
  | fixed _ f => exact .fixed f
  | @growing a _ c _ f =>
    suffices ∀ k, Corners a (wrap k c) a (wrap k c) from this n
    intro k
    induction k with
    | zero => exact f
    | succ _ ih => exact .left ih
  | pair _ _ f g => exact .pair f g
  | chain _ _ f g => exact .chain f g

end Corners

end N.Naturals

/-! ### Independent clocks, arbitrary arity

Every finite expression only reads finitely many coordinates. Compare
two expressions at the origin and after advancing each input once in
isolation. Those tests decide equality on the whole forward grid.
-/
namespace N.OpenRules
open N.Naturals

variable {ι : Type} {u v : Alphabet} {f g : (ι → Category) → Category}

private theorem reads (h : Express u f) :
    ∃ s : List ι, ∀ x y : ι → Category, (∀ i ∈ s, x i = y i) → f x = f y := by
  induction h with
  | var i => exact ⟨[i],fun _ _ p => p i (.head _)⟩
  | yes _ | no _ => exact ⟨[],fun _ _ _ => rfl⟩
  | up _ _ ih | next _ _ ih | flip _ _ ih | evolve _ _ ih =>
    obtain ⟨s,r⟩ := ih
    refine ⟨s, fun x y p => ?_⟩
    dsimp only
    rw [r x y p]
  | both _ _ _ l r | chain _ _ _ l r | apply _ _ _ l r =>
    obtain ⟨s,a⟩ := l
    obtain ⟨t,b⟩ := r
    refine ⟨s ++ t, fun x y p => ?_⟩
    dsimp only
    rw [a x y (fun i h => p i (List.mem_append_left t h)),
        b x y (fun i h => p i (List.mem_append_right s h))]

variable [DecidableEq ι]

-- Decide list membership directly to keep the proof axiom-free.
private def occurs (i : ι) : (s : List ι) → Decidable (i ∈ s)
  | [] => isFalse (fun h => nomatch h)
  | j :: s => by
    by_cases e : i = j
    · cases e; exact isTrue (.head _)
    cases occurs i s with
    | isTrue h => exact isTrue (.tail _ h)
    | isFalse h =>
      apply isFalse
      intro p
      cases p with
      | head => exact e rfl
      | tail _ q => exact h q

def oneAxis (i : ι) (k : Nat) (j : ι) : Nat := if j = i then k else 0

theorem independentClocks (hf : Express u f) (hg : Express v g) (x : ι → Category) :
    (∀ k : ι → Nat, f (fun i => advance (k i) (x i)) = g (fun i => advance (k i) (x i))) ↔
      f x = g x ∧ ∀ i, f (fun j => advance (oneAxis i 1 j) (x j)) =
                         g (fun j => advance (oneAxis i 1 j) (x j)) := by
  refine ⟨fun h => ⟨h (fun _ => 0),fun i => h (oneAxis i 1)⟩, ?_⟩
  rintro ⟨z,p⟩
  let run (k : ι → Nat) := fun j => advance (k j) (x j)
  have axis (i : ι) (n : Nat) : f (run (oneAxis i n)) = g (run (oneAxis i n)) := by
    have steps : ∀ j, Frame n (x j) (run (oneAxis i 1) j) (run (oneAxis i n) j) := by
      intro j
      unfold run oneAxis
      by_cases e : j = i
      · rw [ite_eq_left e, ite_eq_left e]; exact Frame.clock n _
      · rw [ite_eq_right e, ite_eq_right e]; exact .frozen _
    have a := Frame.through hf steps
    have pi : f (run (oneAxis i 1)) = g (run (oneAxis i 1)) := p i
    rw [z,pi] at a
    exact a.unique (Frame.through hg steps)
  obtain ⟨s,a⟩ := reads hf
  obtain ⟨t,b⟩ := reads hg
  have finite (l : List ι) (k : ι → Nat) (outside : ∀ j, j ∉ l → k j = 0) :
      f (run k) = g (run k) := by
    induction l generalizing k with
    | nil =>
      have same (j) : run k j = x j := by
        unfold run
        rw [outside j (fun h => nomatch h)]
        rfl
      exact (a _ _ (fun i _ => same i)).trans ((z).trans (b _ _ (fun i _ => same i)).symm)
    | cons i l ih =>
      let rest (j) := if j = i then 0 else k j
      have prior := ih rest (by
        intro j absent
        unfold rest
        split
        · rfl
        · apply outside
          intro mem
          cases mem with
          | head => contradiction
          | tail _ h => exact absent h)
      have square : ∀ j, Corners (x j) (run (oneAxis i (k i)) j) (run rest j) (run k j) := by
        intro j
        unfold run rest oneAxis
        by_cases e : j = i
        · subst j
          rw [ite_eq_left rfl,ite_eq_left rfl]
          exact Corners.firstAxis (Frame.clock (k i) (x i))
        · rw [ite_eq_right e,ite_eq_right e]
          exact (Corners.firstAxis (Frame.clock (k j) (x j))).swap
      have h := Corners.through hf square
      rw [z,axis i (k i),prior] at h
      exact h.unique (Corners.through hg square)
  intro k
  letI : ∀ i, Decidable (i ∈ s ++ t) := fun i => occurs i (s ++ t)
  let limited (i) := if i ∈ s ++ t then k i else 0
  have same (i) (h : i ∈ s ++ t) : run k i = run limited i := by
    unfold run limited
    rw [ite_eq_left h]
  have link := finite (s ++ t) limited (fun i h => ite_eq_right h)
  exact (a _ _ (fun i h => same i (List.mem_append_left t h))).trans
    (link.trans (b _ _ (fun i h => same i (List.mem_append_right s h))).symm)

end N.OpenRules

#print axioms N.OpenRules.independentClocks

namespace N.Naturals
open Category Source OpenRules FTN
variable {f g : Category → Category → Category}

theorem twoOrbits (hf : TwoInputs f) (hg : TwoInputs g) (x y : Category) :
    (∀ m n, f (advance m x) (advance n y) = g (advance m x) (advance n y)) ↔
      f x y = g x y ∧ f (τ x) y = g (τ x) y ∧ f x (τ y) = g x (τ y) := by
  refine ⟨fun h => ⟨h 0 0,h 1 0,h 0 1⟩, ?_⟩
  rintro ⟨z,l,r⟩ m n
  let origin : Bool → Category := fun i => if i then y else x
  exact (independentClocks hf hg origin).mpr
    ⟨z,fun i => by cases i; exact l; exact r⟩ (fun i => if i then n else m)

theorem threeObservations (hf : TwoInputs f) (hg : TwoInputs g) :
    (∀ m n, f (numeral m) (numeral n) = g (numeral m) (numeral n)) ↔
      f m_0 m_0 = g m_0 m_0 ∧ f m_1 m_0 = g m_1 m_0 ∧ f m_0 m_1 = g m_0 m_1 := by
  refine ⟨fun h => ⟨h 0 0,h 1 0,h 0 1⟩, ?_⟩
  intro h m n
  have p := (twoOrbits hf hg (numeral 0) (numeral 0)).mpr h m n
  rw [duration,duration,Nat.zero_add,Nat.zero_add] at p
  exact p

end N.Naturals

#print axioms N.Naturals.twoOrbits
#print axioms N.Naturals.threeObservations

namespace N.Naturals
open FTN

-- Separate the positive and negative terms of the line through two
-- probes. Adding m+n to both sides makes both inputs active.
private def plane (k l r m n : Nat) := k + m*l.succ + n*r.succ

private theorem rearrange (k l r m n : Nat) :
    plane k l r m n = k + m*l + n*r + (m+n) := by
  rw [plane,Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc,
    Nat.add_right_comm (k+m*l),Nat.add_assoc]

private theorem throughBoth (a b c d : Nat) :
    ∃ k l r s t u, (l ≠ t ∨ r ≠ u) ∧
      plane k l r a b = plane s t u a b ∧ plane k l r c d = plane s t u c d := by
  by_cases e : a = c
  · subst c
    refine ⟨a,0,0,0,1,0,.inl (by decide),?_,?_⟩ <;>
      rw [rearrange,rearrange,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero]
  refine ⟨c*b,d,a,a*d,b,c,.inr e,?_,?_⟩
  · rw [rearrange,rearrange,Nat.mul_comm b a,Nat.mul_comm b c,
      Nat.add_comm (c*b) (a*d),Nat.add_right_comm (a*d)]
  · rw [rearrange,rearrange,Nat.mul_comm d a,Nat.mul_comm d c,
      Nat.add_comm (c*b+c*d) (a*d),Nat.add_assoc (a*d) (c*b) (c*d)]

theorem twoInsufficient (a b c d : Nat) :
    ∃ f g, TwoInputs f ∧ Active f ∧ TwoInputs g ∧ Active g ∧
      (∀ m n, ∃ p q, f (numeral m) (numeral n) = numeral p ∧
                       g (numeral m) (numeral n) = numeral q) ∧
      f (numeral a) (numeral b) = g (numeral a) (numeral b) ∧
      f (numeral c) (numeral d) = g (numeral c) (numeral d) ∧
      ∃ m n, f (numeral m) (numeral n) ≠ g (numeral m) (numeral n) := by
  obtain ⟨k,l,r,s,t,u,h,p,q⟩ := throughBoth a b c d
  have build (i j h : Nat) := (activeClassification (plane i j h)).mpr
    ⟨i,j.succ,h.succ,Nat.zero_lt_succ _,Nat.zero_lt_succ _,fun _ _ => rfl⟩
  obtain ⟨f,hf,af,F⟩ := build k l r
  obtain ⟨g,hg,ag,G⟩ := build s t u
  refine ⟨f,g,hf,af,hg,ag,fun m n => ⟨_,_,F m n,G m n⟩,
    by rw [F,G,p],by rw [F,G,q],?_⟩
  have detect (m n : Nat) (e : f (numeral m) (numeral n) = g (numeral m) (numeral n)) :
      plane k l r m n = plane s t u m n := by
    rw [F,G] at e
    exact (readNumeral _).symm.trans ((congrArg height e).trans (readNumeral _))
  by_cases eq : k = s
  · subst s
    rcases h with h | h
    · refine ⟨1,0,fun E => h ?_⟩
      have same := detect _ _ E
      rw [plane,plane,Nat.one_mul,Nat.one_mul,Nat.zero_mul,Nat.zero_mul] at same
      exact Nat.succ.inj (Arithmetic.addCancel same)
    · refine ⟨0,1,fun E => h ?_⟩
      have same := detect _ _ E
      rw [plane,plane,Nat.one_mul,Nat.one_mul,Nat.zero_mul,Nat.zero_mul] at same
      exact Nat.succ.inj (Arithmetic.addCancel same)
  refine ⟨0,0,fun E => eq ?_⟩
  have same := detect _ _ E
  rw [plane,plane,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul] at same
  exact same

end N.Naturals
#print axioms N.Naturals.twoInsufficient

/-! ### Two readings of the very same observation in `N.Source`

One reading changes the two inputs independently. The other moves the
clock from one side of an inner rule to the other, then applies the
same outer observer. A successful comparison after execution can hide
a difference in the stored sequence.
-/
namespace N.Observation
open Category Source OpenRules Naturals FTN

theorem binary {f g} (hf : TwoInputs f) (hg : TwoInputs g) (x y : Category) :
    rule_1_observe f x y = rule_1_observe g x y ↔
      ∀ m n, f (advance m x) (advance n y) = g (advance m x) (advance n y) := by
  refine Iff.trans ?_ (twoOrbits hf hg x y).symm
  unfold rule_1_observe
  exact ⟨fun h => ⟨(parallel.inj h).1, parallel.inj (parallel.inj h).2⟩,
    fun ⟨a,b,c⟩ => N.paired parallel a (N.paired parallel b c)⟩

def agrees (t : Category) := ∃ a b, t = parallel a (parallel b b)

private theorem pair {a b c} : agrees (parallel a (parallel b c)) ↔ b = c := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨l,r⟩ := parallel.inj (parallel.inj h).2
    exact l.trans r.symm
  · intro h
    exact ⟨a,c,N.paired parallel rfl (N.paired parallel h rfl)⟩

theorem unary {k f} (hk : Definable k) (hf : Definable f) (x : Category) :
    agrees (rule_0_observe k f x) ↔
      ∀ n, k (advance n (f x)) = k (f (advance n x)) := by
  have map {s : Nat → Category} (h : Affine s) : Affine (fun i => k (s i)) :=
    closure hk (fun _ => s) (fun _ => h)
  have a : Affine (fun i => advance i (f x)) := fun i => Frame.clock i _
  have b : Affine (fun i => f (advance i x)) :=
    closure hf (fun _ i => advance i x) (fun _ i => Frame.clock i x)
  unfold rule_0_observe
  exact pair.trans (Iff.trans ⟨fun p => ⟨rfl,p⟩, fun p => p.2⟩ (twoFrames (map a) (map b)).symm)

theorem order :
    m_naturalOrder = m_naturalReverse ∧
    (∀ m n, act (numeral m) (numeral n) = rule_0_reverseAct (numeral m) (numeral n)) ∧
    m_liftOrder = parallel m_lift (parallel m_evolveLift m_evolveLift) ∧
    m_liftReverse = parallel m_lift (parallel m_evolveLift m_tickLift) ∧
    m_liftOrder ≠ m_liftReverse := by
  refine ⟨rfl,?_,rfl,rfl,fun h => Category.noConfusion (parallel.inj (parallel.inj h).2).2⟩
  exact (threeObservations (f := act) (g := rule_0_reverseAct)
    (.apply rfl (.var false) (.var true)) (.apply rfl (.var true) (.var false))).mpr
      ⟨rfl,rfl,rfl⟩

theorem paces :
    m_paceOne = parallel m_1 (parallel m_2 m_2) ∧
    m_paceTwo = parallel m_0 (parallel m_1 m_2) ∧
    agrees m_paceOne ∧ ¬ agrees m_paceTwo :=
  ⟨rfl,rfl,⟨_,_,rfl⟩,fun h => Category.noConfusion (tick.inj (pair.mp h))⟩

theorem execution :
    m_beforeRun = parallel (sequence m_0 m_0)
      (parallel (sequence m_1 m_1) (sequence m_2 m_0)) ∧
    m_afterRun = parallel m_0 (parallel m_2 m_2) ∧
    ¬ agrees m_beforeRun ∧ agrees m_afterRun :=
  ⟨rfl,rfl,fun h => Category.noConfusion (sequence.inj (pair.mp h)).2,⟨_,_,rfl⟩⟩

-- Once the two placements differ, no choice of argument or future
-- common waiting time can recover that distinction by execution.
theorem hidden (n : Nat) :
    let a := advance (n+1) (rule_0_storedScale m_0)
    let b := rule_0_storedScale (advance (n+1) m_0)
    a ≠ b ∧ ∀ k, sameAction (advance k a) (advance k b) := by
  have run : Definable rule_0_run := .apply rfl (.var ()) (.yes rfl)
  have later : Definable (fun x => rule_0_run (τ x)) :=
    .apply rfl (.evolve rfl (.var ())) (.yes rfl)
  have store : Definable rule_0_storedScale :=
    .chain rfl (.apply rfl (.var ()) (.var ())) (.yes rfl)
  refine ⟨?_,(futureAction _ _).mpr ⟨(unary run store m_0).mp execution.2.2.2 (n+1),
    (unary later store m_0).mp ⟨_,_,rfl⟩ (n+1)⟩⟩
  intro eq
  unfold rule_0_storedScale at eq
  rw [overSequence] at eq
  exact noReturn m_I 0 n (sequence.inj eq).2

end N.Observation
#print axioms N.Observation.binary
#print axioms N.Observation.unary
#print axioms N.Observation.order
#print axioms N.Observation.paces
#print axioms N.Observation.execution
#print axioms N.Observation.hidden

/-! ### The S combinator in `N.Source`

Pairing x with g x preserves and reflects realizability by one fixed
left action. Compare this with againstSeparation for interaction. -/
namespace N.OpenRules
open Category Source

theorem pairedAction (g : Category → Category) :
    (∃ r, ∀ x, act r x = rule_0_S parallel g x) ↔
    (∃ a, ∀ x, act a x = g x) := by
  constructor
  · intro h
    obtain ⟨p, k⟩ := (nativeActions (rule_0_S parallel g)).mp h
    exact (nativeActions g).mpr ⟨p.2, fun x b => (parallel.inj (k x b)).2⟩
  · rintro ⟨a, h⟩
    exact ⟨parallel m_I a, fun x => congrArg (parallel x) (h x)⟩

-- Check the two independent bit literals against their action on any tree.
theorem bitPairs (x : Category) :
    act «m_00₂» x = rule_0_W parallel x ∧
    act «m_01₂» x = rule_0_S parallel «rule_0_¬» x := ⟨rfl, rfl⟩

end N.OpenRules
#print axioms N.OpenRules.pairedAction
#print axioms N.OpenRules.bitPairs

/-! ### Equations for the elementary constructions

Compare the definitions with independent equations on arbitrary trees.
The order of execution alone cannot identify the stored sequence. -/
namespace N.Source
open Category

theorem combinators (x : Category) (f g : Category → Category)
    (h : Category → Category → Category) :
    act m_I x = x ∧ «rule_0_¬» x = dual x ∧ «rule_0_·» f x = f x ∧
    rule_0_B f g x = f (g x) ∧ rule_0_W h x = h x x ∧
    rule_0_M x = act x x ∧ rule_0_S h g x = h x (g x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Build the reference tree in execution order, independently of the
-- arity-specific N mints. Distinct variables expose any permutation.
private def inOrder (a : Category) (rest : List Category) :=
  rest.foldl (fun acc x => sequence x acc) a

theorem sequences (a b c d e f g h : Category) :
    «rule_0_≫» a b = inOrder a [b] ∧
    «rule_0_≫₃» a b c = inOrder a [b,c] ∧
    «rule_0_≫₄» a b c d = inOrder a [b,c,d] ∧
    «rule_0_≫₅» a b c d e = inOrder a [b,c,d,e] ∧
    «rule_0_≫₆» a b c d e f = inOrder a [b,c,d,e,f] ∧
    «rule_0_≫₇» a b c d e f g = inOrder a [b,c,d,e,f,g] ∧
    «rule_0_≫₈» a b c d e f g h = inOrder a [b,c,d,e,f,g,h] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Extract the low 2^depth bits of a natural number, most significant first.
-- Index by the numeral's spelling, independently of the construction order.
private def bitTree : Nat → Nat → Category
  | 0, n => if n % 2 = 0 then construct else refute
  | d+1, n => parallel (bitTree d (n / 2^(2^d))) (bitTree d n)

open Lean Elab Command in
run_cmd
  let digits := "0123456789ABCDEF".toList.toArray
  for d in [:4] do
    let base := if d < 2 then 2 else 16
    for n in [:2^(2^d)] do
      let high := if d % 2 == 0 then "" else toString digits[n / base]!
      let suffix := if base == 2 then "₂" else "₁₆"
      let name := mkIdent (Name.mkSimple ("m_" ++ high ++ toString digits[n % base]! ++ suffix))
      let depth := Syntax.mkNumLit (toString d)
      let value := Syntax.mkNumLit (toString n)
      elabCommand (← `(example : $name = bitTree $depth $value := rfl))

end N.Source
#print axioms N.Source.combinators
#print axioms N.Source.sequences

/-! ### Which parts of a construction survive a change of input?

A source operation can occur at a vertex of a recipe even when its name
disappears from the result. Ask whether the kind of the outermost node
is independent of the arguments. This question needs no spatial reading.
-/
namespace N.Construction
open Category Vocabulary OpenRules FTN

def fixedHead (s : Symbol) :=
  ∀ a b x y, (unpack (s.run a b)).symbol = (unpack (s.run x y)).symbol

theorem constructors (s : Symbol) (allowed : six.alphabet s = true) :
    fixedHead s ↔ s = .form .refute ∨ s = .form .pile ∨
      s = .form .parallel ∨ s = .form .sequence := by
  constructor
  · intro f
    have e := f construct construct (pile construct) construct
    cases s with
    | form k =>
      cases k with
      | refute => exact .inl rfl
      | pile => exact .inr (.inl rfl)
      | parallel => exact .inr (.inr (.inl rfl))
      | sequence => exact .inr (.inr (.inr rfl))
      | _ => cases allowed
    | polarity => cases allowed
    | evolution | superposition => cases e
  · rintro (rfl|rfl|rfl|rfl) <;> exact fun _ _ _ _ => rfl

-- Work after resolution, with one vertex per primitive application.
-- References can share a vertex. Equal values need not have shared a recipe.
def inputs : Application → List Category
  | .yes | .no => []
  | .up a | .next a | .flip a | .evolve a => [a]
  | .both a b | .chain a b | .apply a b => [a,b]

-- Every vertex reachable from the chosen output lies on a dependency
-- path from that output to an occurrence of ⊥. Open parameters can add
-- other endpoints, so the theorem concerns closed instances.
theorem endpoints {Key : Type} (deps : Key → List Key) (root : Key)
    (op : Key → Application) (level : Key → Nat)
    (valid : ∀ i, Scope.Needed deps (· = root) i →
      six.alphabet (op i).symbol = true ∧
      (deps i).map (fun j => (op j).result) = inputs (op i) ∧
      ∀ j ∈ deps i, level j < level i)
    (k) (used : Scope.Needed deps (· = root) k) :
    ∃ leaf, Scope.Needed deps (· = k) leaf ∧ op leaf = .no := by
  suffices ∀ n i, level i < n → Scope.Needed deps (· = root) i →
      Scope.Needed deps (· = k) i →
      ∃ leaf, Scope.Needed deps (· = k) leaf ∧ op leaf = .no from
    this _ k (Nat.lt_succ_self _) used (.root rfl)
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro i lt h p
    obtain ⟨allowed,args,earlier⟩ := valid i h
    cases e : deps i with
    | nil =>
      rw [e] at args
      refine ⟨i,p,?_⟩
      generalize op i = a at allowed args ⊢
      cases a <;> first | rfl | exact Bool.noConfusion allowed | cases args
    | cons j js =>
      have q : j ∈ deps i := e.symm ▸ (List.Mem.head js)
      exact ih j (Nat.lt_of_lt_of_le (earlier j q) (Nat.le_of_lt_succ lt))
        (.uses h q) (.uses p q)

-- Every leaf supplies a tick. Every unary node survives execution.
-- Omitting the binary nodes gives a lower bound even when sequences run.
private def required : Category → Nat
  | construct | refute => 1
  | pile x | tick x => required x + 1
  | parallel x y | sequence x y => required x + required y

private theorem tree (x) : edges x + 2 ≤ 2 * required x := by
  induction x with
  | construct | refute => exact Nat.le_refl _
  | pile a h | tick a h =>
    rw [edges,required,Nat.mul_succ]
    exact Nat.le.step (Nat.succ_le_succ h)
  | parallel a b h k | sequence a b h k =>
    rw [edges,required,Nat.mul_add,Nat.add_assoc (edges a + edges b),
      Nat.add_add_add_comm]
    exact Nat.add_le_add h k

private theorem survives (x y) : required x + edges y ≤ edges (act (τ x) y) := by
  induction x generalizing y with
  | construct => rw [required, Nat.add_comm]; exact Nat.le_refl _
  | refute =>
    change 1 + edges y ≤ edges (dual y) + 1
    rw [edgesDual,Nat.add_comm]; exact Nat.le_refl _
  | pile a h | tick a h =>
    rw [required,Nat.succ_add]
    exact Nat.succ_le_succ (h y)
  | parallel a b h k =>
    rw [required,Nat.add_right_comm]
    exact Nat.le.step (Nat.le.step (Nat.add_le_add (h y) (Nat.le_trans
      (Nat.le_add_right _ _) (k y))))
  | sequence a b h k =>
    rw [required,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (k y) _) (h _)

-- Count edges in the expanded output after advancing and running on I.
-- This ignores how the source shared copies and assigns no physical units.
def budget (x) := edges (act (τ x) construct)

theorem bound (x) : edges x + 2 ≤ 2 * budget x :=
  Nat.le_trans (tree x) (Nat.mul_le_mul_left 2 (survives x construct))

-- A sequence of k+1 identities realizes the bound at every positive budget.
def series : Nat → Category
  | 0 => construct
  | k+1 => sequence construct (series k)

private theorem start (t) : advance t construct = numeral t :=
  (duration t 0).trans (congrArg numeral (Nat.zero_add t))

theorem seriesOutput (k t) :
    act (advance t (series k)) construct = numeral ((k+1)*t) := by
  induction k with
  | zero =>
    rw [series,start,Nat.one_mul]
    exact (addition t 0).trans (congrArg numeral (Nat.zero_add t))
  | succ k h =>
    have q : advance t (series (k+1)) =
        sequence (advance t construct) (advance t (series k)) :=
      (advancesBranches () t).2 (fun _ => construct) (fun _ => series k)
    rw [q,act,h,start,addition,Nat.succ_mul (k+1)]

theorem sharp (k) :
    sameAction (series k) construct ∧ budget (series k) = k+1 ∧
    edges (series k) + 2 = 2 * (k+1) := by
  refine ⟨(oneObservation _ _).mpr (seriesOutput k 0),?_,?_⟩
  · have e (n) : edges (numeral n) = n := by
      induction n with
      | zero => rfl
      | succ _ h => exact congrArg Nat.succ h
    change edges (act (advance 1 (series k)) construct) = k+1
    rw [seriesOutput,e,Nat.mul_one]
  · induction k with
    | zero => rfl
    | succ k h => rw [series,edges,edges,Nat.zero_add,h,Nat.mul_succ 2 (k+1)]

-- Equal action at a given instant can be tested on the positive leaf.
-- Two different stored roots can agree at any single prescribed time.
theorem encounter (d t : Nat) :
    sameAction (advance t (series 1)) (advance t (numeral d)) ↔ t = d := by
  refine (oneObservation _ _).trans ?_
  rw [seriesOutput,duration]
  change numeral (2*t) = act (numeral (d+t)) (numeral 0) ↔ _
  rw [addition,Nat.zero_add,Nat.two_mul]
  constructor
  · intro h
    have p := congrArg height h
    rw [readNumeral,readNumeral] at p
    exact Arithmetic.addCancel (p.trans (Nat.add_comm d t))
  · rintro rfl; rfl

open Source in
theorem sample :
    m_meeting = parallel (parallel m_0 (parallel m_2 m_4))
                         (parallel m_1 (parallel m_2 m_3)) ∧
    ∀ t, sameAction (advance t m_storedIdentity) (advance t m_oneStep) ↔ t = 1 :=
  ⟨rfl, encounter 1⟩

/-! ### Can two actions agree twice and then diverge?

In a fixed expression on one clock, every branch has a fixed shape
after ticks are erased. Record both the shape and the number of ticks
along each path. Each reading changes at a constant rate, which may
depend on the path. This strengthens the earlier test at times 0 and 1.
-/
-- Read the branch indicated by a path. The first five values distinguish
-- unticked heads. Ticks encountered along the way contribute five each.
private def mark : Category → List Bool → Nat
  | construct, _ => 0
  | refute, _ => 1
  | pile _, [] => 2
  | parallel _ _, [] => 3
  | sequence _ _, [] => 4
  | pile a, _ :: p => mark a p
  | parallel a _, false :: p | sequence a _, false :: p => mark a p
  | parallel _ b, true :: p | sequence _ b, true :: p => mark b p
  | tick a, p => mark a p + 5

private theorem separate (a b) (h : ∀ p, mark a p = mark b p) : a = b := by
  induction a generalizing b with
  | tick a ih =>
    have e := h []
    cases b <;> try (repeat replace e := Nat.succ.inj e); exact Nat.noConfusion e
    exact congrArg tick (ih _ (fun p =>
      Arithmetic.addCancel ((Nat.add_comm 5 _).trans ((h p).trans (Nat.add_comm _ 5)))))
  | _ =>
    have e := h []
    cases b <;> try (repeat replace e := Nat.succ.inj e); exact Nat.noConfusion e
    all_goals first
      | rfl
      | exact congrArg pile (by apply_assumption; exact fun p => h (false :: p))
      | exact paired parallel (by apply_assumption; exact fun p => h (false :: p))
          (by apply_assumption; exact fun p => h (true :: p))
      | exact paired sequence (by apply_assumption; exact fun p => h (false :: p))
          (by apply_assumption; exact fun p => h (true :: p))

private theorem linear {t a b c} (h : Frame t a b c) (p) :
    ∃ r, mark b p = mark a p + r ∧ mark c p = mark a p + t*r := by
  have wraps (x p) : mark (wrap t x) p = mark x p + t*5 := by
    clear h
    induction t with
    | zero => rw [Nat.zero_mul]; rfl
    | succ t ih => rw [wrap,mark,ih,Nat.succ_mul,Nat.add_assoc]
  induction h generalizing p with
  | yes | no => exact ⟨0,rfl,rfl⟩
  | up _ h =>
    cases p with
    | nil => exact ⟨0,rfl,rfl⟩
    | cons _ p => exact h p
  | fixed _ h =>
    obtain ⟨r,l,u⟩ := h p
    refine ⟨r,?_,?_⟩
    · rw [mark,mark,l,Nat.add_right_comm]
    · rw [mark,mark,u,Nat.add_right_comm]
  | growing _ h =>
    obtain ⟨r,l,u⟩ := h p
    refine ⟨r+5,?_,?_⟩
    · rw [mark,l,Nat.add_assoc]
    · rw [wraps,u,Nat.mul_add,Nat.add_assoc]
  | pair _ _ h k | chain _ _ h k =>
    cases p with
    | nil => exact ⟨0,rfl,rfl⟩
    | cons bit p => cases bit; exact h p; exact k p

private theorem markRate {f} (hf : Affine f) (p) :
    ∃ r, ∀ t, mark (f t) p = mark (f 0) p + t*r := by
  obtain ⟨r,h,_⟩ := linear (hf 1) p
  refine ⟨r,fun t => ?_⟩
  obtain ⟨s,g,k⟩ := linear (hf t) p
  exact (Arithmetic.addCancel (g.symm.trans h)) ▸ k

-- An exact coincidence at two different instants implies agreement at
-- every instant, including before either observation.
theorem twoMeetings {f g} (hf : Affine f) (hg : Affine g)
    {m n} (lt : m < n) (first : f m = g m) (last : f n = g n) (t) :
    f t = g t := by
  obtain ⟨d,rfl⟩ := Nat.le.dest lt
  apply separate
  intro p
  obtain ⟨r,a⟩ := markRate hf p
  obtain ⟨s,b⟩ := markRate hg p
  have h := (a m).symm.trans ((congrArg (fun x => mark x p) first).trans (b m))
  have k := (a _).symm.trans ((congrArg (fun x => mark x p) last).trans (b _))
  rw [Nat.add_assoc m 1 d, Nat.add_comm 1 d,
    Arithmetic.addMul m _ r, Arithmetic.addMul m _ s, ← Nat.add_assoc, ← Nat.add_assoc _ (m*s), h] at k
  have same := Arithmetic.mulCancel (Nat.zero_lt_succ d) (Arithmetic.addCancel k)
  rw [same] at h
  have start := Arithmetic.addCancel ((Nat.add_comm (m*s) _).trans (h.trans (Nat.add_comm _ _)))
  rw [a,b,start,same]

theorem repeatedAction (x y : Category) {m n} (lt : m < n)
    (first : sameAction (advance m x) (advance m y))
    (last : sameAction (advance n x) (advance n y)) (t) :
    sameAction (advance t x) (advance t y) := by
  have law (z) : Affine (fun k => act (advance k z) construct) :=
    fun k => (Frame.clock k z).interact (.frozen _)
  exact (oneObservation _ _).mpr
    (twoMeetings (law x) (law y) lt (first construct) (last construct) t)

-- Counting each argument once in both operations is too strong.
-- Acting with ∥ I I sends two copies of the input to the output.
theorem additiveCollapse (cost : Category → Nat)
    (fork : ∀ a b, cost (parallel a b) = cost a + cost b)
    (apply : ∀ a b, cost (act a b) = cost a + cost b) (x) : cost x = 0 := by
  have empty : cost construct = 0 :=
    Arithmetic.addCancel ((apply construct construct).symm.trans (Nat.add_zero _).symm)
  have e := apply Source.m_copy x
  change cost (parallel x x) = cost (parallel construct construct) + cost x at e
  rw [fork,fork,empty,Nat.zero_add] at e
  exact Arithmetic.addCancel (e.trans (Nat.add_zero _).symm)

end N.Construction

#print axioms N.Construction.constructors
#print axioms N.Construction.endpoints
#print axioms N.Construction.bound
#print axioms N.Construction.sharp
#print axioms N.Construction.encounter
#print axioms N.Construction.sample
#print axioms N.Construction.twoMeetings
#print axioms N.Construction.repeatedAction
#print axioms N.Construction.additiveCollapse

/-!
## Physical observations and their assumptions

How much of the archived physics follows from the same N constructions
as the mathematics? The observation maps and their domains are explicit.
A result about a quaternion reading needs a separate physical calibration.

* `SpinProbe.compassAndObservation` compares an elementary clock with interaction.
* `SpinProbe.Photon.direction` reads the two axes of the Studio construction.
* `SpinProbe.Torque.chainBalance` distinguishes symmetric coupling from commuting inputs.
* `SpinProbe.samePhase` tests independent advances by their relative observation.
* `SpinProbe.Slit.trichotomy` classifies traces for integral unit clocks.
* `SpinProbe.theory` relates FTN order and interference for all admissible clocks and executions.
-/

namespace SpinProbe
open N N.Category N.Source FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

-- Both products are defined by the constructions above.
def orders (x y : Category) := parallel (act x y) (act y x)
theorem firstTurnIsBoth : orders m_step m_lift = m_firstTurn := rfl

-- 2d10bd5:physics/ToE/src/MODEL.md (push and turn)
-- Algebraic content only. No conversion to a force, field or length.
section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

theorem arrows (a b : Q R) (ha : a.w = 0) (hb : b.w = 0) :
    mul a b = add (scalar (-(dot a b))) (cross a b) := by
  apply Q.eq <;> dsimp only [mul, add, scalar, dot, cross]
  · rw [ha, zero_mul, zero_add, zero_add, add_zero, neg_add, neg_add]
  · rw [ha, hb, zero_mul, mul_zero, zero_add, zero_add]
  · rw [ha, hb, zero_mul, mul_zero, zero_add, zero_add, zero_add, add_comm]
  · rw [ha, hb, zero_mul, mul_zero, zero_add, add_zero, zero_add]

-- d4e7889:world_model/lib/gravity.n (relative orientation).
def relative (p q : Q R) := mul p (conj q)

theorem commonRight (p q b : Q R) :
    relative (mul p b) (mul q b) = scale (norm b) (relative p q) := by
  unfold relative
  rw [reverse, associative, ← associative b, product_conj, scalar_left, scale_mul]

theorem commonUnit (p q b : Q R) (u : norm b = 1) :
    relative (mul p b) (mul q b) = relative p q := by
  rw [commonRight, u]
  apply Q.eq <;> exact one_mul _

end

variable {x y : Category}

theorem readArrows (a b : Q Int) (h : Chain x) (g : Chain y)
    (hx : (value a b x h).w = 0) (hy : (value a b y g).w = 0) :
    value a b (act x y) (h.apply g) =
    add (scalar (-(dot (value a b x h) (value a b y g))))
        (cross (value a b x h) (value a b y g)) := by
  exact (valueAct a b h g).trans (arrows _ _ hx hy)

theorem readTurn (a b : Q Int) (h : Chain x) (g : Chain y) :
    add (value a b (act x y) (h.apply g)) (neg (value a b (act y x) (g.apply h))) =
    scale 2 (cross (value a b x h) (value a b y g)) := by
  rw [valueAct, valueAct]
  exact commuteDiff _ _

theorem after (h : Chain x) : (t : Nat) → Chain (advance t x)
  | 0 => h
  | t+1 => (after h t).evolve

def observe (a b : Q Int) (h : Chain x) (g : Chain y) (t : Nat) :=
  relative (value a b _ (after h t)) (value a b _ (after g t))

theorem simultaneous (a b : Q Int) (h : Chain x) (g : Chain y) (u : norm b = 1) (t : Nat) :
    observe a b h g t = observe a b h g 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine Eq.trans ?_ ih
    change relative (value a b _ (after h t).evolve) (value a b _ (after g t).evolve) = _
    rw [valueEvolve, valueEvolve]
    exact commonUnit _ _ b u

-- An observation depending only on this relative quaternion cannot switch.
theorem noSwitch (a b : Q Int) (h : Chain x) (g : Chain y) (u : norm b = 1)
    (trigger : Q Int → Prop) (t : Nat) :
    trigger (observe a b h g t) ↔ trigger (observe a b h g 0) := by
  rw [simultaneous a b h g u]

/-! ### Which changes can a relative observation detect?

The clock is chosen by the Compass on all finite trees. For a signed
chain, read the very same step on the right and compare it with acting
by step on the left. Their difference gives the archived turning law.
The relative product (89dc53f:mathematics/FTN/Halting.lean 327–334)
removes a common unit step even when the Compass detects strict change.
-/

-- Reading both chains at all times is invariant exactly for unit clocks.
-- The necessity test has two positive leaves, so it cannot vanish.
theorem unitIff (a b : Q Int) :
    (∀ {r s} (p : Chain r) (q : Chain s) (t : Nat),
      observe a b p q t = observe a b p q 0) ↔ norm b = 1 := by
  constructor
  · intro stable
    have e := stable .yes .yes 1
    change relative (mul b (scalar 1)) (mul b (scalar 1)) =
      relative (scalar 1) (scalar 1) at e
    unfold relative at e
    rw [product_conj, product_conj, multiplicative] at e
    exact (mul_one (norm b)).symm.trans (congrArg Q.w e)
  · exact fun u _ _ p q t => simultaneous a b p q u t

theorem compassTurn {f} (step : Futures.Elementary f)
    (a b : Q Int) (h : Chain x) :
    ∃ k : Chain (f x),
      Futures.Settles x (f x) ∧
      add (value a b (act m_step x) ((Chain.next .yes).apply h))
          (neg (value a b (f x) k)) =
        scale 2 (cross b (value a b x h)) := by
  rw [(Futures.oneStep step.1).mp step x]
  exact ⟨h.evolve, (Futures.guard x 0 1).mp ((FTN.positiveGap 0 1).mpr
    (Nat.zero_lt_succ 0)), transverse a b h⟩

-- Use the same elementary operation on both chains. The first component
-- retains the turn, the second shows what a relative-only observer loses.
theorem compassAndObservation {f} (step : Futures.Elementary f)
    (a b : Q Int) (h : Chain x) (g : Chain y) (u : norm b = 1) :
    ∃ p : Chain (f x), ∃ q : Chain (f y),
      Futures.Settles x (f x) ∧ Futures.Settles y (f y) ∧
      add (value a b (act m_step x) ((Chain.next .yes).apply h))
          (neg (value a b (f x) p)) = scale 2 (cross b (value a b x h)) ∧
      relative (value a b (f x) p) (value a b (f y) q) =
        relative (value a b x h) (value a b y g) := by
  obtain ⟨p,sx,turn⟩ := compassTurn step a b h
  obtain ⟨q,sy,_⟩ := compassTurn step a b g
  refine ⟨p,q,sx,sy,turn,?_⟩
  have right {z} (k : Chain z) (l : Chain (f z)) :
      value a b (f z) l = mul (value a b z k) b := by
    revert l
    rw [(Futures.oneStep step.1).mp step z]
    exact fun _ => valueEvolve a b k
  rw [right h p, right g q]
  exact commonUnit _ _ _ u

end SpinProbe
#print axioms SpinProbe.firstTurnIsBoth
#print axioms SpinProbe.arrows
#print axioms SpinProbe.commonRight
#print axioms SpinProbe.commonUnit
#print axioms SpinProbe.readArrows
#print axioms SpinProbe.readTurn
#print axioms SpinProbe.after
#print axioms SpinProbe.simultaneous
#print axioms SpinProbe.noSwitch
#print axioms SpinProbe.unitIff
#print axioms SpinProbe.compassTurn
#print axioms SpinProbe.compassAndObservation

/-! ### Two transverse axes and their direction

The transverse construction uses a second turn of the first axis.
It needs no position space, propagation speed or particle count.
-/
namespace SpinProbe.Photon
open FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

-- The two successive half-commutators of d4e7889:world_model/lib/photon.n
-- are written as cross products so the identities require no division.
theorem normalLeft (a b : Q R) : dot a (cross a b) = 0 := by
  dsimp only [dot, cross]
  rw [mul_zero, zero_add, mul_add, mul_add, mul_add, mul_neg, mul_neg, mul_neg,
    mul_left_comm a.y a.x, mul_left_comm a.z a.x, mul_left_comm a.z a.y,
    interchange (a.y * _), add_comm (a.y * (a.z * b.x)),
    interchange (a.x * (a.z * b.y)), add_neg, add_zero, add_comm (a.x * (a.z * b.y)),
    interchange, add_neg, neg_add_self, zero_add]

theorem swap (a b : Q R) : cross a b = neg (cross b a) := by
  apply Q.eq
  · exact neg_zero.symm
  all_goals
    dsimp only [cross,neg]
    rw [neg_add,neg_neg,add_comm]
    conv => lhs; lhs; arg 1; rw [mul_comm]
    conv => lhs; rhs; rw [mul_comm]

private theorem product {a b : Q R} (ha : a.w = 0) (hb : b.w = 0)
    (h : dot a b = 0) : mul a b = cross a b := by
  rw [arrows a b ha hb, h, neg_zero]
  apply Q.eq <;> exact zero_add _

private theorem reverseProduct {a b : Q R} (ha : a.w = 0) (hb : b.w = 0)
    (h : dot a b = 0) : mul a b = mul (conj b) a := by
  have eq : conj b = scale (-(1:R)) b := by
    conv => rhs; simp only [scale,hb,neg_mul,one_mul,neg_zero]
    unfold conj
    rw [hb]
  rw [eq,homogeneous,product ha hb h,product hb ha ((symmetric b a).trans h),swap]
  conv => rhs; simp only [scale,neg_mul,one_mul]
  rfl

theorem recovery (d v : Q R) (hd : d.w = 0) :
    let e₁ := cross d v
    let e₂ := cross d e₁
    cross e₁ e₂ = scale (norm e₁) d := by
  let e := cross d v
  have he : e.w = 0 := rfl
  have h := normalLeft d v
  have h₂ : dot e (cross d e) = 0 := by
    rw [← product hd he h, symmetric, radial, hd, mul_zero]
  change cross e (cross d e) = _
  rw [← product he rfl h₂, ← product hd he h, reverseProduct hd he h,
    ← associative, product_conj, scalar_left]

-- The seed v need not be pure. Its scalar part drops out of the cross product.
theorem frame (d v : Q R) (hd : d.w = 0) :
    let e₁ := cross d v
    let e₂ := cross d e₁
    delta d v = scale two e₁ ∧ delta d e₁ = scale two e₂ ∧
    dot d e₁ = 0 ∧ dot d e₂ = 0 ∧ dot e₁ e₂ = 0 ∧
    mul d e₁ = e₂ ∧ norm e₂ = norm d * norm e₁ ∧
    mul d e₂ = neg (scale (norm d) e₁) ∧
    cross e₁ e₂ = scale (norm e₁) d := by
  have eq := product hd (show (cross d v).w = 0 from rfl) (normalLeft d v)
  refine ⟨commuteDiff _ _,commuteDiff _ _,normalLeft _ _,normalLeft _ _,?_,eq,?_,?_,
    recovery d v hd⟩
  · rw [← eq, symmetric, radial, hd, mul_zero]
  · rw [← eq, multiplicative]
  · have c : d = scale (-(1:R)) (conj d) := by
      conv => rhs; simp only [scale,conj,hd,neg_mul,one_mul,neg_zero,neg_neg]
      exact Q.eq hd rfl rfl rfl
    rw [← eq, ← associative]
    conv => lhs; lhs; rhs; rw [c]
    rw [scale_mul,product_conj,homogeneous,scalar_left]
    conv => lhs; simp only [scale,neg_mul,one_mul]
    rfl

-- Nonzero transverse amplitude is essential. With e₁ = 0 the equation
-- cross e₁ e₂ = scale (norm e₁) d holds for every d.
theorem unique [OrderedScalar R] (d v : Q R) (hd : d.w = 0)
    (nonzero : cross d v ≠ scalar 0) (q : Q R) :
    let e₁ := cross d v
    let e₂ := cross d e₁
    cross e₁ e₂ = scale (norm e₁) q ↔ q = d := by
  have inj {x y : R} (h : norm (cross d v) * x = norm (cross d v) * y) : x = y := by
    have z : norm (cross d v) * (x + -y) = 0 := by rw [mul_add,mul_neg,h,add_neg]
    have eq := (OrderedScalar.domain z).resolve_left (norm_pos nonzero).2
    exact cancel ((add_comm _ _).trans (eq.trans (neg_add_self y).symm))
  constructor
  · intro h
    have s := h.symm.trans (recovery d v hd)
    exact Q.eq (inj (congrArg Q.w s)) (inj (congrArg Q.x s))
      (inj (congrArg Q.y s)) (inj (congrArg Q.z s))
  · rintro rfl
    exact recovery _ _ hd

theorem degenerate (q e : Q R) : cross (scalar 0) e = scale (norm (scalar 0)) q := by
  conv => lhs; simp only [cross,scalar,zero_mul,neg_zero,zero_add]
  conv => rhs; simp only [scale,norm,dot,scalar,zero_mul,zero_add]

end SpinProbe.Photon

#print axioms SpinProbe.Photon.normalLeft
#print axioms SpinProbe.Photon.swap
#print axioms SpinProbe.Photon.frame
#print axioms SpinProbe.Photon.recovery
#print axioms SpinProbe.Photon.unique
#print axioms SpinProbe.Photon.degenerate

/-! ### Reading the Studio frame along a Compass orbit

Studio uses the root tick of the first seed for its second seed.
The Motion example uses a leaf tick. Their changes of orientation
can be compared before choosing any physical units.
-/
namespace SpinProbe.Photon
open N N.Category N.Source FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

-- The cross product commutes with either multiplication by its first argument.
private theorem cancelTwo {u v : Q Int} (h : scale two u = scale two v) : u = v := by
  have inj {r s : Int} (e : two*r = two*s) : r = s := by
    have z : (two : Int) * (r + -s) = 0 := by rw [mul_add,mul_neg,e,add_neg]
    have d := (OrderedScalar.domain z).resolve_left (two_pos (R := Int)).2
    exact cancel ((add_comm _ _).trans (d.trans (neg_add_self s).symm))
  exact Q.eq (inj (congrArg Q.w h)) (inj (congrArg Q.x h))
    (inj (congrArg Q.y h)) (inj (congrArg Q.z h))

theorem throughRoot (d v : Q Int) :
    cross d (mul d v) = mul d (cross d v) := by
  apply cancelTwo
  rw [← scale_mul]
  rw [← commuteDiff, ← commuteDiff, delta, delta, right_linear, carrySign, associative]

theorem throughLeaf (d v : Q Int) :
    cross d (mul v d) = mul (cross d v) d := by
  apply cancelTwo
  have minus (u : Q Int) : mul (neg u) d = neg (mul u d) := by
    rw [← sign,homogeneous,sign]
  rw [← homogeneous, ← commuteDiff, ← commuteDiff, delta, delta, linear, minus, associative, associative]

def turn (x : Category) := parallel (act m_step x) (τ x)
def studio (x : Category) := parallel (turn x) (turn (act m_step x))

theorem source : turn m_lift = m_firstTurn ∧
    parallel (turn m_lift) (turn (τ m_lift)) = m_Motion := ⟨rfl,rfl⟩

theorem evolveStudio (x : Category) (t : Nat) :
    advance t (studio x) = studio (advance t x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance,ih]; rfl

def Axis (a b : Q Int) (tree : Category) (e : Q Int) :=
  ∃ x y, ∃ p : Chain x, ∃ q : Chain y, tree = parallel x y ∧
    add (value a b x p) (neg (value a b y q)) = scale 2 e

theorem axisUnique {a b tree u v} (h : Axis a b tree u) (g : Axis a b tree v) : u = v := by
  obtain ⟨x,y,p,q,rfl,e⟩ := h
  obtain ⟨r,s,j,k,h,f⟩ := g
  obtain ⟨rfl,rfl⟩ := parallel.inj h
  exact cancelTwo (e.symm.trans f)

theorem readAxis (a b : Q Int) {x} (h : Chain x) :
    Axis a b (turn x) (cross b (value a b x h)) :=
  ⟨_,_,h.next,h.evolve,rfl,transverse a b h⟩

def axes (a b : Q Int) {x} (h : Chain x) (t : Nat) :=
  cross b (value a b _ (after h t))

-- The two axes are read from the actual pair of pairs at any time.
theorem readStudio (a b : Q Int) (pure : b.w = 0) {x} (h : Chain x) (t : Nat) :
    let e := axes a b h t
    ∃ l r, advance t (studio x) = parallel l r ∧
      Axis a b l e ∧ Axis a b r (cross b e) ∧
      cross e (cross b e) = scale (norm e) b := by
  have g := after h t
  have m := (frame b (value a b _ g) pure).2.2.2.2.2.1
  have second := readAxis a b g.next
  rw [valueTick a b g,throughRoot,m] at second
  exact ⟨_,_,evolveStudio x t,readAxis a b g,second,recovery _ _ pure⟩

-- For a pure clock the next first axis is the negative of today's second.
theorem quarter (a b : Q Int) (pure : b.w = 0) {x} (h : Chain x) (t : Nat) :
    axes a b h (t+1) = neg (cross b (axes a b h t)) := by
  have g := after h t
  let v := value a b _ g
  change cross b (value a b _ g.evolve) = neg (cross b (cross b v))
  rw [valueEvolve a b g,throughLeaf]
  have orth : dot (cross b v) b = 0 := (symmetric _ _).trans (normalLeft b v)
  rw [arrows _ b rfl pure,orth,neg_zero,swap (cross b v) b]
  apply Q.eq <;> exact zero_add _

theorem amplitude (a b : Q Int) (unit : norm b = 1) {x} (h : Chain x) (t : Nat) :
    norm (axes a b h t) = norm (axes a b h 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change norm (cross b (value a b _ (after h t).evolve)) = _
    rw [valueEvolve, throughLeaf, multiplicative, unit, mul_one]
    exact ih

theorem direction (t : Nat) :
    let e := axes i j (Chain.up .yes) t
    ∃ l r, advance t (studio m_lift) = parallel l r ∧
      Axis i j l e ∧ Axis i j r (cross j e) ∧ cross e (cross j e) = j := by
  obtain ⟨l,r,s,p,q,d⟩ := readStudio i j rfl (Chain.up .yes) t
  rw [amplitude i j rfl] at d
  exact ⟨l,r,s,p,q,d⟩

private theorem negateRight (u v : Q Int) : cross u (neg v) = neg (cross u v) := by
  apply Q.eq <;> dsimp only [cross,neg]
  · exact neg_zero.symm
  all_goals rw [mul_neg,mul_neg,neg_add]

theorem motionDirection (t : Nat) :
    let e := axes i j (Chain.up .yes) t
    ∃ l r, advance t m_Motion = parallel l r ∧
      Axis i j l e ∧ Axis i j r (neg (cross j e)) ∧
      cross e (neg (cross j e)) = neg j := by
  have e : advance t m_Motion =
      parallel (turn (advance t m_lift)) (turn (advance (t+1) m_lift)) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [advance,ih]; rfl
  have next : Axis i j (turn (advance (t+1) m_lift)) (axes i j (Chain.up .yes) (t+1)) :=
    readAxis i j (after (Chain.up .yes) (t+1))
  rw [quarter i j rfl] at next
  obtain ⟨_,_,_,_,_,k⟩ := direction t
  refine ⟨_,_,e,readAxis i j (after (Chain.up .yes) t),next,?_⟩
  rw [negateRight,k]

-- The unit projection identifies distinct trees even on one orbit.
theorem cycle {x} (h : Chain x) (t : Nat) :
    value i j _ (after h (t+4)) = value i j _ (after h t) ∧
      advance (t+4) x ≠ advance t x := by
  constructor
  · have a := after h t
    change value i j _ a.evolve.evolve.evolve.evolve = _
    rw [valueEvolve i j a.evolve.evolve.evolve, valueEvolve i j a.evolve.evolve,
      valueEvolve i j a.evolve, valueEvolve i j a, associative, associative, associative]
    change mul _ (scalar 1) = _
    rw [right_scalar]
    exact Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  · exact noReturn (advance t x) 3 0

end SpinProbe.Photon
#print axioms SpinProbe.Photon.throughRoot
#print axioms SpinProbe.Photon.throughLeaf
#print axioms SpinProbe.Photon.source
#print axioms SpinProbe.Photon.evolveStudio
#print axioms SpinProbe.Photon.readAxis
#print axioms SpinProbe.Photon.axisUnique
#print axioms SpinProbe.Photon.readStudio
#print axioms SpinProbe.Photon.quarter
#print axioms SpinProbe.Photon.amplitude
#print axioms SpinProbe.Photon.direction
#print axioms SpinProbe.Photon.motionDirection
#print axioms SpinProbe.Photon.cycle

/-! ### Two prescribed couplings

The symmetric two-spin rule of 89dc53f:physics/ToE/Spooky.lean 228–237
has a converse except when the two spins give zero turn. This is an
instantaneous balance, with neither the coupling nor a time integration
rule inferred from the tree.
-/
namespace SpinProbe.Torque
open N FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

-- Scale the archived half-commutator independently in each direction.
def net (a b : Int) (u v : Q Int) :=
  add (scale a (cross u v)) (scale b (cross v u))

private theorem sameScale (a b : Int) (q : Q Int) :
    scale a q = scale b q ↔ a = b ∨ q = scalar 0 := by
  constructor
  · intro e
    have h := congrArg (fun p => dot p q) e
    rw [dot_scale, dot_scale] at h
    have z : (a + -b) * norm q = 0 := by
      unfold norm
      rw [add_mul, neg_mul, h, add_neg]
    rcases OrderedScalar.domain z with d | d
    · exact .inl (cancel (((add_comm _ _).trans d).trans (neg_add_self b).symm))
    · exact .inr ((definite q).mp d)
  · rintro (rfl|rfl)
    · rfl
    · apply Q.eq <;> dsimp only [scale,scalar] <;> rw [mul_zero,mul_zero]

theorem balance (a b : Int) (u v : Q Int) :
    net a b u v = scalar 0 ↔ a = b ∨ cross u v = scalar 0 := by
  have signScale (q : Q Int) : scale b (neg q) = neg (scale b q) := by
    apply Q.eq <;> exact mul_neg _ _
  rw [net, Photon.swap v u, signScale]
  exact (zeroDifference _ _).trans (sameScale _ _ _)

theorem symmetric (a : Int) (u v : Q Int) : net a a u v = scalar 0 :=
  (balance _ _ _ _).mpr (.inl rfl)

theorem converse (a b : Int) {u v : Q Int} (turn : cross u v ≠ scalar 0)
    (h : net a b u v = scalar 0) : a = b :=
  ((balance _ _ _ _).mp h).resolve_right turn

theorem turnZero {x y : Category} (hx : Chain x) (hy : Chain y) :
    cross (value A B x hx) (value A B y hy) = scalar 0 ↔ act x y = act y x := by
  let u := value A B x hx
  let v := value A B y hy
  have twiceZero : scale (two : Int) (cross u v) = scalar 0 ↔ cross u v = scalar 0 := by
    have z : scale (0 : Int) (cross u v) = scalar 0 := by
      apply Q.eq <;> exact zero_mul _
    exact ⟨fun h => ((sameScale _ _ _).mp (h.trans z.symm)).resolve_left two_pos.2,
      fun h => ((sameScale _ _ _).mpr (.inr h)).trans z⟩
  refine twiceZero.symm.trans ?_
  rw [← commuteDiff, delta]
  refine (zeroDifference _ _).trans ?_
  unfold u v
  rw [← valueAct A B hx hy, ← valueAct A B hy hx]
  constructor
  · exact faithful _ _
  · intro h
    have congruent {p q} (hp : Chain p) (hq : Chain q) (e : p = q) :
        value A B p hp = value A B q hq := by cases e; rfl
    exact congruent _ _ h

theorem chainBalance (a b : Int) {x y : Category} (hx : Chain x) (hy : Chain y) :
    net a b (value A B x hx) (value A B y hy) = scalar 0 ↔
      a = b ∨ act x y = act y x :=
  (balance _ _ _ _).trans (or_congr Iff.rfl (turnZero hx hy))

end SpinProbe.Torque

#print axioms SpinProbe.Torque.symmetric
#print axioms SpinProbe.Torque.converse
#print axioms SpinProbe.Torque.chainBalance
#print axioms SpinProbe.Torque.turnZero
#print axioms SpinProbe.Torque.balance

/-! ### Interference and the scope of the clock

89dc53f:physics/ToE/Slit.lean 207–231 takes the intensity to be
the squared norm of a sum. Here this observation is applied to both
branches of a specific N output. It is external to N's parallel constructor.
-/
namespace SpinProbe.Slit
open N N.Category N.Source N.Construction FTN FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def intensity (u v : Q R) := norm (add u v)

-- The common amplitude is absorbed into q.
theorem phaseLaw (q p : Q R) (hp : norm p = 1) :
    intensity q (mul q p) = two * norm q * (1 + p.w) := by
  have right : mul q (scalar 1) = q :=
    (right_scalar q 1).trans (Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _))
  have split : add q (mul q p) = mul q (add (scalar 1) p) := by
    rw [right_linear, right]
  have h := variation (scalar 1) p 1
  have s : scale 1 p = p := Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  have d : dot p (scalar 1) = p.w := by
    dsimp only [dot,scalar]
    rw [mul_one,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero]
  have n : norm (scalar (1 : R)) = 1 := by
    dsimp only [norm,dot,scalar]
    rw [mul_one,mul_zero,add_zero,add_zero,add_zero]
  rw [s,d,n,hp,one_mul,one_mul,one_mul,add_comm _ (1 : R),← add_assoc] at h
  rw [intensity,split,multiplicative,h,mul_comm two (norm q),mul_assoc, mul_add two, mul_one]
  rfl
end

-- Each output has a unique reading when its two branches are signed chains.
def Reads (a b : Q Int) (tree : Category) (n : Int) :=
  ∃ x y, ∃ h : Chain x, ∃ g : Chain y, tree = parallel x y ∧
    intensity (value a b x h) (value a b y g) = n

theorem unique {a b tree n m} (hn : Reads a b tree n) (hm : Reads a b tree m) : n = m := by
  obtain ⟨x,y,h,g,rfl,rfl⟩ := hn
  obtain ⟨z,w,p,q,e,rfl⟩ := hm
  obtain ⟨rfl,rfl⟩ := parallel.inj e
  rfl

theorem counts (t : Nat) :
    act (advance t m_identities) construct = parallel (numeral t) (numeral (2*t)) ∧
    advance t m_before = parallel (numeral t) (numeral t) := by
  have first : advance t construct = numeral t :=
    (duration t 0).trans (congrArg numeral (Nat.zero_add t))
  constructor
  · have e : advance t m_identities = parallel (advance t (series 0)) (advance t (series 1)) :=
      (advancesBranches () t).1 (fun _ => series 0) (fun _ => series 1)
    rw [e,act,seriesOutput,seriesOutput,Nat.one_mul]
  · have e : advance t m_before = parallel (advance t construct) (advance t construct) :=
      (advancesBranches () t).1 (fun _ => construct) (fun _ => construct)
    rw [e,first]

theorem chain : ∀ t, Chain (numeral t)
  | 0 => .yes
  | t+1 => (chain t).next

def phase (b : Q Int) (t : Nat) := value i b (numeral t) (chain t)

theorem unitPhase {b : Q Int} (u : norm b = 1) (t : Nat) : norm (phase b t) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change norm (mul b (phase b t)) = 1
    rw [multiplicative,ih,u,mul_one]

theorem once {b : Q Int} (u : norm b = 1) (t : Nat) :
    Reads i b (advance t m_before) 4 := by
  refine ⟨_,_,chain t,chain t,(counts t).2,?_⟩
  have e := phaseLaw (phase b t) (scalar 1) rfl
  have one : mul (phase b t) (scalar 1) = phase b t :=
    (right_scalar _ _).trans (Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _))
  rw [one,unitPhase u] at e
  exact e

theorem twice {b : Q Int} (u : norm b = 1) (t : Nat) :
    Reads i b (act (advance t m_identities) construct) (2 * (1 + (phase b t).w)) := by
  refine ⟨_,_,chain t,chain (2*t),(counts t).1,?_⟩
  have e : phase b (2*t) = mul (phase b t) (phase b t) := by
    have k := valueAct i b (chain t) (chain t)
    have eq := (addition t t).trans (congrArg numeral (Nat.two_mul t).symm)
    have same {x y} (h : Chain x) (g : Chain y) (p : x = y) :
        value i b x h = value i b y g := by cases p; rfl
    exact (same _ _ eq.symm).trans k
  change intensity (phase b t) (phase b (2*t)) = _
  rw [e,phaseLaw _ _ (unitPhase u t),unitPhase u t,mul_one]
  rfl

-- In this integer reading the unit sphere consists of the eight signed
-- coordinate axes. This conclusion need not hold for rational coordinates.
theorem profiles (b : Q Int) (u : norm b = 1) :
    phase b 4 = scalar 1 ∧
    (b = scalar 1 ∨ b = scalar (-1) ∨
      (phase b 1).w = 0 ∧ (phase b 2).w = -1 ∧ (phase b 3).w = 0) := by
  have n : Exact.HasNorm (Exact.value (.integral b)) 1 := by
    change (1 : Int)*norm b = 1*1
    rw [u]
  obtain ⟨p,s,e⟩ := Exact.Units.exhaustive _ n
  rcases p with ⟨a,c⟩|⟨a,c,d⟩
  · cases a <;> cases c <;> cases s <;> cases e <;>
      exact ⟨rfl,by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨rfl,rfl,rfl⟩)⟩
  · cases e

theorem repeats (b : Q Int) (u : norm b = 1) (t : Nat) :
    phase b (t+4) = phase b t := by
  induction t with
  | zero => exact (profiles b u).1
  | succ t ih => exact congrArg (mul b) ih

theorem losesTime (b : Q Int) (u : norm b = 1) (a : Q Int) : ¬ ToN.Motion.Faithful a b := by
  have e (n) : Chains.value a b _ (chain n) = phase b n := by
    induction n with
    | zero => rfl
    | succ t ih => exact congrArg (mul b) ih
  intro inj
  exact Category.noConfusion (inj (chain 4) .yes ((e 4).trans (profiles b u).1))

theorem unitBlocks (b : Q Int) (u : norm b = 1) (n r : Nat) :
    phase b (4*n+r) = phase b r := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ n ih => rw [Nat.mul_succ,Nat.add_right_comm,repeats b u,ih]

theorem period (t : Nat) : phase j (t+4) = phase j t := repeats j rfl t
theorem blocks (n r : Nat) : phase j (4*n+r) = phase j r := unitBlocks j rfl n r

theorem cycle (n : Nat) :
    let read := fun t => Reads i j (act (advance t m_identities) construct)
    read (4*n) 4 ∧ read (4*n+1) 2 ∧ read (4*n+2) 0 ∧ read (4*n+3) 2 := by
  have p (r : Nat) := twice (b := j) rfl (4*n+r)
  have k (r : Nat) := by
    have a := p r
    rw [blocks n r] at a
    exact a
  exact ⟨k 0,k 1,k 2,k 3⟩

end SpinProbe.Slit
#print axioms SpinProbe.Slit.phaseLaw
#print axioms SpinProbe.Slit.unique
#print axioms SpinProbe.Slit.counts
#print axioms SpinProbe.Slit.chain
#print axioms SpinProbe.Slit.unitPhase
#print axioms SpinProbe.Slit.unitBlocks
#print axioms SpinProbe.Slit.period
#print axioms SpinProbe.Slit.blocks
#print axioms SpinProbe.Slit.once
#print axioms SpinProbe.Slit.twice
#print axioms SpinProbe.Slit.cycle

/-! ### Relative phase with independently advanced chains

For nonzero initial readings a common unit phase is the entire ambiguity.
Two different clock counts can still have the same phase. The criterion
below concerns the full relative quaternion. A particular detector
may discard further information.
-/
namespace SpinProbe
open N N.Category FTN FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

private theorem cancelLeft {p q r : Q Int} (hp : p ≠ scalar 0)
    (h : mul p q = mul p r) : q = r := by
  have e : mul p (add q (neg r)) = scalar 0 := by
    rw [right_linear,carrySign]
    exact (zeroDifference _ _).mpr h
  exact (zeroDifference _ _).mp ((noZeroDivisors _ _ e).resolve_left hp)

private theorem cancelRight {p q r : Q Int} (hr : r ≠ scalar 0)
    (h : mul p r = mul q r) : p = q := by
  have e : mul (add p (neg q)) r = scalar 0 := by
    rw [linear, ← sign, homogeneous,sign]
    exact (zeroDifference _ _).mpr h
  exact (zeroDifference _ _).mp ((noZeroDivisors _ _ e).resolve_right hr)

theorem relativeIff {p q : Q Int} (hp : p ≠ scalar 0) (hq : q ≠ scalar 0)
    (r s : Q Int) (unit : norm s = 1) :
    relative (mul p r) (mul q s) = relative p q ↔ r = s := by
  constructor
  · intro e
    have eq := e.trans (commonUnit p q s unit).symm
    have nz : conj (mul q s) ≠ scalar 0 := by
      intro h
      have k := congrArg conj h
      rw [conj_conj] at k
      have bad := (noZeroDivisors q s k).resolve_left hq
      exact (one_ne_zero (R := Int)) (unit.symm.trans ((definite _).mpr bad))
    exact cancelLeft hp (cancelRight nz eq)
  · rintro rfl
    exact commonUnit _ _ _ unit

variable {x y : Category}

-- The tick chain is the right-hand phase of every initial signed chain.
theorem factorTime (a b : Q Int) (h : Chain x) (t : Nat) :
    value a b _ (after h t) = mul (value a b _ h) (Slit.phase b t) := by
  have tree : advance t x = act x (numeral t) := by
    induction t with
    | zero =>
      change x = act x construct
      induction h with
      | yes | no => rfl
      | up _ k => exact congrArg pile k
      | next _ k => exact congrArg tick k
    | succ n k => rw [advance,k,actCommutes,successor]
  have same {l r} (p : Chain l) (q : Chain r) (e : l = r) :
      value a b l p = value a b r q := by cases e; rfl
  have phase : value a b _ (Slit.chain t) = Slit.phase b t := by
    clear tree
    induction t with
    | zero => rfl
    | succ n k => exact congrArg (mul b) k
  exact (same (after h t) (h.apply (Slit.chain t)) tree).trans
    ((valueAct a b h _).trans (congrArg (mul _) phase))

def shifted (a b : Q Int) (h : Chain x) (g : Chain y) (m n : Nat) :=
  relative (value a b _ (after h m)) (value a b _ (after g n))

theorem samePhase (a b : Q Int) (unit : norm b = 1) (h : Chain x) (g : Chain y)
    (hx : value a b x h ≠ scalar 0) (hy : value a b y g ≠ scalar 0) (m n : Nat) :
    shifted a b h g m n = observe a b h g 0 ↔ Slit.phase b m = Slit.phase b n := by
  rw [shifted, factorTime, factorTime]
  exact relativeIff hx hy _ _ (Slit.unitPhase unit n)

-- This is an existence test for a distinguishing observation. It does
-- not choose a physical threshold or a rule for changing either chain.
theorem distinguish (a b : Q Int) (unit : norm b = 1) (h : Chain x) (g : Chain y)
    (hx : value a b x h ≠ scalar 0) (hy : value a b y g ≠ scalar 0) (m n : Nat) :
    (∃ test : Q Int → Prop, test (observe a b h g 0) ∧ ¬ test (shifted a b h g m n)) ↔
      Slit.phase b m ≠ Slit.phase b n := by
  have e := samePhase a b unit h g hx hy m n
  constructor
  · rintro ⟨test,yes,no⟩ same
    exact no ((e.mpr same).symm ▸ yes)
  · exact fun ne => ⟨(· = observe a b h g 0),rfl,fun eq => ne (e.mp eq)⟩
end SpinProbe
#print axioms SpinProbe.relativeIff
#print axioms SpinProbe.factorTime
#print axioms SpinProbe.samePhase
#print axioms SpinProbe.distinguish

namespace SpinProbe.Slit
open FTN.Hamilton

-- The four possible outputs distinguish the remainder without a division oracle.
private def index (q : Q Int) : Nat :=
  if q.w = 1 then 0 else if q.y = 1 then 1 else if q.w = -1 then 2 else 3

private theorem residue (n : Nat) (h : n < 4) : index (phase j n) = n := by
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 k) h).elim

private theorem splitFour (n : Nat) : ∃ a r, r < 4 ∧ n = 4*a+r := by
  induction n with
  | zero => exact ⟨0,0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨a,r,h,rfl⟩ := ih
    rcases Nat.lt_or_eq_of_le h with p|p
    · exact ⟨a,r+1,p,rfl⟩
    · exact ⟨a+1,0,by decide,(congrArg (4*a + ·) p).trans (Nat.mul_succ 4 a).symm⟩

theorem fourPhases (m n : Nat) : phase j m = phase j n ↔
    ∃ r a b, r < 4 ∧ m = 4*a+r ∧ n = 4*b+r := by
  constructor
  · obtain ⟨a,r,hr,rfl⟩ := splitFour m
    obtain ⟨b,s,hs,rfl⟩ := splitFour n
    rw [blocks,blocks]
    intro h
    have eq := (residue r hr).symm.trans ((congrArg index h).trans (residue s hs))
    exact ⟨r,a,b,hr,rfl,congrArg (4*b + ·) eq.symm⟩
  · rintro ⟨r,a,b,_,rfl,rfl⟩
    exact (blocks a r).trans (blocks b r).symm
end SpinProbe.Slit
#print axioms SpinProbe.Slit.fourPhases

/-! ### Two schedules on the same mathematical clock

Quantify over the admissible clocks and execution rules. Both schedules
use the same identities, argument, unit reading and intensity. Only the
placement of execution changes. A dark reading is a zero of the chosen
sum, with no extinction, contact or detector dynamics assumed.
-/
namespace SpinProbe
open N N.Category N.Source FTN.Hamilton

theorem Slit.dark (t : Nat) :
    Reads i j (act (advance t m_identities) construct) 0 ↔ ∃ n, t = 4*n+2 := by
  constructor
  · obtain ⟨a,r,h,rfl⟩ := splitFour t
    intro read
    obtain ⟨p,q,_,s⟩ := cycle a
    match r with
    | 0 => cases unique p read
    | 1 => cases unique q read
    | 2 => exact ⟨a,rfl⟩
    | 3 => cases unique s read
    | k+4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 k) h).elim
  · rintro ⟨n,rfl⟩
    exact (cycle n).2.2.1

-- The same N time and trees admit a different unit reading. The unit
-- condition alone therefore does not force the four-phase pattern.
theorem Slit.flat (t : Nat) :
    Reads i (scalar 1) (act (advance t m_identities) construct) 4 := by
  have e : phase (scalar 1) t = scalar 1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change mul (scalar 1) (phase (scalar 1) t) = _
      rw [ih]
      rfl
  have h := twice (b := scalar 1) rfl t
  rw [e] at h
  exact h

-- Unit alone allows even an alternating dark and bright response.
theorem Slit.alternating (n : Nat) :
    let read := fun t => Reads i (scalar (-1)) (act (advance t m_identities) construct)
    read (2*n) 4 ∧ read (2*n+1) 0 := by
  have e : phase (scalar (-1)) (2*n) = scalar 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ]
      change mul (scalar (-1)) (mul (scalar (-1)) (phase (scalar (-1)) (2*n))) = _
      rw [ih]
      rfl
  have odd : phase (scalar (-1)) (2*n+1) = scalar (-1) := by
    change mul (scalar (-1)) (phase (scalar (-1)) (2*n)) = _
    rw [e]
    rfl
  have p := twice (b := scalar (-1)) rfl (2*n)
  have q := twice (b := scalar (-1)) rfl (2*n+1)
  rw [e] at p
  rw [odd] at q
  exact ⟨p,q⟩

end SpinProbe

namespace SpinProbe.Slit
open N N.Category N.Source FTN.Hamilton

def atTime (b : Q Int) (t : Nat) := Reads i b (act (advance t m_identities) construct)

theorem trichotomy (b : Q Int) (u : norm b = 1) :
    (∀ n, atTime b n 4) ∨
    (∀ n, atTime b (2*n) 4 ∧ atTime b (2*n+1) 0) ∨
    (∀ n, atTime b (4*n) 4 ∧ atTime b (4*n+1) 2 ∧
      atTime b (4*n+2) 0 ∧ atTime b (4*n+3) 2) := by
  rcases (profiles b u).2 with e|e|⟨p,q,s⟩
  · exact .inl (e.symm ▸ flat)
  · exact .inr (.inl (e.symm ▸ alternating))
  refine .inr (.inr ?_)
  intro n
  have get (r : Nat) : atTime b (4*n+r) (2 * (1 + (phase b r).w)) := by
    have h := twice u (4*n+r)
    rw [unitBlocks b u] at h
    exact h
  have one := get 1
  have two := get 2
  have three := get 3
  rw [p] at one
  rw [q] at two
  rw [s] at three
  exact ⟨get 0,one,two,three⟩

-- All three traces agree at zero. A single observation at one separates
-- them, even though the direction and sign of a pure unit stay hidden.
theorem firstSample (b : Q Int) (u : norm b = 1) :
    atTime b 1 2 ↔ ∀ n, atTime b (4*n) 4 ∧ atTime b (4*n+1) 2 ∧
      atTime b (4*n+2) 0 ∧ atTime b (4*n+3) 2 := by
  constructor
  · intro h
    rcases trichotomy b u with f|f|f
    · exact ((show (2 : Int) ≠ 4 from by decide) (unique h (f 1))).elim
    · cases unique h (f 0).2
    · exact f
  · exact fun h => (h 0).2.1

theorem flatIff (b : Q Int) (u : norm b = 1) :
    atTime b 1 4 ↔ ∀ n, atTime b n 4 := by
  constructor
  · intro h
    rcases trichotomy b u with f|f|f
    · exact f
    · cases unique h (f 0).2
    · exact ((show (4 : Int) ≠ 2 from by decide) (unique h (f 0).2.1)).elim
  · exact fun h => h 1

theorem alternatingIff (b : Q Int) (u : norm b = 1) :
    atTime b 1 0 ↔ ∀ n, atTime b (2*n) 4 ∧ atTime b (2*n+1) 0 := by
  constructor
  · intro h
    rcases trichotomy b u with f|f|f
    · exact ((show (0 : Int) ≠ 4 from by decide) (unique h (f 1))).elim
    · exact f
    · exact ((show (0 : Int) ≠ 2 from by decide) (unique h (f 0).2.1)).elim
  · exact fun h => (h 0).2

end SpinProbe.Slit
#print axioms SpinProbe.Slit.profiles
#print axioms SpinProbe.Slit.repeats
#print axioms SpinProbe.Slit.losesTime
#print axioms SpinProbe.Slit.trichotomy
#print axioms SpinProbe.Slit.firstSample
#print axioms SpinProbe.Slit.flatIff
#print axioms SpinProbe.Slit.alternatingIff

/-! ### A common statement for all admissible implementations -/
namespace SpinProbe
open N N.Category N.Source FTN.Hamilton

def history (f : Category → Category) : Nat → Category → Category
  | 0, x => x
  | t+1, x => f (history f t x)

-- Supply a model so the joint result has actual instances.
theorem realized : Futures.Elementary τ ∧ Futures.Reference.Execution act :=
  ⟨(Futures.oneStep (f := τ) (.evolve rfl (.var ()))).mpr (fun _ => rfl),
    Futures.Reference.actual⟩

theorem theory {f run} (clock : Futures.Elementary f) (execution : Futures.Reference.Execution run)
    (s t : Nat) :
    (FTN.Edge s t ↔ Futures.Settles (history f s m_identities) (history f t m_identities)) ∧
    (Slit.Reads i j (run (history f t m_identities) construct) 0 ↔ ∃ n, t = 4*n+2) ∧
    Slit.Reads i j (history f t (run m_identities construct)) 4 := by
  have eq (n x) : history f n x = advance n x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history,ih,((ToN.theory.{0}).compass clock.1).mp clock]; rfl
  rw [eq,eq,eq,(ToN.theory.{0}).execution execution,(ToN.theory.{0}).execution execution]
  exact ⟨(ToN.theory.{0}).stage _ _ _, Slit.dark t, Slit.once rfl t⟩

end SpinProbe
#print axioms SpinProbe.Slit.flat
#print axioms SpinProbe.Slit.alternating
#print axioms SpinProbe.Slit.dark
#print axioms SpinProbe.realized
#print axioms SpinProbe.theory

/-! ### Which clocks give an observable turn?

The signed chain projection can retain a rotation while losing its elapsed
time. Instead of selecting j, ask for one return of the projected positive
leaf and require the two orders in firstTurn to remain distinguishable.
Neither requirement refers to intensity or a period. Together they force
one intensity history over the integral lattice.
-/
namespace SpinProbe.Slit
open N N.Category N.Source FTN FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

def Returns (b : Q Int) := ∃ t, phase b (t+1) = scalar 1

theorem returnsIff (b : Q Int) : Returns b ↔ norm b = 1 := by
  constructor
  · rintro ⟨t,h⟩
    have e := congrArg norm h
    change norm (mul b (phase b t)) = 1 at e
    rw [multiplicative] at e
    obtain ⟨m,hm⟩ := norm_nonneg b
    obtain ⟨n,hn⟩ := norm_nonneg (phase b t)
    rw [hm,hn] at e
    have eq := Int.ofNat.inj (show Int.ofNat (m*n) = Int.ofNat 1 from e)
    have le := Arithmetic.divisorBound (n := 1) (Nat.zero_lt_succ 0) ⟨n,eq.symm⟩ (d := m)
    have pos : 0 < m := by
      cases m with
      | zero => rw [Nat.zero_mul] at eq; cases eq
      | succ => exact Nat.zero_lt_succ _
    exact hm.trans (congrArg Int.ofNat (Nat.le_antisymm le pos))
  · exact fun h => ⟨3,(profiles b h).1⟩

def SeesTurn (a b : Q Int) :=
  value a b (act m_step m_lift) ((Chain.next .yes).apply (.up .yes)) ≠
  value a b (τ m_lift) (Chain.up .yes).evolve

theorem orderIff (a b : Q Int) : SeesTurn a b ↔ mul b a ≠ mul a b := by
  have one (p : Q Int) : mul p (scalar 1) = p :=
    (right_scalar _ _).trans (Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _))
  change mul b (mul a (scalar 1)) ≠ mul a (mul b (scalar 1)) ↔ _
  rw [one,one]

theorem forced {a b : Q Int} (r : Returns b) (visible : SeesTurn a b) :
    ∀ n, atTime b (4*n) 4 ∧ atTime b (4*n+1) 2 ∧
      atTime b (4*n+2) 0 ∧ atTime b (4*n+3) 2 := by
  have u := (returnsIff b).mp r
  have central (s : Int) (e : b = scalar s) : False := by
    apply (orderIff _ _).mp visible
    rw [e,scalar_left,right_scalar]
  rcases (profiles b u).2 with h|h|p
  · exact (central _ h).elim
  · exact (central _ h).elim
  apply (firstSample b u).mp
  have h := twice u 1
  rw [p.1] at h
  exact h

theorem possible : Returns j ∧ SeesTurn i j ∧ ¬ Returns B ∧ SeesTurn A B ∧
    Returns (scalar 1) ∧ ¬ SeesTurn i (scalar 1) := by
  refine ⟨(returnsIff _).mpr rfl, (orderIff _ _).mpr ?_, ?_, (orderIff _ _).mpr ?_,
    (returnsIff _).mpr rfl,fun h => h rfl⟩
  · exact fun h => neg_one_ne_one (R := Int) (congrArg Q.z h)
  · exact fun h => (show (5 : Int) ≠ 1 from by decide) ((returnsIff B).mp h)
  · exact fun h => (show (-4 : Int) ≠ 4 from by decide) (congrArg Q.z h)

end SpinProbe.Slit
#print axioms SpinProbe.Slit.returnsIff
#print axioms SpinProbe.Slit.orderIff
#print axioms SpinProbe.Slit.forced
#print axioms SpinProbe.Slit.possible

/-! ### The phase of a turn without a unit or recurrence assumption

The original faithful integer representation grows in norm. Its two
orders remain distinguishable. Isolate the unique component orthogonal
to the center, and read only the phase of that component. For p ≠ 0
the equation for c below means c = Re(p)/|p|. The sign condition removes
the extraneous root introduced by squaring. No irrational division is
needed for the phases reached here. This is a different observation
from taking the unscaled norm of the sum of unequal amplitudes.
-/
namespace SpinProbe.Slit
open N N.Category N.Source FTN FTN.Hamilton FTN.Hamilton.Scalar
open FTN.Hamilton.OrderedScalar FTN.Chains ToN.Motion

def Contrast (p : Q Int) (c : Int) :=
  norm p ≠ 0 ∧ (c*c)*norm p = p.w*p.w ∧ nonneg (c*p.w)

theorem contrastUnique {p : Q Int} {c d : Int}
    (a : Contrast p c) (b : Contrast p d) : c = d := by
  have sq := Exact.cancelFactor a.1
    ((mul_comm _ _).trans (a.2.1.trans (b.2.1.symm.trans (mul_comm _ _))))
  have z : (c + -d)*(c+d) = 0 := by
    rw [add_mul, mul_add, neg_mul, mul_add, mul_comm d c, sq, add_comm (c*d), add_neg]
  rcases domain z with k|k
  · exact cancel ((add_comm _ _).trans (k.trans (neg_add_self d).symm))
  · have van := pointed a.2.2 b.2.2 (by rw [← add_mul,k,zero_mul])
    have annihilated : c = 0 := by
      rcases domain van with h|h
      · exact h
      · have e := a.2.1
        rw [h,zero_mul] at e
        exact (domain ((domain e).resolve_right a.1)).elim id id
    rw [annihilated,zero_add] at k
    exact annihilated.trans k.symm

theorem rescale {q : Q Int} {c s : Int} (h : Contrast q c) (p : Positive s) :
    Contrast (scale s q) c := by
  unfold Contrast
  rw [Exact.scaleNorm]
  refine ⟨fun e => (domain e).elim (positive_product p p).2 h.1,?_,?_⟩
  · change _ = (s*q.w)*(s*q.w)
    rw [mul_left_comm, h.2.1, mul_assoc s s, ← mul_assoc s q.w, mul_left_comm (s*q.w) s]
  · change nonneg (c*(s*q.w))
    rw [mul_left_comm]
    exact product p.1 h.2.2

private theorem square {b : Q Int} (pure : b.w = 0) : mul b b = scalar (-norm b) := by
  have eq : conj b = neg b := by
    exact Q.eq (by change b.w = -b.w; rw [pure,neg_zero]) rfl rfl rfl
  have e := product_conj b
  rw [eq,carrySign] at e
  have f := congrArg neg e
  exact (Q.eq (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _)).symm.trans f

theorem halfTurn {b : Q Int} (pure : b.w = 0) (t : Nat) :
    phase b (t+2) = scale (-norm b) (phase b t) := by
  change mul b (mul b (phase b t)) = _
  rw [← associative,square pure,scalar_left]

theorem contrastCycle {b : Q Int} (pure : b.w = 0) (nz : b ≠ scalar 0) (n : Nat) :
    Contrast (phase b (4*n)) 1 ∧ Contrast (phase b (4*n+1)) 0 ∧
    Contrast (phase b (4*n+2)) (-1) ∧ Contrast (phase b (4*n+3)) 0 := by
  have pos := norm_pos nz
  have half {q : Q Int} {c} (h : Contrast q c) : Contrast (scale (-norm b) q) (-c) := by
    have e := rescale h pos
    unfold Contrast at e ⊢
    rw [Exact.scaleNorm] at e ⊢
    dsimp only [scale] at e ⊢
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg,
      neg_mul,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
    exact e
  have next (t : Nat) {c} (h : Contrast (phase b t) c) :
      Contrast (phase b (t+2)) (-c) := by rw [halfTurn pure]; exact half h
  have block (r : Nat) {c} (h : Contrast (phase b r) c) :
      Contrast (phase b (4*n+r)) c := by
    induction n with
    | zero => rw [Nat.mul_zero,Nat.zero_add]; exact h
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_right_comm]
      have e := next _ (next _ ih)
      rw [neg_neg] at e
      exact e
  have start : Contrast (phase b 0) 1 := ⟨one_ne_zero,rfl,(one_pos (R := Int)).1⟩
  have turn : Contrast (phase b 1) 0 := by
    have e : phase b 1 = b :=
      (right_scalar _ _).trans (Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _))
    rw [e]
    refine ⟨pos.2,?_,?_⟩
    · rw [pure,zero_mul,zero_mul]
    · rw [zero_mul]; exact sq_nonneg (0 : Int)
  exact ⟨block 0 start,block 1 turn,block 2 (next 0 start),block 3 (next 1 turn)⟩
end SpinProbe.Slit
#print axioms SpinProbe.Slit.contrastUnique
#print axioms SpinProbe.Slit.rescale
#print axioms SpinProbe.Slit.halfTurn
#print axioms SpinProbe.Slit.contrastCycle

namespace SpinProbe.Slit
open N N.Category N.Source FTN FTN.Hamilton FTN.Hamilton.Scalar FTN.Chains ToN.Motion

def Balanced (b : Q Int) (tree : Category) (n : Int) :=
  ∃ x y, ∃ h : Chain x, ∃ g : Chain y, tree = parallel x y ∧
    ∃ c, Contrast (relative (value i b y g) (value i b x h)) c ∧ n = 2*(1+c)

theorem determined {b x n m} (p : Balanced b x n) (q : Balanced b x m) : n = m := by
  obtain ⟨r,s,h,g,rfl,c,l,rfl⟩ := p
  obtain ⟨t,u,a,d,e,z,k,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := parallel.inj e
  rw [contrastUnique l k]

-- When both arms are unit length this coincides with the earlier sum.
theorem unitAgreement {p q : Q Int} (u : norm p = 1) (v : norm q = 1) :
    Contrast (relative q p) (relative q p).w ∧
      intensity p q = 2*(1+(relative q p).w) := by
  have n : norm (relative q p) = 1 := by
    have m : norm (conj p) = norm p := by
      conv => lhs; simp only [norm,dot,conj,neg_mul,mul_neg,neg_neg]
      rfl
    rw [relative,multiplicative,m,u,v,mul_one]
  refine ⟨⟨fun h => one_ne_zero (n.symm.trans h),?_,OrderedScalar.sq_nonneg _⟩,?_⟩
  · rw [n,mul_one]
  have e := variation p q 1
  have unit : scale 1 q = q := Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  rw [unit,u,v,dot_conj,one_mul,one_mul,one_mul,add_comm _ (1:Int), ← add_assoc] at e
  rw [intensity,e,mul_add,mul_one]
  rfl

theorem twoPaths {b : Q Int} (t : Nat) {c} (h : Contrast (phase b t) c) :
    Balanced b (act (advance t m_identities) construct) (2*(1+c)) ∧
    Balanced b (advance t m_before) 4 := by
  have p := (norm_pos (fun e => h.1 ((definite _).mpr e) : phase b t ≠ scalar 0))
  have eq : phase b (2*t) = mul (phase b t) (phase b t) := by
    have e := (addition t t).trans (congrArg numeral (Nat.two_mul t).symm)
    have same {x y} (u : Chain x) (v : Chain y) (j : x = y) :
        value i b x u = value i b y v := by cases j; rfl
    exact (same _ _ e.symm).trans (valueAct i b (chain t) (chain t))
  constructor
  · refine ⟨_,_,chain t,chain (2*t),(counts t).1,c,?_,rfl⟩
    change Contrast (mul (phase b (2*t)) (conj (phase b t))) c
    rw [eq,associative,product_conj,right_scalar]
    exact rescale h p
  · refine ⟨_,_,chain t,chain t,(counts t).2,1,?_,rfl⟩
    rw [relative,product_conj]
    have z : Contrast (scalar 1) 1 := ⟨one_ne_zero,rfl,(one_pos (R := Int)).1⟩
    have left : scale (norm (phase b t)) (scalar 1) = scalar (norm (phase b t)) :=
      Q.eq (mul_one _) (mul_zero _) (mul_zero _) (mul_zero _)
    exact left ▸ rescale z p

def Pattern (d : Q Int) :=
  ∀ n : Nat,
    let run := fun t => Balanced d (act (advance t m_identities) construct)
    run (4*n) 4 ∧ run (4*n+1) 2 ∧ run (4*n+2) 0 ∧ run (4*n+3) 2 ∧
    ∀ t : Nat, Balanced d (advance t m_before) 4

theorem allPure {d : Q Int} (pure : d.w = 0) (nz : d ≠ scalar 0) : Pattern d := by
  intro n
  obtain ⟨p,q,r,s⟩ := contrastCycle pure nz n
  refine ⟨(twoPaths _ p).1,(twoPaths _ q).1,(twoPaths _ r).1,(twoPaths _ s).1,?_⟩
  intro t
  obtain ⟨a,k,h,rfl⟩ := splitFour t
  obtain ⟨p,q,r,s⟩ := contrastCycle pure nz a
  match k with
  | 0 => exact (twoPaths _ p).2
  | 1 => exact (twoPaths _ q).2
  | 2 => exact (twoPaths _ r).2
  | 3 => exact (twoPaths _ s).2
  | k+4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 k) h).elim

-- The direction is singled out by the center and its orthogonal
-- complement. The discarded part commutes with every incoming chain.
theorem invariant {a b : Q Int} (faith : Faithful a b) (c d : Q Int)
    (center : Axes.Central c) (orth : ∀ p, Axes.Central p → dot d p = 0)
    (split : add c d = b) :
    (∀ p, delta d p = delta b p) ∧ Pattern d := by
  have dec := ((ToN.theory.{0}).split b c d).mp
    ⟨center,(Axes.orthogonal d).mpr orth,split⟩
  have pure := (Axes.kernel d).mp ((Axes.orthogonal d).mpr orth)
  have eq (p) : delta d p = delta b p := by
    rw [commuteDiff,commuteDiff,dec.2]
    rfl
  refine ⟨eq,allPure pure ?_⟩
  intro zero
  apply faithfulNormal faith
  apply (zeroDifference _ _).mpr
  have e : b = c := by
    rw [← split,zero]
    exact Q.eq (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  rw [e,center]

theorem canonical : Pattern (Axes.vector B) := by
  have d := (Axes.decomposition B (scalar B.w) (Axes.vector B)).mpr ⟨rfl,rfl⟩
  exact (invariant (a := A) (b := B) (fun h g => faithful h g) _ _ d.1
    ((Axes.orthogonal _).mp d.2.1) d.2.2).2

end SpinProbe.Slit
#print axioms SpinProbe.Slit.determined
#print axioms SpinProbe.Slit.unitAgreement
#print axioms SpinProbe.Slit.twoPaths
#print axioms SpinProbe.Slit.allPure
#print axioms SpinProbe.Slit.invariant
#print axioms SpinProbe.Slit.canonical

/-! ### Deriving the quadratic readout

89dc53f:physics/ToE/Slit.lean 152–163 and 282–301 obtains phase
invariance and additivity for orthogonal tags from squared norm. Reverse
the question. Require invariance under just the global sign change and
additivity for all orthogonal pairs. On the integral lattice this forces
the entire intensity up to one common choice of units.
-/
namespace SpinProbe.Detector
open FTN.Hamilton FTN.Hamilton.Scalar

structure Laws (E : Q Int → Int) : Prop where
  even : ∀ p, E (neg p) = E p
  separate : ∀ p q, dot p q = 0 → E (add p q) = E p + E q

variable {E : Q Int → Int}

private theorem plusRight (p q : Q Int) : dot p (neg q) = -dot p q := by
  rw [← FTN.Chains.sign, symmetric,dot_scale,neg_mul,one_mul,symmetric]

private theorem double (h : Laws E) {p q} (eq : norm p = norm q) (ortho : dot p q = 0) :
    E (add p p) = (E p + E q) + (E p + E q) := by
  have d : dot (add p q) (add p (neg q)) = 0 := by
    rw [dot_add, symmetric p, symmetric q, dot_add, dot_add, symmetric (neg q) p,
      symmetric (neg q) q, plusRight, plusRight,ortho,neg_zero,add_zero,zero_add]
    change norm p + -norm q = _
    rw [eq,add_neg]
  have sum : add (add p q) (add p (neg q)) = add p p := by
    apply Q.eq <;> dsimp only [add,neg] <;> rw [interchange,add_neg,add_zero]
  rw [← sum,h.separate _ _ d,h.separate _ _ ortho,
      h.separate _ _ (by rw [plusRight,ortho,neg_zero]),h.even]

-- Compare two decompositions of twice a third perpendicular axis.
private theorem equal (h : Laws E) (p q r : Q Int)
    (u : norm p = norm q) (v : norm p = norm r)
    (a : dot p q = 0) (b : dot p r = 0) : E q = E r := by
  have eq := (double h u a).symm.trans (double h v b)
  apply cancel (a := E p)
  apply Exact.cancelFactor (c := (two : Int)) two_pos.2
  rw [two,add_mul,add_mul,one_mul,one_mul]
  exact eq

private theorem coordinates (h : Laws E) (x : Int) :
    E ⟨0,x,0,0⟩ = E (scalar x) ∧ E ⟨0,0,x,0⟩ = E (scalar x) ∧
    E ⟨0,0,0,x⟩ = E (scalar x) := by
  have h₁ : norm (⟨0,x,0,0⟩ : Q Int) = norm (scalar x) := by
    conv => lhs; simp only [norm,dot,scalar,zero_mul,add_zero,zero_add]
    conv => rhs; simp only [norm,dot,scalar,zero_mul,add_zero,zero_add]
  have h₂ : norm (⟨0,0,x,0⟩ : Q Int) = norm (scalar x) := by
    conv => lhs; simp only [norm,dot,scalar,zero_mul,add_zero,zero_add]
    conv => rhs; simp only [norm,dot,scalar,zero_mul,add_zero,zero_add]
  have h₃ : norm (⟨0,0,0,x⟩ : Q Int) = norm (scalar x) := by
    conv => lhs; simp only [norm,dot,scalar,zero_mul,add_zero,zero_add]
    conv => rhs; simp only [norm,dot,scalar,zero_mul,add_zero,zero_add]
  refine ⟨equal h _ _ _ (h₂.trans h₁.symm) h₂ ?_ ?_,
    equal h _ _ _ (h₁.trans h₂.symm) h₁ ?_ ?_,equal h _ _ _ (h₁.trans h₃.symm) h₁ ?_ ?_⟩
  all_goals conv => lhs; simp only [dot,scalar,zero_mul,mul_zero,zero_add]

private theorem plane (h : Laws E) (x y : Int) :
    E ⟨x,y,0,0⟩ = E (scalar x) + E (scalar y) := by
  have k := h.separate (scalar x) ⟨0,y,0,0⟩ (by conv => lhs; simp only [dot,scalar,mul_zero,zero_mul,zero_add])
  rw [(coordinates h y).1] at k
  simp only [add,scalar,add_zero,zero_add] at k
  exact k

private theorem diagonal (h : Laws E) (x y : Int) :
    E (scalar (x+y)) + E (scalar (x + -y)) =
      (E (scalar x) + E (scalar y)) + (E (scalar x) + E (scalar y)) := by
  have d := h.separate ⟨x,-y,0,0⟩ ⟨y,x,0,0⟩ (by
    dsimp only [dot]
    rw [neg_mul,mul_comm y x,add_neg,zero_mul,zero_add,zero_add])
  have sign : E (scalar (-y)) = E (scalar y) := h.even (scalar y)
  have a : add (⟨x,-y,0,0⟩ : Q Int) ⟨y,x,0,0⟩ = ⟨x+y,x + -y,0,0⟩ :=
    Q.eq rfl (add_comm _ _) rfl rfl
  rw [a,plane h,plane h,plane h,sign,add_comm (E (scalar y))] at d
  exact d

theorem squares : Laws norm where
  even p := by
    conv => lhs; simp only [norm,dot,neg,neg_mul,mul_neg,neg_neg]
    rfl
  separate p q d := by
    unfold norm
    rw [dot_add,symmetric p,symmetric q,dot_add,dot_add,d,symmetric q p,d,add_zero,zero_add]

private theorem scalarValue (h : Laws E) (x : Int) :
    E (scalar x) = E (scalar 1) * norm (scalar x) := by
  have base (n : Nat) : E (scalar (Int.ofNat n)) = E (scalar 1) * norm (scalar (Int.ofNat n)) := by
    suffices ∀ k : Nat,
        (E (scalar (Int.ofNat k)) = E (scalar 1) * norm (scalar (Int.ofNat k))) ∧
        (E (scalar (Int.ofNat (k+1))) = E (scalar 1) * norm (scalar (Int.ofNat (k+1)))) from
      (this n).1
    intro k
    induction k with
    | zero =>
      have e := h.separate (scalar 0) (scalar 0) rfl
      have z : E (scalar 0) = 0 := cancel (e.symm.trans (add_zero _).symm)
      exact ⟨z.trans (mul_zero _).symm,(mul_one _).symm⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      let m := Int.ofNat k
      have e := diagonal h (m+1) 1
      have p := congrArg (E (scalar 1) * ·) (diagonal squares (m+1) 1)
      rw [add_assoc m 1 (-1),add_neg,add_zero] at e
      rw [add_assoc m 1 (-1),add_neg,add_zero,mul_add,mul_add,
        mul_add (E (scalar 1)) (norm _), show norm (scalar (1 : Int)) = 1 from rfl, mul_one (E (scalar 1))] at p
      have z : E (scalar m) = E (scalar 1) * norm (scalar m) := ih.1
      have w : E (scalar (m+1)) = E (scalar 1) * norm (scalar (m+1)) := ih.2
      rw [z,w] at e
      exact cancel ((add_comm _ _).trans (e.trans (p.symm.trans (add_comm _ _))))
  revert x
  refine FTN.Hamilton.Integer.signs (P := fun x => E (scalar x) = E (scalar 1) * norm (scalar x)) base ?_
  intro n
  change E (neg (scalar (Int.ofNat n))) = _ * norm (neg (scalar (Int.ofNat n)))
  rw [h.even,squares.even,base]

private theorem decompose (h : Laws E) (p : Q Int) :
    E p = (E (scalar p.w) + E (scalar p.x)) + (E (scalar p.y) + E (scalar p.z)) := by
  have k := h.separate ⟨0,0,p.y,0⟩ ⟨0,0,0,p.z⟩ (by conv => lhs; simp only [dot,mul_zero,zero_mul,zero_add])
  rw [(coordinates h p.y).2.1,(coordinates h p.z).2.2] at k
  have l := h.separate ⟨p.w,p.x,0,0⟩ ⟨0,0,p.y,p.z⟩ (by conv => lhs; simp only [dot,mul_zero,zero_mul,zero_add])
  rw [plane h] at l
  simp only [add,zero_add,add_zero] at k l
  exact l.trans (congrArg (_ + ·) k)

theorem forced (h : Laws E) (p : Q Int) : E p = E (scalar 1) * norm p := by
  rw [decompose h p,decompose squares p]
  conv => lhs; rw [scalarValue h p.w,scalarValue h p.x,scalarValue h p.y,scalarValue h p.z]
  rw [mul_add,mul_add,mul_add]

end SpinProbe.Detector
#print axioms SpinProbe.Detector.squares
#print axioms SpinProbe.Detector.forced

namespace SpinProbe.Detector
open FTN.Hamilton FTN.Hamilton.Scalar
theorem characterize (E : Q Int → Int) :
    Laws E ↔ ∀ p, E p = E (scalar 1) * norm p := by
  refine ⟨forced,fun h => ⟨?_,?_⟩⟩
  · intro p
    exact (h _).trans ((congrArg (_ * ·) (squares.even p)).trans (h p).symm)
  · intro p q o
    exact (h _).trans ((congrArg (_ * ·) (squares.separate p q o)).trans
      ((mul_add _ _ _).trans (congr (congrArg (· + ·) (h p).symm) (h q).symm)))

-- The signed first coordinate loses sign invariance. Its square loses
-- additivity on a pair of orthogonal diagonals. Both read 1 at 1.
theorem independent :
    (∃ E : Q Int → Int, E (scalar 1) = 1 ∧
      (∀ p q, dot p q = 0 → E (add p q) = E p + E q) ∧ ¬ Laws E) ∧
    (∃ E : Q Int → Int, E (scalar 1) = 1 ∧
      (∀ p, E (neg p) = E p) ∧ ¬ Laws E) := by
  refine ⟨⟨Q.w,rfl,fun _ _ _ => rfl,fun h => neg_one_ne_one (R := Int) (h.even (scalar 1))⟩,
    ⟨fun p => p.w*p.w,rfl,?_,?_⟩⟩
  · intro p; change -p.w * -p.w = _; rw [neg_mul,mul_neg,neg_neg]
  · exact fun h => (show (4:Int) ≠ 2 from by decide)
      (h.separate ⟨1,1,0,0⟩ ⟨1,-1,0,0⟩ rfl)

open N N.Category N.Source FTN.Chains
def Measured (E : Q Int → Int) (a b : Q Int) (tree : Category) (n : Int) :=
  ∃ x y, ∃ h : Chain x, ∃ g : Chain y, tree = parallel x y ∧
    E (add (value a b x h) (value a b y g)) = n

theorem unique {E a b tree n m} (p : Measured E a b tree n)
    (q : Measured E a b tree m) : n = m := by
  obtain ⟨x,y,h,g,rfl,rfl⟩ := p
  obtain ⟨z,w,u,v,k,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := parallel.inj k
  rfl

theorem calibrate {E : Q Int → Int} (laws : Laws E) {b t n}
    (h : Slit.atTime b t n) (a : Q Int) :
    Measured E a b (act (advance t m_identities) construct) (E (scalar 1) * n) := by
  obtain ⟨x,y,p,q,e,k⟩ := h
  obtain ⟨rfl,rfl⟩ := parallel.inj (e.symm.trans (Slit.counts t).1)
  have phase (s) : value a b _ (Slit.chain s) = Slit.phase b s := by
    induction s with
    | zero => rfl
    | succ _ ih => exact congrArg (mul b) ih
  refine ⟨_,_,Slit.chain t,Slit.chain (2*t),e,?_⟩
  rw [forced laws,phase,phase,k.symm]
  rfl

end SpinProbe.Detector
#print axioms SpinProbe.Detector.characterize
#print axioms SpinProbe.Detector.independent
#print axioms SpinProbe.Detector.unique
#print axioms SpinProbe.Detector.calibrate

/-! ### Fixing the common multiplier by interaction

Compare successive interactions by the product of their readings.
A nonzero multiplicative detector cannot distinguish opposite unit
signs because −1 is itself the square of an axis. This selects the
coefficient of the squared norm without normalizing any individual input.
-/
namespace SpinProbe.Detector
open FTN.Hamilton FTN.Hamilton.Scalar

structure Factors (E : Q Int → Int) : Prop where
  responds : ∃ x, E x ≠ 0
  serial : ∀ p q, E (mul p q) = E p * E q
  separate : ∀ p q, dot p q = 0 → E (add p q) = E p + E q

theorem normalized {E} (h : Factors E) : E (scalar 1) = 1 := by
  obtain ⟨p,nz⟩ := h.responds
  have right : mul p (scalar 1) = p :=
    (right_scalar _ _).trans (Q.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _))
  exact Exact.cancelFactor nz
    ((h.serial p (scalar 1)).symm.trans ((congrArg E right).trans (mul_one _).symm))

theorem signFree {E} (h : Factors E) : Laws E := by
  have one := normalized h
  have sq : E (scalar (-1)) * E (scalar (-1)) = 1 :=
    (h.serial _ _).symm.trans one
  have axis : E (scalar (-1)) = E i * E i := h.serial i i
  have same : E (scalar (-1)) = 1 := by
    rcases Exact.intUnit sq with u|u
    · exact u
    have nn : OrderedScalar.nonneg (E (scalar (-1))) := axis.symm ▸ OrderedScalar.sq_nonneg _
    exact False.elim (one_ne_zero (OrderedScalar.pointed one_pos.1 nn
      ((congrArg (1 + ·) u).trans (add_neg _))))
  refine ⟨?_,h.separate⟩
  intro p
  rw [← FTN.Chains.sign,← scalar_left,h.serial,same,one_mul]

theorem exactLaw (E : Q Int → Int) : Factors E ↔ ∀ p, E p = norm p := by
  constructor
  · intro h p
    rw [forced (signFree h),normalized h,one_mul]
  · intro h
    refine ⟨⟨scalar 1,fun e => (one_ne_zero (R := Int)) ((h _).symm.trans e)⟩,?_,?_⟩
    · intro p q; rw [h,h,h,multiplicative]
    · intro p q d; rw [h,h,h,squares.separate p q d]

theorem instanceNorm : Factors norm := (exactLaw norm).mpr (fun _ => rfl)

end SpinProbe.Detector
#print axioms SpinProbe.Detector.normalized
#print axioms SpinProbe.Detector.signFree
#print axioms SpinProbe.Detector.exactLaw
#print axioms SpinProbe.Detector.instanceNorm

/-! ### A simultaneous test, without choosing coordinates or amplitude units

Let the projected clock come back to its starting value at least once,
while retaining the distinction between the two branches of firstTurn.
Use any detector satisfying global sign symmetry and orthogonal addition.
The N order, time of the dark readings and ratios between readings agree
across every implementation with those properties. Multiplying every
reading by the same constant remains possible.
-/
namespace SpinProbe
open N N.Category N.Source FTN.Hamilton FTN.Hamilton.Scalar FTN.Chains
open Slit Detector

theorem implementation {f run} (clock : Futures.Elementary f)
    (execution : Futures.Reference.Execution run) {a b : Q Int}
    (returns : Returns b) (turn : SeesTurn a b)
    {E} (laws : Laws E) (responsive : E (scalar 1) ≠ 0) (s t : Nat) :
    let k := E (scalar 1)
    let read := fun n => Measured E a b (run (history f n m_identities) construct)
    (FTN.Edge s t ↔ Futures.Settles (history f s m_identities) (history f t m_identities)) ∧
    (read t 0 ↔ ∃ n, t = 4*n+2) ∧
    Measured E a b (history f t (run m_identities construct)) (k*4) ∧
    ∀ n, read (4*n) (k*4) ∧ read (4*n+1) (k*2) ∧ read (4*n+2) 0 ∧ read (4*n+3) (k*2) := by
  have eq (n x) : history f n x = advance n x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history,ih,((ToN.theory.{0}).compass clock.1).mp clock]; rfl
  let k := E (scalar 1)
  let read := fun n => Measured E a b (run (history f n m_identities) construct)
  have block (n : Nat) :
      read (4*n) (k*4) ∧ read (4*n+1) (k*2) ∧ read (4*n+2) 0 ∧ read (4*n+3) (k*2) := by
    obtain ⟨p,q,r,w⟩ := Slit.forced returns turn n
    have get {m z} (h : atTime b m z) : read m (k*z) := by
      unfold read
      rw [eq,(ToN.theory.{0}).execution execution]
      exact calibrate laws h a
    exact ⟨get p,get q,(mul_zero k) ▸ get r,get w⟩
  refine ⟨(theory clock execution s t).1,?_,?_,block⟩
  · constructor
    · intro h
      have pos {m n} (p : read m (k*n)) (z : read m 0) : n = 0 :=
        (OrderedScalar.domain (Detector.unique p z)).resolve_left responsive
      obtain ⟨n,r,lt,e⟩ := Slit.splitFour t
      change read t 0 at h
      rw [e] at h ⊢
      obtain ⟨l,u,_,v⟩ := block n
      match r with
      | 0 => cases pos l h
      | 1 => cases pos u h
      | 2 => exact ⟨n,rfl⟩
      | 3 => cases pos v h
      | d+4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 d) lt).elim
    · rintro ⟨n,rfl⟩; exact (block n).2.2.1
  · rw [eq,(ToN.theory.{0}).execution execution]
    have u := (returnsIff b).mp returns
    have one : value a b _ (Slit.chain t) = phase b t := by
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg (mul b) ih
    refine ⟨_,_,Slit.chain t,Slit.chain t,(counts t).2,?_⟩
    have h := once u t
    obtain ⟨x,y,p,q,r,w⟩ := h
    obtain ⟨rfl,rfl⟩ := parallel.inj (r.symm.trans (counts t).2)
    rw [Detector.forced laws, one]
    exact congrArg (_ * ·) w

-- Existence of a common implementation with a nonzero calibration.
theorem exampleModel :
    Futures.Elementary τ ∧ Futures.Reference.Execution act ∧
    Returns j ∧ SeesTurn i j ∧ Laws norm ∧ norm (scalar (1 : Int)) ≠ 0 :=
  ⟨realized.1,realized.2,possible.1,possible.2.1,squares,one_ne_zero⟩

end SpinProbe
#print axioms SpinProbe.implementation
#print axioms SpinProbe.exampleModel

/-! ### Finite observations

A finite instrument need only be able to report the clock outputs
within a bounded nonnegative integer range. This does not require its
internal state to repeat. The two orders at the lift must still be
distinguished in its quaternion input, before intensity is taken.
-/
namespace SpinProbe.Slit
open N N.Category N.Source FTN FTN.Hamilton FTN.Hamilton.Scalar

def Bounded (E : Q Int → Int) (b : Q Int) :=
  ∃ K : Nat, ∀ t, ∃ n ≤ K, E (phase b t) = Int.ofNat n

private theorem growth {b : Q Int} {m : Nat} (e : norm b = Int.ofNat m) (large : 2 ≤ m)
    (t : Nat) : ∃ n : Nat, t < n ∧ norm (phase b t) = Int.ofNat n := by
  induction t with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ t ih =>
    obtain ⟨n,lt,v⟩ := ih
    refine ⟨m*n,?_,?_⟩
    · have p : n+1 ≤ 2*n :=
        Nat.le_trans (Nat.add_le_add_left (Nat.lt_of_le_of_lt (Nat.zero_le t) lt) n)
          (Nat.le_of_eq (Nat.two_mul n).symm)
      exact Nat.lt_of_le_of_lt lt (Nat.le_trans p (Nat.mul_le_mul_right _ large))
    · change norm (mul b (phase b t)) = _
      rw [multiplicative,e,v]
      rfl

theorem boundedIff {a b : Q Int} (visible : SeesTurn a b) {E}
    (response : Detector.Factors E) : Bounded E b ↔ norm b = 1 := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨m,e⟩ := norm_nonneg b
    match m with
    | 0 =>
      have z := (definite _).mp e
      apply False.elim
      apply (orderIff a b).mp visible
      rw [z,scalar_left,right_scalar]
    | 1 => exact e
    | k+2 =>
      obtain ⟨n,lt,p⟩ := growth e (Nat.le_add_left _ _) K
      obtain ⟨l,le,q⟩ := h K
      rw [(Detector.exactLaw E).mp response,p] at q
      exact (Nat.not_le_of_lt lt ((Int.ofNat.inj q).symm ▸ le)).elim
  · intro u
    exact ⟨1,fun t => ⟨1,Nat.le_refl _,((Detector.exactLaw E).mp response _).trans (unitPhase u t)⟩⟩

end SpinProbe.Slit
#print axioms SpinProbe.Slit.boundedIff

namespace SpinProbe
open N N.Category N.Source FTN.Hamilton FTN.Hamilton.Scalar Slit Detector

theorem finiteObservation {f run} (clock : Futures.Elementary f)
    (execution : Futures.Reference.Execution run) {a b : Q Int} (turn : SeesTurn a b)
    {E} (response : Factors E) (bounded : Bounded E b) (s t : Nat) :
    let read := fun n => Measured E a b (run (history f n m_identities) construct)
    (FTN.Edge s t ↔ Futures.Settles (history f s m_identities) (history f t m_identities)) ∧
    (read t 0 ↔ ∃ n, t = 4*n+2) ∧
    Measured E a b (history f t (run m_identities construct)) 4 ∧
    ∀ n, read (4*n) 4 ∧ read (4*n+1) 2 ∧ read (4*n+2) 0 ∧ read (4*n+3) 2 := by
  have r := (returnsIff b).mpr ((boundedIff turn response).mp bounded)
  have h := implementation clock execution r turn (signFree response)
    (fun z => one_ne_zero ((normalized response).symm.trans z)) s t
  dsimp only at h
  rw [normalized response] at h
  exact h

theorem finiteModel : SeesTurn i j ∧ Factors norm ∧ Bounded norm j :=
  ⟨possible.2.1,instanceNorm,(boundedIff possible.2.1 instanceNorm).mpr rfl⟩

end SpinProbe
#print axioms SpinProbe.finiteObservation
#print axioms SpinProbe.finiteModel

/-! ## Universal properties of the original polarized evidence -/
/- 09af003:nc/demos/n_theory_script_N_algebra.n:94–141 gives projections
   and pairing. Here uniqueness is pointwise on both halves of a morphism.
   No equality of functions is needed. -/
namespace Origin
open FTN.Chu
universe u
variable {W X Y P : Object.{u}}

def Same (f g : Hom W X) : Prop :=
  (∀ p, f.forward p = g.forward p) ∧ (∀ n, f.backward n = g.backward n)

def fstMap (X Y : Object.{u}) : Hom (tensor X Y) X :=
  ⟨Prod.fst, Sum.inl, fun _ _ => rfl⟩
def sndMap (X Y : Object.{u}) : Hom (tensor X Y) Y :=
  ⟨Prod.snd, Sum.inr, fun _ _ => rfl⟩
def fork (f : Hom W X) (g : Hom W Y) : Hom W (tensor X Y) :=
  ⟨fun w => (f.forward w, g.forward w), Sum.elim f.backward g.backward,
   fun w r => by cases r with
     | inl a => exact f.exchange w a
     | inr b => exact g.exchange w b⟩

def Solves (l : Hom P X) (r : Hom P Y) (f : Hom W X) (g : Hom W Y)
    (h : Hom W P) : Prop := Same (compose h l) f ∧ Same (compose h r) g

def Test (l : Hom P X) (r : Hom P Y) (Z : Object.{u}) : Prop :=
  ∀ (f : Hom Z X) (g : Hom Z Y), ∃ h : Hom Z P,
    Solves l r f g h ∧ ∀ k, Solves l r f g k → Same h k

def positive (A : Type u) : Object.{u} := ⟨A, PEmpty, fun _ e => nomatch e⟩
def negative (A : Type u) : Object.{u} := dual (positive A)


-- Split the task into producing a joint answer and detecting duplicates.
-- A supplied pairing program is data, so no choice is used to select lifts.
structure Probe (l : Hom P X) (r : Hom P Y) (Z : Object.{u}) where
  lift : Hom Z X → Hom Z Y → Hom Z P
  solves : ∀ f g, Solves l r f g (lift f g)
  detects : ∀ a b : Hom Z P, Same (compose a l) (compose b l) →
    Same (compose a r) (compose b r) → Same a b

def point (x : X.Pos) : Hom truth X :=
  ⟨fun _ => x, fun n => (X.clash x n).elim, fun _ n => (X.clash x n).elim⟩

def back {A : Type u} (f : X.Neg → A) : Hom (negative A) X :=
  ⟨PEmpty.elim, f, fun e => PEmpty.elim e⟩

theorem uniqueTest {l : Hom P X} {r : Hom P Y} (p : Probe l r W) : Test l r W := by
  intro f g
  refine ⟨p.lift f g,p.solves f g,?_⟩
  intro k h
  have join {A B : Object.{u}} {a b c : Hom A B} (e : Same a c) (t : Same b c) :
      Same a b := ⟨fun w => (e.1 w).trans (t.1 w).symm, fun n => (e.2 n).trans (t.2 n).symm⟩
  exact p.detects _ _ (join (p.solves f g).1 h.1) (join (p.solves f g).2 h.2)

def tensorProbe (X Y Z : Object.{u}) : Probe (fstMap X Y) (sndMap X Y) Z where
  lift := fork
  solves _ _ := ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  detects a b h k :=
    ⟨fun z => Prod.ext (h.1 z) (k.1 z), fun n => by
      cases n with
      | inl x => exact h.2 x
      | inr y => exact k.2 y⟩

variable {l : Hom P X} {r : Hom P Y}

def allProbes (p : Probe l r truth)
    (n : Probe l r (negative (X.Neg ⊕ Y.Neg)))
    (d : Probe l r (negative P.Neg)) (Z : Object.{u}) : Probe l r Z where
  lift f g :=
    ⟨fun z => (p.lift (point (f.forward z)) (point (g.forward z))).forward PUnit.unit,
     fun q => Sum.elim f.backward g.backward
       ((n.lift (back Sum.inl) (back Sum.inr)).backward q),
     fun z q => (P.clash
       ((p.lift (point (f.forward z)) (point (g.forward z))).forward PUnit.unit) q).elim⟩
  solves f g := by
    have hn := n.solves (back Sum.inl) (back Sum.inr)
    exact ⟨⟨fun z => (p.solves (point (f.forward z)) (point (g.forward z))).1.1 PUnit.unit,
      fun x => congrArg (Sum.elim f.backward g.backward) (hn.1.2 x)⟩,
      ⟨fun z => (p.solves (point (f.forward z)) (point (g.forward z))).2.1 PUnit.unit,
      fun y => congrArg (Sum.elim f.backward g.backward) (hn.2.2 y)⟩⟩
  detects a b h k := by
    constructor
    · intro z
      exact (p.detects (point (a.forward z)) (point (b.forward z))
        ⟨fun _ => h.1 z,fun q => (Z.clash z (a.backward (l.backward q))).elim⟩
        ⟨fun _ => k.1 z,fun q => (Z.clash z (a.backward (r.backward q))).elim⟩).1 PUnit.unit
    · let e := n.lift (back Sum.inl) (back Sum.inr)
      have hn := n.solves (back Sum.inl) (back Sum.inr)
      let reassemble : P.Neg → P.Neg := fun q => Sum.elim l.backward r.backward (e.backward q)
      have round := (d.detects (back reassemble) (back id)
        ⟨fun z => PEmpty.elim z, fun x => congrArg (Sum.elim l.backward r.backward) (hn.1.2 x)⟩
        ⟨fun z => PEmpty.elim z, fun y => congrArg (Sum.elim l.backward r.backward) (hn.2.2 y)⟩).2
      intro q
      have eq : reassemble q = q := round q
      change a.backward q = b.backward q
      rw [← eq]
      unfold reassemble
      cases e.backward q with
      | inl x => exact h.2 x
      | inr y => exact k.2 y

abbrev Three (l : Hom P X) (r : Hom P Y) :=
  Probe l r truth × Probe l r (negative (X.Neg ⊕ Y.Neg)) × Probe l r (negative P.Neg)

theorem threeIff : Nonempty (Three l r) ↔ Nonempty (∀ Z : Object.{u}, Probe l r Z) :=
  ⟨fun ⟨p,n,d⟩ => ⟨allProbes p n d⟩, fun ⟨h⟩ => ⟨h _, h _, h _⟩⟩

def recover (s : Three l r) : Iso P (tensor X Y) := by
  let h := allProbes s.1 s.2.1 s.2.2
  let g := (h (tensor X Y)).lift (fstMap X Y) (sndMap X Y)
  have e := (h (tensor X Y)).solves (fstMap X Y) (sndMap X Y)
  have a := (h P).detects (compose (fork l r) g) (identity P)
    ⟨fun p => e.1.1 ((fork l r).forward p), fun x => congrArg (fork l r).backward (e.1.2 x)⟩
    ⟨fun p => e.2.1 ((fork l r).forward p), fun y => congrArg (fork l r).backward (e.2.2 y)⟩
  have b := (tensorProbe X Y _).detects (compose g (fork l r)) (identity _) e.1 e.2
  exact ⟨fork l r, g, a.1, b.1, a.2, b.2⟩

def dualIso {A B : Object.{u}} (e : Iso A B) : Iso (dual A) (dual B) :=
  ⟨transpose e.inv, transpose e.toHom, e.negLeft, e.negRight, e.posLeft, e.posRight⟩

-- Only demand a product by tests, never by a carrier equation.
def ProductOf (P X Y : Object.{u}) := ∃ (l : Hom P X) (r : Hom P Y), Nonempty (Three l r)

theorem forced (p : Readings.{u} → Readings.{u} → Readings.{u})
    (first : ∀ x y, ProductOf (p x y).1 x.1 y.1)
    (flip : ∀ x y, reverseReadings (p x y) = p (reverseReadings x) (reverseReadings y))
    (x y : Readings.{u}) :
    Nonempty (Iso (p x y).1 (readParallel x y).1) ∧
    Nonempty (Iso (p x y).2 (readParallel x y).2) := by
  obtain ⟨_,_,⟨a⟩⟩ := first x y
  have rev := first (reverseReadings x) (reverseReadings y)
  rw [← flip] at rev
  obtain ⟨_,_,⟨b⟩⟩ := rev
  exact ⟨⟨recover a⟩, ⟨dualIso (recover b)⟩⟩

theorem realizes (x y : Readings.{u}) :
    ProductOf (readParallel x y).1 x.1 y.1 :=
  ⟨fstMap _ _,sndMap _ _,threeIff.mpr ⟨tensorProbe _ _⟩⟩
end Origin
#print axioms Origin.uniqueTest
#print axioms Origin.threeIff
#print axioms Origin.forced
#print axioms Origin.realizes

namespace Origin
open FTN.Chu
-- Independence, already in the smallest universe.
def T := truth.{0}
def F := dual T
def terminate (P : Object.{0}) : Hom P T :=
  ⟨fun _ => PUnit.unit, PEmpty.elim, fun _ r => PEmpty.elim r⟩

-- Extra positive point. Neither negative probe sees it.
def extra := positive Bool
def blankProbe (A : Type) : Probe (terminate extra) (terminate extra) (negative A) where
  lift _ _ := back PEmpty.elim
  solves _ _ :=
    ⟨⟨fun z => PEmpty.elim z,fun n => PEmpty.elim n⟩,
     ⟨fun z => PEmpty.elim z,fun n => PEmpty.elim n⟩⟩
  detects _ _ _ _ := ⟨fun z => PEmpty.elim z,fun n => PEmpty.elim n⟩

theorem needPoint :
    let l := terminate extra
    Nonempty (Probe l l (negative (T.Neg ⊕ T.Neg))) ∧
    Nonempty (Probe l l (negative extra.Neg)) ∧ ¬ Nonempty (Probe l l T) := by
  refine ⟨⟨blankProbe _⟩,⟨blankProbe _⟩,?_⟩
  rintro ⟨p⟩
  have e : true = false := (p.detects (point true) (point false)
    ⟨fun _ => rfl, fun n => PEmpty.elim n⟩
    ⟨fun _ => rfl, fun n => PEmpty.elim n⟩).1 PUnit.unit
  cases e

def impossible {P Y : Object.{0}} (l : Hom P F) (r : Hom P Y) : Probe l r T where
  lift f := PEmpty.elim (f.forward PUnit.unit)
  solves f := PEmpty.elim (f.forward PUnit.unit)
  detects a := PEmpty.elim (l.forward (a.forward PUnit.unit))

-- The two negative branches have been identified.
def folded : Probe (identity F) (identity F) (negative F.Neg) where
  lift f _ := f
  solves _ _ :=
    ⟨⟨fun _ => rfl,fun _ => rfl⟩,
     ⟨fun z => PEmpty.elim z,fun _ => rfl⟩⟩
  detects _ _ h _ := h

theorem needSplit :
    let l := identity F
    Nonempty (Probe l l T) ∧ Nonempty (Probe l l (negative F.Neg)) ∧
    ¬ Nonempty (Probe l l (negative (F.Neg ⊕ F.Neg))) := by
  refine ⟨⟨impossible _ _⟩,⟨folded⟩,?_⟩
  rintro ⟨p⟩
  have e := p.solves (back Sum.inl) (back Sum.inr)
  have bad : (Sum.inl PUnit.unit : F.Neg ⊕ F.Neg) = Sum.inr PUnit.unit :=
    (e.1.2 PUnit.unit).symm.trans (e.2.2 PUnit.unit)
  cases bad

-- Extra negative point. Branch labels alone cannot detect it.
def duplicate := negative Bool
def leg : Hom duplicate F := back (fun _ => true)
private theorem uniqueLabel (a b : F.Neg ⊕ T.Neg) : a = b := by
  cases a with
  | inr z => exact PEmpty.elim z
  | inl _ =>
    cases b with
    | inr z => exact PEmpty.elim z
    | inl _ => rfl
def blind : Probe leg (terminate duplicate) (negative (F.Neg ⊕ T.Neg)) where
  lift _ _ := back (fun _ => Sum.inl PUnit.unit)
  solves _ _ := by
    refine ⟨⟨fun z => PEmpty.elim z, ?_⟩,⟨fun z => PEmpty.elim z, fun n => PEmpty.elim n⟩⟩
    intro x
    apply uniqueLabel
  detects _ _ _ _ := ⟨fun z => PEmpty.elim z, fun _ => uniqueLabel _ _⟩

theorem needDetect :
    let r := terminate duplicate
    Nonempty (Probe leg r T) ∧ Nonempty (Probe leg r (negative (F.Neg ⊕ T.Neg))) ∧
    ¬ Nonempty (Probe leg r (negative duplicate.Neg)) := by
  refine ⟨⟨impossible _ _⟩,⟨blind⟩,?_⟩
  rintro ⟨p⟩
  have e : true = false := (p.detects (back (fun _ => true)) (back id)
    ⟨fun z => PEmpty.elim z,fun _ => rfl⟩
    ⟨fun z => PEmpty.elim z,fun n => PEmpty.elim n⟩).2 false
  cases e
end Origin
#print axioms Origin.needPoint
#print axioms Origin.needSplit
#print axioms Origin.needDetect

namespace Origin
open FTN.Chu
universe u
-- Only examine two parallel pairs. All preservation requirements are up
-- to isomorphism. No global homomorphism on all operations is required.
theorem noSingle (read : N.Category → Object.{u})
    (yes : Nonempty (read .construct).Pos)
    (single : ∀ x y : (read .construct).Pos, x = y)
    (flip : ∀ x, Nonempty (Iso (read (N.dual x)) (dual (read x))))
    (both : ∀ x, ProductOf (read (.parallel x x)) (read x) (read x)) : False := by
  obtain ⟨t⟩ := yes
  obtain ⟨d⟩ := flip .construct
  obtain ⟨e⟩ := flip (.parallel .construct .construct)
  obtain ⟨_,_,⟨a⟩⟩ := both .construct
  obtain ⟨_,_,⟨b⟩⟩ := both .refute
  let pos := recover a
  let neg := recover b
  let q : (read .refute).Neg := d.toHom.backward t
  let L := neg.toHom.backward (Sum.inl q)
  let R := neg.toHom.backward (Sum.inr q)
  have unique (u v : (read (.parallel .construct .construct)).Pos) : u = v := by
    have h : pos.toHom.forward u = pos.toHom.forward v :=
      Prod.ext (single _ _) (single _ _)
    exact (pos.posLeft u).symm.trans ((congrArg pos.inv.forward h).trans (pos.posLeft v))
  have eq : L = R := (e.negLeft L).symm.trans
    ((congrArg e.toHom.backward (unique (e.inv.backward L) (e.inv.backward R))).trans
      (e.negLeft R))
  have bad : (Sum.inl q : (read .refute).Neg ⊕ (read .refute).Neg) = Sum.inr q :=
    (neg.negRight _).symm.trans ((congrArg neg.inv.backward eq).trans (neg.negRight _))
  cases bad
end Origin
#print axioms Origin.noSingle

/-! ### A strict old guard and a change of stored information

In d4e7889:verified_model/FTN.n 125–126 the gap is carried by a natural
witness. Its existence has an exact test on each current Compass orbit.
Once open, the guard is an isomorphism on Chu evidence. Evolution still
changes the stored tree, so this translation preserves order alone.
-/
namespace Origin.Stage
open N N.Category
universe u
section
open FTN.Chu

-- Current Chu semantics of the strict gate, with both round trips.
def dropGate {s t : Nat} (h : s < t) (X : Object.{u}) : Iso (later s t X) X :=
  ⟨⟨fun p => p.2, Sum.inr, fun _ _ => rfl⟩,
   ⟨withGap h X.Pos, readGap h X.Neg, fun p r => (X.clash p (readGap h X.Neg r)).elim⟩,
   fun _ => rfl, fun _ => rfl, gapRoundTrip h, fun _ => rfl⟩

def joinIso {X Y Z : Object.{u}} (a : Iso X Y) (b : Iso Y Z) : Iso X Z where
  toHom := compose a.toHom b.toHom
  inv := compose b.inv a.inv
  posLeft := by intro x; dsimp [compose]; rw [b.posLeft,a.posLeft]
  posRight := by intro x; dsimp [compose]; rw [a.posRight,b.posRight]
  negLeft := by intro x; dsimp [compose]; rw [b.negLeft,a.negLeft]
  negRight := by intro x; dsimp [compose]; rw [a.negRight,b.negRight]

theorem gateCannotTick (f : Category → Object.{u})
    (reflects : ∀ x y, Iso (f x) (f y) → x = y)
    (x : Category) {s t : Nat} (h : s < t) :
    ¬ Nonempty (Iso (f (τ x)) (later s t (f x))) :=
  fun ⟨e⟩ => noFixedPoint x (reflects _ _ (joinIso e (dropGate h _)))
end

end Origin.Stage
#print axioms Origin.Stage.gateCannotTick

namespace Origin.Stage
open N FTN.Chu
universe u
-- d4e7889 StageLT(s,t) stores g with succ (g + s) = t.
def Gap (s t : Nat) := {g : Nat // (g+s).succ = t}
theorem uniqueGap {s t} (a b : Gap s t) : a = b :=
  by
    have e := Nat.succ.inj (a.property.trans b.property.symm)
    have same := FTN.Arithmetic.addCancel ((Nat.add_comm s a.val).trans (e.trans (Nat.add_comm b.val s)))
    cases a; cases b; cases same; rfl

theorem gapOrder (s t : Nat) : Nonempty (Gap s t) ↔ s < t := by
  constructor
  · rintro ⟨⟨g,rfl⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  · intro h
    obtain ⟨g,hg⟩ := Nat.le.dest h
    exact ⟨⟨g, by rw [Nat.add_comm g s, ← Nat.succ_add]; exact hg⟩⟩

theorem oldToSettled (x : Category) (s t : Nat) :
    Nonempty (Gap s t) ↔ Futures.Settles (advance s x) (advance t x) :=
  (gapOrder s t).trans ((FTN.positiveGap s t).symm.trans (Futures.guard x s t))

def oldGate (s t : Nat) : Object.{u} :=
  ⟨ULift.{u} (Gap s t), ULift.{u} (Gap s t → Empty), fun p r => r.down p.down⟩

def oldDrop {s t : Nat} (g : Gap s t) (X : Object.{u}) :
    Iso (tensor (oldGate s t) X) X := by
  let back : (oldGate.{u} s t).Neg ⊕ X.Neg → X.Neg :=
    Sum.elim (fun r => (r.down g).elim) id
  refine ⟨⟨fun p => p.2, Sum.inr, fun _ _ => rfl⟩,
    ⟨fun p => (⟨g⟩,p), back, fun p r => (X.clash p (back r)).elim⟩,
    ?_, fun _ => rfl, ?_, fun _ => rfl⟩
  · rintro ⟨⟨k⟩,x⟩
    cases uniqueGap g k
    rfl
  · intro r
    cases r with
    | inl r => exact (r.down g).elim
    | inr => rfl

theorem oldGateCannotTick (f : Category → Object.{u})
    (reflects : ∀ x y, Iso (f x) (f y) → x = y)
    (x : Category) {s t : Nat} (g : Gap s t) :
    ¬ Nonempty (Iso (f (τ x)) (tensor (oldGate s t) (f x))) :=
  fun ⟨e⟩ => noFixedPoint x (reflects _ _ (joinIso e (oldDrop g _)))
end Origin.Stage
#print axioms Origin.Stage.gapOrder
#print axioms Origin.Stage.uniqueGap
#print axioms Origin.Stage.oldToSettled
#print axioms Origin.Stage.oldGateCannotTick

/-! ## Particle readings of the current trees

The three occupancy slots in 2d10bd5:physics/ToE/src/suite/charges.py
1–6 and 75–80 give 1,3,3,1. Use the remaining sign as sector and test
the doublets in weak.py 1–5. A species name here labels a charge and
colour pattern. A transition still needs a rule acting on that pattern.
See also d4e7889:world_model/lib/discrete_quantum_numbers.n 172–177.
-/
namespace Particle.Charge
open N N.Category N.Source

-- A chosen sector bit and three slot bits, in the order used by the bit patterns in `N.Source`.
structure State where
  h : Bool
  r : Bool
  g : Bool
  b : Bool
  deriving DecidableEq

local instance {P : State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ h r g b, P ⟨h,r,g,b⟩)
    ⟨fun f ⟨h,r,g,b⟩ => f h r g b, fun f h r g b => f ⟨h,r,g,b⟩⟩

def sector (h : Bool) : List State :=
  [false,true].flatMap fun r => [false,true].flatMap fun g =>
    [false,true].map fun b => ⟨h,r,g,b⟩

def states := sector false ++ sector true
def bit (b : Bool) : Category := if b then refute else construct
def tree (s : State) := parallel (parallel (bit s.h) (bit s.r)) (parallel (bit s.g) (bit s.b))

theorem hex : states.map tree =
    [«m_0₁₆»,«m_1₁₆»,«m_2₁₆»,«m_3₁₆»,«m_4₁₆»,«m_5₁₆»,«m_6₁₆»,«m_7₁₆»,
     «m_8₁₆»,«m_9₁₆»,«m_A₁₆»,«m_B₁₆»,«m_C₁₆»,«m_D₁₆»,«m_E₁₆»,«m_F₁₆»] := rfl

def anti (s : State) : State := ⟨!s.h,!s.r,!s.g,!s.b⟩
def partner (s : State) : State := {s with h := !s.h}
def count (s : State) := s.r.toNat + s.g.toNat + s.b.toNat
def thirds (s : State) : Int := Int.ofNat (count s) - Int.ofNat (3*s.h.toNat)

-- The minority position is a colour label. Uniform words carry no colour.
def colour (s : State) : Bool × Bool := (s.r != s.g, s.g != s.b)

theorem conjugation : ∀ s, act refute (tree s) = tree (anti s) ∧
    anti (anti s) = s ∧ thirds (anti s) = -thirds s := by decide

theorem pairing : ∀ s t, partner s = t ↔
    s.h ≠ t.h ∧ colour s = colour t ∧ (thirds s = thirds t + 3 ∨ thirds t = thirds s + 3) := by
  decide

-- Species in order of increasing raw occupancy in each sector.
inductive Species where
  | neutrino | antiDown | up | positron
  | electron | down | antiUp | antiNeutrino
  deriving DecidableEq

def name (s : State) : Species :=
  match s.h, count s with
  | false, 0 => .neutrino | false, 1 => .antiDown | false, 2 => .up | false, _ => .positron
  | true, 0 => .electron | true, 1 => .antiUp | true, 2 => .down | true, _ => .antiNeutrino

def spectrum := states.map (fun s => (name s, thirds s))
open Species in
theorem census : (∀ s, s ∈ states) ∧ (states.map tree).Nodup ∧
    spectrum = [(neutrino,0),(antiDown,1),(antiDown,1),(up,2),
      (antiDown,1),(up,2),(up,2),(positron,3),
      (electron,-3),(antiUp,-2),(antiUp,-2),(down,-1),
      (antiUp,-2),(down,-1),(down,-1),(antiNeutrino,0)] := by
  refine ⟨?_,by decide,rfl⟩
  rintro ⟨h,r,g,b⟩
  cases h <;> cases r <;> cases g <;> cases b <;>
    repeat' first | exact .head _ | apply List.Mem.tail

-- Fill one available slot in the first sector, leaving the others alone.
def raises (s t : State) :=
  s.h = false ∧ t.h = false ∧ count t = count s + 1 ∧
  (s.r → t.r) ∧ (s.g → t.g) ∧ (s.b → t.b)

def empty : State := ⟨false,false,false,false⟩
def full : State := ⟨false,true,true,true⟩

-- Equal increments need not be assigned a size. Normalize the endpoints.
theorem unique (q : State → Int) (d : Int) (zero : q empty = 0) (unit : q full = 3)
    (flip : ∀ s, q (anti s) = -q s) (step : ∀ s t, raises s t → q t = q s + d) :
    d = 1 ∧ ∀ s, q s = thirds s := by
  let a : State := ⟨false,true,false,false⟩
  let b : State := ⟨false,true,true,false⟩
  have e : d + d + d = 3 := by
    rw [step b full ⟨rfl,rfl,rfl,id,id,fun _ => rfl⟩, step a b ⟨rfl,rfl,rfl,id,fun _ => rfl,id⟩,
      step empty a ⟨rfl,rfl,rfl,fun _ => rfl,id,id⟩, zero, FTN.Hamilton.Scalar.zero_add] at unit
    exact unit
  have one : d = 1 := by
    apply FTN.Hamilton.Exact.cancelFactor (c := 3) (by decide)
    change ((1 + 1) + 1) * d = (3 : Int)
    rw [FTN.Hamilton.add_mul,FTN.Hamilton.add_mul,FTN.Hamilton.Scalar.one_mul]
    exact e
  refine ⟨one,?_⟩
  subst d
  have pos (s : State) (h : s.h = false) : q s = thirds s := by
    rcases s with ⟨h,r,g,b⟩
    cases h <;> cases r <;> cases g <;> cases b
    all_goals first
      | exact zero
      | exact unit
      | exact (step empty _ (by unfold raises; decide)).trans (congrArg (· + 1) zero)
      | exact (step a _ (by unfold raises a; decide)).trans (congrArg (· + 1)
          ((step empty a (by unfold raises a; decide)).trans (congrArg (· + 1) zero)))
      | exact (step ⟨false,false,true,false⟩ _ (by unfold raises; decide)).trans (congrArg (· + 1)
          ((step empty ⟨false,false,true,false⟩ (by unfold raises; decide)).trans
            (congrArg (· + 1) zero)))
      | cases ‹State.h _ = false›
  intro s
  cases h : s.h with
  | false => exact pos _ h
  | true =>
    have f := (conjugation s).2.1
    exact (congrArg q f.symm).trans ((flip _).trans ((congrArg Neg.neg
      (pos (anti s) (by unfold anti; dsimp only; rw [h]; rfl))).trans
      ((conjugation _).2.2.symm.trans (congrArg thirds f))))

-- Existence for the local laws, and neutrality for every colour assignment.
theorem fits : thirds empty = 0 ∧ thirds full = 3 ∧
    ∀ s t, raises s t → thirds t = thirds s + 1 := by unfold raises; decide

open Species in
theorem neutral (u v d f e : State) (hu : name u = up) (hv : name v = up)
    (hd : name d = down) (hf : name f = down) (he : name e = electron) :
    thirds u + thirds v + thirds d + thirds e = 0 ∧ thirds u + thirds d + thirds f = 0 := by
  have laws : ∀ s, (name s = up → thirds s = 2) ∧ (name s = down → thirds s = -1) ∧
      (name s = electron → thirds s = -3) := by decide
  rw [(laws u).1 hu, (laws v).1 hv, (laws d).2.1 hd, (laws f).2.1 hf, (laws e).2.2 he]
  exact ⟨rfl,rfl⟩

-- The four observed signs recover the word after any global evolution.
private def right : Category → Category
  | parallel _ y => y
  | construct => construct
  | refute => refute
  | pile x | tick x | sequence x _ => x

private def left : Category → Category
  | parallel x _ => x
  | construct => construct
  | refute => refute
  | pile x | tick x | sequence x _ => x

def observe (x : Category) : State :=
  ⟨!Spin.sign x, !Spin.sign (right (left x)), !Spin.sign (right x), !Spin.sign (right (right x))⟩

theorem recover (n : Nat) (s : State) : observe (advance n (tree s)) = s := by
  have pair (x y) : advance n (parallel x y) = parallel (advance n x) (advance n y) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg τ ih
  have stable (x : Category) : Spin.sign (τ x) = Spin.sign x := by
    induction x with
    | construct | refute => rfl
    | pile _ h | tick _ h | parallel _ _ h _ | sequence _ _ h _ => exact h
  have readBit (b : Bool) : (!Spin.sign (advance n (bit b))) = b := by
    clear pair
    induction n with
    | zero => cases b <;> rfl
    | succ n ih => exact (congrArg Bool.not (stable (advance n (bit b)))).trans ih
  unfold tree
  rw [pair, pair, pair]
  change State.mk (!Spin.sign (advance n (bit s.h))) (!Spin.sign (advance n (bit s.r)))
    (!Spin.sign (advance n (bit s.g))) (!Spin.sign (advance n (bit s.b))) = s
  rw [readBit,readBit,readBit,readBit]

-- Yet the Compass alone identifies conjugates. It cannot measure signed charge.
open N.Futures in
theorem compass (s t : State) :
    before (tree s) (tree t) ∧ before (tree t) (tree s) ↔ t = s ∨ t = anti s := by
  have flip : ∀ p, Spin.changeSign (tree p) = tree (anti p) := by decide
  have inj (p : State) (h : tree t = tree p) : t = p :=
    (recover 0 t).symm.trans ((congrArg observe h).trans (recover 0 p))
  refine (Laws.sameFutures _ _).trans ?_
  rw [flip]
  exact ⟨fun h => h.imp (inj _) (inj _), fun h => h.imp (congrArg tree) (congrArg tree)⟩

#print axioms hex
#print axioms conjugation
#print axioms pairing
#print axioms census
#print axioms unique
#print axioms fits
#print axioms neutral
#print axioms recover
#print axioms compass
end Particle.Charge
#print axioms Particle.Charge.observe

/-! ### Charged generators and neutral modes

9cd7cc0:nc/toe/rungs/06_w_boson.n and 07_z_boson.n use complexified
Hamilton coordinates. Read the two unit axes from the N chains for lift
and step. The third is their ordered interaction. Double the generators
to keep every coordinate integral. Complex multiplication and the
identification of a charge generator are explicit choices of reading.
-/
namespace Electroweak
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Chains N N.Source

abbrev Bi := Q Int × Q Int
def times (p q : Bi) : Bi :=
  (add (mul p.1 q.1) (neg (mul p.2 q.2)), add (mul p.1 q.2) (mul p.2 q.1))
def plus (p q : Bi) : Bi := (add p.1 q.1, add p.2 q.2)
def byInt (c : Int) (p : Bi) : Bi := (scale c p.1, scale c p.2)
def comm (p q : Bi) := plus (times p q) (byInt (-1) (times q p))
def dagger (p : Bi) : Bi := (conj p.1, neg (conj p.2))

def xAxis := value i j m_lift (.up .yes)
def yAxis := value i j m_step (.next .yes)
def zAxis := value i j (act m_lift m_step) ((Chain.up .yes).apply (.next .yes))
def wp : Bi := (neg yAxis, xAxis)
def wm : Bi := (yAxis, xAxis)
def generator (v : Q Int) : Bi := (scalar 0, v)
def t3 := generator zAxis

-- The factors 2 and 4 come from doubling each input.
theorem charged :
    dagger wp = wm ∧ wp ≠ wm ∧ comm t3 wp = byInt 2 wp ∧
    comm t3 wm = byInt (-2) wm ∧ comm wp wm = byInt 4 t3 ∧
    times wp wp = (scalar 0,scalar 0) ∧ times wm wm = (scalar 0,scalar 0) :=
  ⟨rfl,fun e => neg_one_ne_one (R := Int) (congrArg (fun p : Bi => p.1.y) e),
    rfl,rfl,rfl,rfl,rfl⟩

def adjointTerm (v : Q Int) (p : Bi) := comm (generator v) (comm (generator v) p)
theorem adjointCharge :
    plus (plus (adjointTerm xAxis wp) (adjointTerm yAxis wp)) (adjointTerm zAxis wp) =
      byInt 8 wp := rfl

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

-- The neutral mass form, with the common v²/4 removed, is the outer
-- product of (g,−h) with itself. The two vectors may vanish at g=h=0.
def neutral (g h x y : R) := (g * (g*x + -(h*y)), -h * (g*x + -(h*y)))

theorem modes (g h : R) :
    neutral g h h g = (0,0) ∧
    neutral g h g (-h) = (g*(g*g+h*h), -h*(g*g+h*h)) ∧ g*h + -h*g = 0 := by
  unfold neutral
  rw [mul_comm h g,add_neg,mul_zero,mul_zero,mul_neg,neg_neg,neg_mul h g,mul_comm h g,add_neg]
  exact ⟨rfl,rfl,rfl⟩

-- Neutral-current axial splitting cancels the choice of mixing angle.
theorem axial (t q s : R) : (t + -(q*s)) + -(-(q*s)) = t := by
  rw [add_assoc, add_neg, add_zero]

-- 08_higgs.n and d4e7889:world_model/lib/block1_leftright_uv_boundary.n.
def bidoublet (l r p : Q R) := mul (mul l p) (conj r)
theorem parity (l r p : Q R) :
    conj (bidoublet l r p) = bidoublet r l (conj p) ∧
    norm (bidoublet l r p) = norm l * norm p * norm r := by
  have same : norm (conj r) = norm r := by
    conv => lhs; simp only [norm,dot,conj,neg_mul,mul_neg,neg_neg]
    rfl
  unfold bidoublet
  rw [reverse,conj_conj,reverse,associative r,multiplicative,multiplicative,same]
  exact ⟨rfl,rfl⟩

theorem radial (u : Q R) (h : R) (unit : norm u = 1) :
    bidoublet u u (scalar h) = scalar h := by
  rw [bidoublet,right_scalar,homogeneous,product_conj,unit]
  exact Q.eq (mul_one _) (mul_zero _) (mul_zero _) (mul_zero _)

-- Four times the potential. Its entire zero locus for positive strength
-- is fixed by the radius. The strength cannot be recovered from that locus.
def potential (c v : R) (p : Q R) :=
  c * ((norm p + -(v*v)) * (norm p + -(v*v)))

open OrderedScalar

theorem vacuum [OrderedScalar R] (c v : R) (p : Q R) (hc : Positive c) :
    nonneg (potential c v p) ∧ (potential c v p = 0 ↔ norm p = v*v) := by
  refine ⟨product hc.1 (sq_nonneg _),?_⟩
  constructor
  · intro h
    have t := (domain h).resolve_left hc.2
    have z := (domain t).elim id id
    exact cancel (((add_comm _ _).trans z).trans (neg_add_self _).symm)
  · intro e
    rw [potential,e,add_neg,mul_zero,mul_zero]

theorem twoPotentials :
    (∀ p : Q Int, potential 1 1 p = 0 ↔ potential 2 1 p = 0) ∧
    potential 1 1 (scalar (0 : Int)) ≠ potential 2 1 (scalar 0) :=
  ⟨fun p => (vacuum _ _ p one_pos).2.trans (vacuum _ _ p (two_pos (R := Int))).2.symm,
   by decide⟩

end
end Electroweak
#print axioms Electroweak.charged
#print axioms Electroweak.adjointCharge
#print axioms Electroweak.modes
#print axioms Electroweak.axial
#print axioms Electroweak.parity
#print axioms Electroweak.radial
#print axioms Electroweak.vacuum
#print axioms Electroweak.twoPotentials

/-! ### The two archived normalizations

be38ddf:verified_model/world_model/standard_model.n 7–17 and ToE.n
58–66 use the 16 chiral states of one generation. The left and right
indices are doubled isospins. Count B−L in thirds, electric charge in
sixths, and hypercharge with all right states counted as conjugates.
The explicit sum ranges over two chiralities, four lepton/colour slots
and both members of each doublet.
-/
namespace Electroweak
open FTN.Arithmetic

abbrev State := Bool × (Bool × Bool) × Bool
def both (f : Bool → Int) := f false + f true
def trace (f : State → Int) := both fun l => both fun a => both fun b => both fun u => f (l,(a,b),u)
def lepton (s : State) := !(s.2.1.1 || s.2.1.2)
def bl (s : State) : Int := if lepton s then -3 else 1
def spin (s : State) : Int := if s.2.2 then 1 else -1
def left (s : State) : Int := if s.1 then 3 * spin s else 0
def right (s : State) : Int := if s.1 then 0 else 3 * spin s
def charge (s : State) := left s + right s + bl s
def hyper (s : State) := if s.1 then bl s else -(charge s)
def cube (x : Int) := x*x*x
def squares (f : State → Int) := trace fun s => f s * f s

theorem generation :
    trace (fun _ => 1) = 16 ∧ trace charge = 0 ∧ trace hyper = 0 ∧
    trace (fun s => cube (hyper s)) = 0 ∧
    trace (fun s => if lepton s then 0 else cube (hyper s)) = -162 ∧
    squares left = 72 ∧ squares right = 72 ∧ squares bl = 48 ∧
    squares hyper = 120 ∧ squares charge = 192 ∧
    squares left + squares hyper = squares charge :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The squared weights of the three generators in Q = L + R + X/2
-- are a,a,b. The denominator below clears the factor four. Assume a>0
-- so that a ratio is meaningful. Left/right parity alone leaves b free.
def mixing (a b p q : Nat) := q * (4*a) = p * (8*a + b)

theorem calibration (a b : Nat) :
    (mixing a b 4 9 ↔ a = b) ∧ (mixing a b 3 8 ↔ 8*a = 3*b) := by
  unfold mixing
  rw [← mulAssoc, Nat.mul_add 4, ← mulAssoc 4 8,
      ← mulAssoc 8, Nat.mul_add 3, ← mulAssoc 3 8]
  have first : 36*a = 32*a + 4*a := addMul 32 4 a
  have second : 32*a = 24*a + 8*a := addMul 24 8 a
  constructor
  · change 36*a = 32*a + 4*b ↔ _
    rw [first]
    exact ⟨fun h => mulCancel (by decide) (addCancel h), fun h => by rw [h]⟩
  · change 32*a = 24*a + 3*b ↔ _
    rw [second]
    exact ⟨addCancel, fun h => by rw [h]⟩

end Electroweak
#print axioms Electroweak.generation
#print axioms Electroweak.calibration

namespace Electroweak
open FTN.Arithmetic

-- d4e7889:world_model/lib/cluster1_gauge_cp_higgs.n 113–123 uses
-- a trace over the states. block1_leftright_uv_boundary.n 59–79 assigns
-- equal generator weights. X is B−L, twice its contribution to charge.
theorem twoMetrics :
    let a := (squares left).toNat
    let b := (squares (fun s => 2 * bl s)).toNat
    0 < a ∧ 0 < b ∧ mixing a b 3 8 ∧ ¬ mixing a b 4 9 ∧
    mixing a a 4 9 ∧ ¬ mixing a a 3 8 := by
  change 0 < (72 : Nat) ∧ 0 < (192 : Nat) ∧ mixing 72 192 3 8 ∧
    ¬ mixing 72 192 4 9 ∧ mixing 72 72 4 9 ∧ ¬ mixing 72 72 3 8
  exact ⟨by decide,by decide,(calibration _ _).2.mpr rfl,
    fun e => (show 72 ≠ (192 : Nat) by decide) ((calibration _ _).1.mp e),
    (calibration _ _).1.mpr rfl,
    fun e => (show 8*72 ≠ 3*(72 : Nat) by decide) ((calibration _ _).2.mp e)⟩

theorem incompatible (a b : Nat) (ha : 0 < a) (h : mixing a b 4 9) :
    ¬ mixing a b 3 8 := by
  intro e
  have k := (calibration _ _).2.mp e
  rw [← (calibration _ _).1.mp h, Nat.mul_comm 8, Nat.mul_comm 3] at k
  exact (show (8 : Nat) ≠ 3 by decide) (mulCancel ha k)

end Electroweak
#print axioms Electroweak.twoMetrics
#print axioms Electroweak.incompatible

/-! ### The eight colour coordinates

9cd7cc0:nc/toe/rungs/09_gluon.n 9–21 uses traceless Hermitian
three-colour matrices. Use two free diagonal entries instead of dividing
by the length of the eighth Gell-Mann matrix. This parametrizes integral
matrices and does not assume that counting their entries counts particles.
-/
namespace Electroweak.Colour
open FTN.Hamilton FTN.Hamilton.Scalar
inductive Index where | r | g | b
open Index
abbrev C := Int × Int
abbrev Matrix := Index → Index → C
def bar (u : C) : C := (u.1,-u.2)
def sector (m : Matrix) :=
  (∀ p q, m q p = bar (m p q)) ∧ (m r r).1 + (m g g).1 + (m b b).1 = 0

-- Two diagonal coordinates and three complex off-diagonal coordinates.
structure Octet where
  d : Int
  e : Int
  rg : C
  rb : C
  gb : C

def matrix (v : Octet) : Matrix
  | r,r => (v.d,0)
  | g,g => (v.e,0)
  | b,b => (-(v.d + v.e),0)
  | r,g => v.rg
  | r,b => v.rb
  | g,b => v.gb
  | g,r => bar v.rg
  | b,r => bar v.rb
  | b,g => bar v.gb

def read (m : Matrix) : Octet := ⟨(m r r).1,(m g g).1,m r g,m r b,m g b⟩
theorem roundTrip (v) : read (matrix v) = v := rfl

theorem allowed (v) : sector (matrix v) := by
  have twice (x : C) : x = bar (bar x) := Prod.ext rfl (neg_neg x.2).symm
  refine ⟨?_,add_neg _⟩
  intro i j
  cases i <;> cases j <;> first | rfl | exact twice _

theorem complete (m : Matrix) (h : sector m) (p q) : matrix (read m) p q = m p q := by
  have diag (i) : (0 : Int) = (m i i).2 := by
    have e : (m i i).2 = -(m i i).2 := congrArg Prod.snd (h.1 i i)
    apply Exact.cancelFactor (c := two) (two_pos (R := Int)).2
    rw [mul_zero,two,add_mul,one_mul]
    exact (add_neg _).symm.trans (congrArg ((m i i).2 + ·) e.symm)
  cases p <;> cases q
  · exact Prod.ext rfl (diag _)
  · rfl
  · rfl
  · exact (h.1 _ _).symm
  · exact Prod.ext rfl (diag _)
  · rfl
  · exact (h.1 _ _).symm
  · exact (h.1 _ _).symm
  · exact Prod.ext (neg_unique h.2).symm (diag _)

def cMul (u v : C) : C := (u.1*v.1 + -(u.2*v.2),u.1*v.2 + u.2*v.1)
def cAdd (u v : C) : C := (u.1+v.1,u.2+v.2)
def entry (m n : Matrix) (p q : Index) : C :=
  cAdd (cAdd (cMul (m p r) (n r q)) (cMul (m p g) (n g q))) (cMul (m p b) (n b q))

theorem noncommuting :
    ∃ m n, sector m ∧ sector n ∧ entry m n r r = (0,1) ∧ entry n m r r = (0,-1) :=
  ⟨matrix ⟨0,0,(1,0),(0,0),(0,0)⟩,matrix ⟨0,0,(0,-1),(0,0),(0,0)⟩,
   allowed _,allowed _,rfl,rfl⟩

end Electroweak.Colour
#print axioms Electroweak.Colour.roundTrip
#print axioms Electroweak.Colour.allowed
#print axioms Electroweak.Colour.complete
#print axioms Electroweak.Colour.noncommuting

/-! ### Recovering the charge lattice from neutral composites

Reverse the numerical checks at d4e7889:world_model/lib/discrete_quantum_numbers.n
172–173. Require neutrality for every colour assignment, not just for
one chosen baryon. Require the same signed transfer in the two doublets
(2d10bd5:physics/ToE/src/suite/weak.py 3–5). There is no slot increment,
neutral-lepton input or charge normalization in these requirements.
-/
namespace Particle.Charge
open Species FTN.Hamilton FTN.Hamilton.Scalar

local instance {P : State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ h r g b, P ⟨h,r,g,b⟩)
    ⟨fun f ⟨h,r,g,b⟩ => f h r g b, fun f h r g b => f ⟨h,r,g,b⟩⟩

structure Conservation (q : State → Int) : Prop where
  reverse : ∀ s, q (anti s) = -q s
  neutron : ∀ u d f, name u = up → name d = down → name f = down →
    q u + q d + q f = 0
  atom : ∀ u v d e, name u = up → name v = up → name d = down → name e = electron →
    q u + q v + q d + q e = 0
  transfer : ∀ u, name u = up → q empty + q (partner u) = q u + q (partner empty)

theorem conservation (k : Int) : Conservation (fun s => k * thirds s) where
  reverse s := by rw [(conjugation s).2.2,mul_neg]
  neutron u d f hu hd hf := by
    rw [← mul_add,← mul_add,(neutral u u d f (partner empty) hu hu hd hf rfl).2,mul_zero]
  atom u v d e hu hv hd he := by
    rw [← mul_add,← mul_add,← mul_add,(neutral u v d d e hu hv hd hd he).1,mul_zero]
  transfer := by
    have same : ∀ u, name u = up →
        thirds empty + thirds (partner u) = thirds u + thirds (partner empty) := by decide
    intro u hu
    rw [← mul_add,← mul_add,same u hu]

def red : State := ⟨false,true,false,false⟩
private def baseUp := anti (partner red)
private def baseDown := anti red

theorem determined {q : State → Int} (h : Conservation q) (s : State) :
    q s = q red * thirds s := by
  have upLaw (u : State) (hu : name u = up) : q u = q red + q red := by
    have t := h.neutron u (anti red) (anti red) hu rfl rfl
    rw [h.reverse,add_assoc,← neg_add] at t
    exact cancel ((add_comm _ _).trans (t.trans (neg_add_self _).symm))
  have downLaw (d : State) (hd : name d = down) : q d = -q red := by
    have t := h.neutron baseUp (anti red) d rfl rfl hd
    rw [upLaw _ rfl,h.reverse,add_assoc (q red),add_neg,add_zero] at t
    exact neg_unique t
  have el : q (partner empty) = -((q red + q red) + q red) := by
    have t := h.atom baseUp baseUp baseDown (partner empty) rfl rfl rfl rfl
    rw [upLaw baseUp rfl,downLaw baseDown rfl,add_assoc _ _ (-q red),
      add_assoc (q red) (q red) (-q red),add_neg,add_zero] at t
    exact neg_unique t
  have nu : q empty = 0 := by
    have t := h.transfer baseUp rfl
    rw [downLaw (partner baseUp) rfl,upLaw baseUp rfl,el,neg_add,add_comm (q empty),← add_assoc,
      add_neg,zero_add] at t
    exact cancel (t.trans (add_zero _).symm)
  have ad (x : State) (hx : name (anti x) = down) : q x = q red := by
    have e := (h.reverse x).symm.trans (downLaw _ hx)
    exact (neg_neg _).symm.trans ((congrArg Neg.neg e).trans (neg_neg _))
  have u (x : State) (hx : name x = up) : q x = q red * 2 := by
    change q x = q red * (1+1)
    rw [mul_add,mul_one,upLaw x hx]
  have e : q full = q red * 3 := by
    have p := (h.reverse full).symm.trans el
    change q full = q red * ((1+1)+1)
    rw [mul_add,mul_add,mul_one]
    exact (neg_neg _).symm.trans ((congrArg Neg.neg p).trans (neg_neg _))
  have positive (r : State) (hr : r.h = false) : q r = q red * thirds r := by
    rcases r with ⟨g,x,y,z⟩
    cases g <;> cases x <;> cases y <;> cases z
    all_goals first
      | cases hr; done
      | exact nu.trans (mul_zero _).symm
      | exact e
      | exact u _ rfl
      | exact (ad _ rfl).trans (mul_one _).symm
  cases t : s.h with
  | false => exact positive _ t
  | true =>
    have p := positive (anti s) (by change (!s.h) = false; rw [t]; rfl)
    rw [h.reverse,(conjugation _).2.2,mul_neg] at p
    exact (neg_neg _).symm.trans ((congrArg Neg.neg p).trans (neg_neg _))

theorem transferUnit {q : State → Int} (h : Conservation q) :
    ∀ u, name u = up → q u + -(q (partner u)) = 3 * q red := by
  have unit : ∀ u, name u = up → thirds u + -(thirds (partner u)) = 3 := by decide
  intro u e
  rw [determined h u,determined h (partner u),← mul_neg,← mul_add,unit u e,mul_comm]

end Particle.Charge
#print axioms Particle.Charge.conservation
#print axioms Particle.Charge.determined
#print axioms Particle.Charge.transferUnit

/-! ### Neutrality of a single colour assignment suffices

A charge observable diagonal in the three colour slots must commute
with the colour action to survive a change of colour basis. Test this
on the eight-coordinate family above. Charge equality for all colours
will follow, so we can now test just one neutron and one neutral atom.
-/
namespace Particle.Charge
open Electroweak.Colour Electroweak.Colour.Index Species
open FTN.Hamilton FTN.Hamilton.Scalar

def downAt : Index → State
  | r => ⟨true,false,true,true⟩
  | g => ⟨true,true,false,true⟩
  | b => ⟨true,true,true,false⟩

def upAt (x) := partner (downAt x)

-- These are exactly the entries of D M = M D for a real diagonal D.
def Commuting (v : Index → Int) :=
  ∀ m, Electroweak.Colour.sector m → ∀ i j, cMul (v i,0) (m i j) = cMul (m i j) (v j,0)

theorem colourIff (v : Index → Int) : Commuting v ↔ ∀ i, v i = v r := by
  constructor
  · intro h i
    let t : Octet := ⟨0,0,(1,0),(1,0),(1,0)⟩
    have e := congrArg Prod.fst (h _ (allowed t) i r)
    cases i with
    | r => rfl
    | g | b =>
      change _ * 1 + -(0 * 0) = 1 * _ + -(0 * 0) at e
      rw [mul_one,one_mul] at e
      exact cancel ((add_comm _ _).trans (e.trans (add_comm _ _)))
  · intro h m _ i j
    rw [h i,h j]
    dsimp only [cMul]
    rw [mul_zero,zero_mul,mul_zero,zero_mul,add_zero,zero_add,mul_comm (v r) (m i j).1,mul_comm (v r) (m i j).2]

structure Singlets (q : State → Int) : Prop where
  reverse : ∀ s, q (anti s) = -q s
  colour : Commuting (fun i => q (downAt i))
  transfer : ∀ i, q empty + q (downAt i) = q (upAt i) + q (partner empty)
  neutron : q (upAt r) + q (downAt g) + q (downAt b) = 0
  atom : q (upAt r) + q (upAt g) + q (downAt b) + q (partner empty) = 0

private theorem slots (x : State) :
    (name x = up → ∃ i, x = upAt i) ∧
    (name x = down → ∃ i, x = downAt i) ∧
    (name x = electron → x = partner empty) := by
  cases x with
  | mk t i j k =>
    cases t <;> cases i <;> cases j <;> cases k <;>
      refine ⟨?_,?_,?_⟩ <;> intro h <;>
      first | exact ⟨r,rfl⟩ | exact ⟨g,rfl⟩ | exact ⟨b,rfl⟩ | rfl | cases h

theorem singleIff (q : State → Int) : Singlets q ↔ Conservation q := by
  constructor
  · intro h
    have d (i) : q (downAt i) = q (downAt r) := (colourIff _).mp h.colour i
    have u (i) : q (upAt i) = q (upAt r) := by
      have e := (h.transfer i).symm.trans
        ((congrArg (q empty + ·) (d i)).trans (h.transfer r))
      exact cancel ((add_comm _ _).trans (e.trans (add_comm _ _)))
    refine ⟨h.reverse,?_,?_,?_⟩
    · intro p x y hp hx hy
      obtain ⟨a,rfl⟩ := (slots p).1 hp
      obtain ⟨i,rfl⟩ := (slots x).2.1 hx
      obtain ⟨j,rfl⟩ := (slots y).2.1 hy
      have n := h.neutron
      rw [d g,d b] at n
      rw [u a,d i,d j]
      exact n
    · intro x y z e hx hy hz he
      obtain ⟨i,rfl⟩ := (slots x).1 hx
      obtain ⟨j,rfl⟩ := (slots y).1 hy
      obtain ⟨k,rfl⟩ := (slots z).2.1 hz
      rw [(slots e).2.2 he,u i,show q (upAt j) = q (upAt g) from (u j).trans (u g).symm,
        show q (downAt k) = q (downAt b) from (d k).trans (d b).symm]
      exact h.atom
    · intro x hx
      obtain ⟨i,rfl⟩ := (slots x).1 hx
      have e := h.transfer i
      cases i <;> exact e
  · intro h
    refine ⟨h.reverse,(colourIff _).mpr ?_,?_,h.neutron _ _ _ rfl rfl rfl,
      h.atom _ _ _ _ rfl rfl rfl rfl⟩
    · intro i
      change q (downAt i) = q (downAt r)
      rw [determined h (downAt i),determined h (downAt r)]
      cases i <;> rfl
    · intro i
      have e := h.transfer (upAt i) (by cases i <;> rfl)
      cases i <;> exact e

end Particle.Charge
#print axioms Particle.Charge.colourIff
#print axioms Particle.Charge.singleIff

/-! ### Charged leptons and rational square-root amplitudes

The variables in d4e7889:world_model/lib/cluster4_leptons_neutrinos.n
87–95 are square roots of masses. Jointly clearing a positive denominator
in their homogeneous Koide equation gives the natural-number case below.
This restriction on the roots is stronger than rationality of the masses.
-/
namespace Leptons
open FTN.Arithmetic

def Koide (a b c : Nat) := 3*(a*a+b*b+c*c) = 2*((a+b+c)*(a+b+c))

private theorem expanded (a b c : Nat) (h : Koide a b c) :
    a*a+b*b+c*c = 4*(a*b+b*c+c*a) := by
  have sq (x y : Nat) : (x+y)*(x+y) = x*x+y*y+2*(x*y) := by
    rw [addMul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x,Nat.add_comm (x*y) (y*y),
      Nat.add_add_add_comm,Nat.two_mul]
  have e : 2*((a+b+c)*(a+b+c)) = 2*(a*a+b*b+c*c) + 4*(a*b+b*c+c*a) := by
    rw [sq,sq,Nat.add_right_comm _ (2*(a*b)) (c*c),Nat.add_assoc (a*a+b*b+c*c),
      ← Nat.mul_add,addMul a b,Nat.mul_comm a c,Nat.add_comm (c*a),← Nat.add_assoc (a*b),
      Nat.mul_add 2 (a*a+b*b+c*c),← mulAssoc]
  exact addCancel ((Nat.succ_mul 2 _).symm.trans (h.trans e))

private theorem split (n : Nat) :
    ∃ a i s, n = 2*a+i ∧ n*n = 4*s+i ∧ i < 2 := by
  obtain ⟨a,i,rfl,h⟩ := synthesis.division n 2 (by decide)
  have sq : (2*a)*(2*a) = 4*(a*a) := by
    rw [mulAssoc,← mulAssoc a,Nat.mul_comm a 2,mulAssoc,← mulAssoc 2 2]
  match i with
  | 0 => exact ⟨a,0,a*a,rfl,sq,h⟩
  | 1 =>
    refine ⟨a,1,a*a+a,rfl,?_,h⟩
    rw [Nat.mul_succ,Nat.succ_mul,sq,← Nat.add_assoc _ (2*a) 1,Nat.add_assoc (4*(a*a)) (2*a),← Nat.two_mul,
      ← mulAssoc 2 2,Nat.mul_add]
  | k+2 => exact (Nat.not_lt_of_ge (Nat.le_add_left 2 k) h).elim

private theorem even (a b c : Nat) (h : Koide a b c) :
    ∃ x y z, a = 2*x ∧ b = 2*y ∧ c = 2*z := by
  obtain ⟨x,i,s,ha,p,hi⟩ := split a
  obtain ⟨y,j,t,hb,q,hj⟩ := split b
  obtain ⟨z,k,u,hc,r,hk⟩ := split c
  have e := expanded a b c h
  rw [p,q,r,Nat.add_add_add_comm (4*s) i,Nat.add_add_add_comm (4*s + 4*t),← Nat.mul_add,← Nat.mul_add] at e
  have d : i+j+k < 4 := Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add
    (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)) (Nat.le_of_lt_succ hk))
  have z0 : i+j+k = 0 := (Nat.eq_zero_or_pos _).resolve_right
    (fun pos => FTN.Hamilton.Exact.gap _ pos d _ _ e)
  obtain ⟨ij,rfl⟩ := Nat.eq_zero_of_add_eq_zero z0
  obtain ⟨rfl,rfl⟩ := Nat.eq_zero_of_add_eq_zero ij
  exact ⟨x,y,z,ha,hb,hc⟩

theorem koideDescent (a b c : Nat) : Koide a b c ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  suffices ∀ n x y z, x+y+z ≤ n → Koide x y z → x = 0 ∧ y = 0 ∧ z = 0 from
    ⟨this _ a b c (Nat.le_refl _),by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  intro n
  induction n with
  | zero =>
    intro x y z le _
    obtain ⟨xy,rfl⟩ := Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_le_zero le)
    obtain ⟨rfl,rfl⟩ := Nat.eq_zero_of_add_eq_zero xy
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    intro a b c le h
    obtain ⟨x,y,z,rfl,rfl,rfl⟩ := even _ _ _ h
    rw [← Nat.mul_add,← Nat.mul_add,Nat.two_mul] at le
    have small : x+y+z ≤ n := by
      rcases Nat.eq_zero_or_pos (x+y+z) with zero|pos
      · rw [zero]; exact Nat.zero_le _
      · exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left pos _) le)
    have sq (t : Nat) : (2*t)*(2*t) = 4*(t*t) := by
      rw [mulAssoc,← mulAssoc t,Nat.mul_comm t 2,mulAssoc,← mulAssoc 2 2]
    have commute (a b c : Nat) : a*(b*c) = b*(a*c) := by
      rw [← mulAssoc,Nat.mul_comm a b,mulAssoc]
    unfold Koide at h
    rw [sq,sq,sq,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add 2,← Nat.mul_add 2,
      sq,commute 3 4,commute 2 4] at h
    obtain ⟨rfl,rfl,rfl⟩ := ih x y z small (mulCancel (by decide : 0 < 4) h)
    exact ⟨rfl,rfl,rfl⟩

end Leptons
#print axioms Leptons.koideDescent

/-! ### What the two neutrino alignments fix

The CSD(3) choice in d4e7889:world_model/lib/nears_hypothesis_conditional.n
78–86 uses u = (0,1,1), w = (1,3,1) and a cubic phase. The phase here is
a Hurwitz unit. Doubling it keeps every matrix entry integral. We read
the actual Gram matrix of the three columns rather than prescribing a
trace or mass ratio. The chosen directions and relative weight remain
inputs to this calculation.
-/
namespace Leptons
open FTN.Hamilton FTN.Hamilton.Exact

-- The opposite choices of phase have the same real part.
def phase (positive : Bool) := Units.point (.inr (!positive,!positive,!positive)) false

theorem cubic (s : Bool) :
    let p := value (phase s)
    HasNorm p 1 ∧ same (times (times p p) p) (value (.integral (scalar 1))) ∧
    ¬ same p (value (.integral (scalar 1))) := by
  cases s <;> exact ⟨rfl,rfl,fun h => Int.noConfusion (congrArg Q.w h)⟩

inductive Flavor where | electron | muon | tau
open Flavor

def u : Flavor → Int | electron => 0 | muon => 1 | tau => 1
def w : Flavor → Int | electron => 1 | muon => 3 | tau => 1

abbrev Matrix := Flavor → Flavor → Q Int

-- M = 2(n uuᵀ + phase wwᵀ). The archived r = 1/10 has n = 10.
def texture (n : Int) (s : Bool) : Matrix := fun a b =>
  add (scalar (2*n*u a*u b)) (scale (w a*w b) (value (phase s)).num)

def gram (m : Matrix) : Matrix := fun a b =>
  let term := fun t => mul (conj (m t a)) (m t b)
  add (add (term electron) (term muon)) (term tau)

def trace (h : Matrix) := (h electron electron).w + (h muon muon).w + (h tau tau).w

def minors (h : Matrix) :=
  let minor := fun a b => (h a a).w * (h b b).w - norm (h a b)
  minor electron muon + minor muon tau + minor tau electron

def oriented (h : Matrix) := mul (mul (h electron muon) (h muon tau)) (h tau electron)

-- The two original real columns are perpendicular to z = (-2,1,-1).
-- This gives the massless direction without a determinant oracle.
theorem zeroMode (n : Int) (s : Bool) (a : Flavor) :
    let m := texture n s
    add (scale (-2) (m a electron)) (m a muon) = m a tau := by
  have three (p : Q Int) :
      add (scale (-2) (scale 1 p)) (scale 3 p) = scale 1 p := by
    have coeff (t : Int) : -2*(1*t)+3*t = 1*t := by
      rw [Scalar.one_mul,← add_mul]
      exact Scalar.one_mul _
    apply Q.eq <;> exact coeff _
  have pair (v : Int) (p : Q Int) :
      add (scale (-2) (add (scalar 0) (scale 1 p))) (add (scalar v) (scale 3 p)) =
        add (scalar v) (scale 1 p) := by
    have z : add (scalar 0) (scale 1 p) = scale 1 p := by
      apply Q.eq <;> exact Scalar.zero_add _
    rw [z]
    have assoc (x y z : Q Int) : add x (add y z) = add y (add x z) := by
      apply Q.eq <;> exact add_left_comm _ _ _
    rw [assoc,three]
  have scaleScale (a b : Int) (p : Q Int) : scale (a*b) p = scale b (scale a p) := by
    rw [Scalar.mul_comm]
    apply Q.eq <;> exact Scalar.mul_assoc _ _ _
  unfold texture
  dsimp only [u,w]
  rw [mul_zero,scaleScale _ 1,scaleScale _ 3]
  exact pair _ _

-- Divide H by 20² for the normalization u uᵀ + (phase/10) w wᵀ.
-- Its trace is 361/100 and its principal minors sum to 9/25.
theorem csd (s : Bool) :
    let m := texture 10 s
    let h := gram m
    trace h = 1444 ∧ minors h = 57600 ∧
    trace h = 361 * norm (m electron electron) ∧
    (oriented h).x = (if s then 1536000 else -1536000) := by
  cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Changing only n keeps the null mode but changes the shape invariant
-- (trace H)² / sum of principal minors. A global scale cannot repair it.
theorem freeWeight :
    let h := gram (texture 10 true)
    let g := gram (texture 9 true)
    trace g = 1204 ∧ minors g = 46656 ∧
    trace g * trace g * minors h ≠ trace h * trace h * minors g := by
  refine ⟨rfl,rfl,?_⟩
  change (1204 : Int)*1204*57600 ≠ 1444*1444*46656
  decide

end Leptons
#print axioms Leptons.cubic
#print axioms Leptons.zeroMode
#print axioms Leptons.csd
#print axioms Leptons.freeWeight

/-! ### Quark colours and mixing

9cd7cc0:nc/toe/rungs/10_up.n and 15_top.n use the same three
quaternion axes for two separate purposes. Here lift, step and their
interaction give those axes under the unit reading. The requirement
that colours or generations occupy orthogonal axes is additional.
-/
namespace Quarks
open N N.Category N.Source FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion

inductive Slot where | a | b | c
  deriving DecidableEq

def basis : Slot → Category
  | .a => m_lift
  | .b => m_step
  | .c => act m_lift m_step

theorem signed (s : Slot) : Chain (basis s) := by
  cases s
  · exact .up .yes
  · exact .next .yes
  · exact (Chain.up .yes).apply (.next .yes)

def axis (s : Slot) := value i j (basis s) (signed s)
def colour (r s t : Slot) := dot (axis r) (cross (axis s) (axis t))

theorem antisymmetric (r s t : Slot) :
    colour .a .b .c = 1 ∧
    colour s r t = -colour r s t ∧ colour r t s = -colour r s t ∧
    (colour r s t = 0 ↔ r = s ∨ s = t ∨ r = t) := by
  cases r <;> cases s <;> cases t <;> decide

theorem noFourth (v : Q Int) (pure : v.w = 0)
    (orth : ∀ s, dot v (axis s) = 0) : v = scalar 0 := by
  have x := orth .a
  have y := orth .b
  have z := orth .c
  change dot v i = 0 at x
  change dot v j = 0 at y
  change dot v k = 0 at z
  simp only [dot,i,j,k,mul_zero,mul_one,zero_add,add_zero] at x y z
  exact Q.eq pure x y z

-- The imaginary part of the rephasing invariant for two orthogonal
-- columns in two rows vanishes. This also covers complex entries,
-- beyond the real rotations of 9cd7cc0:nc/toe/rungs/13_charm.n.
theorem twoRows (p q r s : Q Int)
    (orth : add (mul (conj p) q) (mul (conj r) s) = scalar 0) :
    (mul (mul (conj p) q) (conj (mul (conj r) s))).x = 0 := by
  let a := mul (conj p) q
  let b := mul (conj r) s
  have e : a = neg b := by
    apply (zeroDifference _ _).mp
    have n : neg (neg b) = b := Q.eq (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _)
    rw [n]
    exact orth
  change (mul a (conj b)).x = 0
  rw [e, ← sign, homogeneous, product_conj]
  exact mul_zero _

-- Columns of R23 R13 R12 with c = 3/5, s = 4/5 in units of 1/125.
-- Toggling the sign conjugates the matrix. Only the complex slice is used.
-- 9cd7cc0:nc/toe/rungs/15_top.n 93–131.
def entry (positive : Bool) (row col : Slot) : Q Int :=
  let z (x y : Int) : Q Int := ⟨x,if positive then y else -y,0,0⟩
  match row, col with
  | .a, .a => z 45 0    | .a, .b => z 60 0    | .a, .c => z 0 (-100)
  | .b, .a => z (-60) (-48) | .b, .b => z 45 (-64) | .b, .c => z 60 0
  | .c, .a => z 80 (-36) | .c, .b => z (-60) (-48) | .c, .c => z 45 0

def gram (p : Bool) (r s : Slot) :=
  let part t := mul (conj (entry p t r)) (entry p t s)
  add (part .a) (add (part .b) (part .c))

def cp (p : Bool) :=
  let u := entry p
  (mul (mul (mul (u .a .b) (u .b .c)) (conj (u .a .c))) (conj (u .b .b))).x

theorem unitary (p : Bool) (r s : Slot) :
    gram p r s = scalar (if r = s then 125*125 else 0) := by
  cases p <;> cases r <;> cases s <;> rfl

-- All nine squared moduli agree, yet the two Jarlskog invariants
-- are ±5184/78125. Neither the unitarity law nor these moduli select a sign.
theorem mixing :
    (∀ r s, norm (entry true r s) = norm (entry false r s)) ∧
    cp true * 78125 = 5184 * (125*125)*(125*125) ∧
    cp false = -cp true ∧ cp false ≠ cp true := by
  refine ⟨?_,rfl,rfl,by decide⟩
  intro r s
  cases r <;> cases s <;> rfl

end Quarks
#print axioms Quarks.signed
#print axioms Quarks.antisymmetric
#print axioms Quarks.noFourth
#print axioms Quarks.twoRows
#print axioms Quarks.unitary
#print axioms Quarks.mixing

/-! ### How many calibrations does the spectrum require?

Use the five proposed relations from d4e7889:world_model/lib/
cluster2_uv_quark_ratios.n 15–34, including the double ratio. Give
them the stronger reading of exact equalities in a common positive
scale for squared couplings. The archived central estimates, scale
evolution and fitted meson masses are separate inputs.
-/
namespace Quarks
open FTN.Arithmetic

structure Spectrum where
  up : Nat
  down : Nat
  strange : Nat
  charm : Nat
  bottom : Nat
  top : Nat

def Fit (e tau z : Nat) (q : Spectrum) :=
  q.up = e ∧ q.strange = 400*q.down ∧
  256*e*q.charm = tau*q.down ∧ 3*q.bottom = tau ∧ 3*q.top = z

theorem calibrated {e tau z : Nat} (he : 0 < e) {p q}
    (hp : Fit e tau z p) (hq : Fit e tau z q) : p = q ↔ p.down = q.down := by
  refine ⟨fun h => congrArg Spectrum.down h,fun d => ?_⟩
  obtain ⟨u,s,c,b,t⟩ := hp
  obtain ⟨v,r,k,f,g⟩ := hq
  have up := u.trans v.symm
  have strange := s.trans ((congrArg (400*·) d).trans r.symm)
  have charm := mulCancel (Nat.mul_pos (by decide) he)
    (c.trans ((congrArg (tau*·) d).trans k.symm))
  have bottom := mulCancel (by decide) (b.trans f.symm)
  have top := mulCancel (by decide) (t.trans g.symm)
  cases p; cases q
  cases up; cases d; cases strange; cases charm; cases bottom; cases top
  rfl

-- A family of countermodels, in arbitrary units of squared coupling.
def sample (n : Nat) : Spectrum := ⟨1,n,400*n,1200*n,102400,102401⟩

theorem family (n : Nat) : Fit 1 307200 307203 (sample n) :=
  ⟨rfl,rfl,(mulAssoc 256 1200 n).symm,show 3*102400 = 307200 from by decide,show 3*102401 = 307203 from by decide⟩

def Increasing (q : Spectrum) :=
  0 < q.up ∧ q.up < q.down ∧ q.down < q.strange ∧ q.strange < q.charm ∧
    q.charm < q.bottom ∧ q.bottom < q.top

theorem distinctSpectra : ∃ p q,
    Fit 1 307200 307203 p ∧ Fit 1 307200 307203 q ∧
    Increasing p ∧ Increasing q ∧ p.down ≠ q.down ∧ p.charm ≠ q.charm :=
  ⟨sample 4,sample 9,family 4,family 9,
    by unfold Increasing; decide,by unfold Increasing; decide,by decide,by decide⟩

-- 2d10bd5:physics/ToE/src/suite/proton.py 18–29.
-- x and y are the squared radii of the odd quark and ud pair. A common
-- intrinsic loop adds equally to both, so only separation enters the
-- neutron moment. Each moment is multiplied by three to clear charges.
def neutron (x y : Int) := -x + y
def proton (x y : Int) := x + x + y

open FTN.Hamilton FTN.Hamilton.Scalar

theorem moments (x y l : Int) :
    neutron (x+l) (y+l) = neutron x y ∧
    proton (x+l) (y+l) = proton x y + (l+l+l) ∧
    (neutron x y = 0 ↔ x = y) := by
  constructor
  · rw [neutron,neg_add,interchange,neg_add_self,add_zero]; rfl
  constructor
  · rw [proton,interchange x l x l,interchange (x+x) (l+l) y l]; rfl
  · exact ⟨fun h => (cancel (h.trans (neg_add_self x).symm)).symm,fun h => h ▸ neg_add_self _⟩

-- With centre distances 2d/3 and d/3 put D = d²/9.
theorem geometry (D l : Int) :
    neutron ((D+D+D+D)+l) (D+l) = -(D+D+D) ∧
    proton ((D+D+D+D)+l) (D+l) =
      ((D+D+D)+(D+D+D)+(D+D+D)) + (l+l+l) := by
  rw [(moments _ _ _).1,(moments _ _ _).2.1]
  constructor
  · rw [neutron,neg_add,add_assoc (-(D+D+D)),neg_add_self,add_zero]
  · unfold proton
    repeat rw [FTN.Hamilton.Scalar.add_assoc]

end Quarks
#print axioms Quarks.calibrated
#print axioms Quarks.family
#print axioms Quarks.distinctSpectra
#print axioms Quarks.moments
#print axioms Quarks.geometry

/-! ### Matching the two sixteen-state proposals

The 2d10bd5 occupancy table includes conjugates. The chiral table in
be38ddf:verified_model/world_model/standard_model.n 7–16 instead counts
left and right states. To compare as left-handed labels, count the right
ones by their conjugates, as in the hypercharge trace. Colour, electric
charge, and the partner's charge then identify every entry uniquely.
This is a dictionary of labels. It does not equate physical chirality
to the sign of a charge.
-/
namespace Particle.Charge
open N N.Category

def label (s : State) : Electroweak.State :=
  let left := !(s.r ^^ s.g ^^ s.b)
  (left,colour s,s.h != left)

def word (s : Electroweak.State) : State :=
  let (l,(x,y),u) := s
  ⟨u != l, (!l) ^^ y, (!l) ^^ x ^^ y, (!l) ^^ x⟩

def mate (s : Electroweak.State) : Electroweak.State := (s.1,s.2.1,!s.2.2)
def signed (s : Electroweak.State) := if s.1 then Electroweak.charge s else -Electroweak.charge s

theorem correspondence (s : State) :
    word (label s) = s ∧ label (partner s) = mate (label s) ∧
    label (anti s) = (!(label s).1,(label s).2) ∧ signed (label s) = 2*thirds s := by
  rcases s with ⟨l,x,y,u⟩
  cases l <;> cases x <;> cases y <;> cases u <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem inverse (s : Electroweak.State) : label (word s) = s := by
  rcases s with ⟨l,⟨x,y⟩,u⟩
  cases l <;> cases x <;> cases y <;> cases u <;> rfl

-- Looking only at charge leaves the two neutral labels indistinguishable.
theorem identify (s : State) (t : Electroweak.State) :
    (t.2.1 = colour s ∧ signed t = 2*thirds s ∧
      signed (mate t) = 2*thirds (partner s)) ↔ t = label s := by
  have injective : ∀ a c : Bool, ∀ x y : Bool, ∀ u v : Bool,
      signed (a,(x,y),u) = signed (c,(x,y),v) →
      signed (mate (a,(x,y),u)) = signed (mate (c,(x,y),v)) → a = c ∧ u = v := by decide
  have e := (correspondence s).2.2.2
  have f := (correspondence (partner s)).2.2.2
  rw [(correspondence s).2.1] at f
  constructor
  · rcases t with ⟨a,⟨x,y⟩,u⟩
    rintro ⟨p,h,g⟩
    change (x,y) = (label s).2.1 at p
    have k := h.trans e.symm
    have l := g.trans f.symm
    generalize label s = b at p k l ⊢
    rcases b with ⟨c,⟨i,j⟩,v⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    obtain ⟨rfl,rfl⟩ := injective _ _ _ _ _ _ k l
    rfl
  · rintro rfl
    exact ⟨rfl,e,f⟩

-- Use the existing N witnesses of the three independent direction slots.
-- This constructs 48 distinct trees. Assigning generation names to
-- those slots is separate from proving their number.
def generations := [Quarks.Slot.a,.b,.c].flatMap fun k =>
  states.map (fun s => parallel (Quarks.basis k) (tree s))

theorem population : generations.length = 48 ∧ generations.Nodup ∧
    ∀ k s, parallel (Quarks.basis k) (tree s) ∈ generations := by
  refine ⟨rfl,by decide,?_⟩
  intro k s
  have h : ∀ l x y z, parallel (Quarks.basis k) (tree ⟨l,x,y,z⟩) ∈ generations := by
    intro l x y z
    cases k <;> cases l <;> cases x <;> cases y <;> cases z <;>
      repeat' first | exact List.Mem.head .. | apply List.Mem.tail
  exact h s.h s.r s.g s.b

end Particle.Charge
#print axioms Particle.Charge.correspondence
#print axioms Particle.Charge.inverse
#print axioms Particle.Charge.identify
#print axioms Particle.Charge.population

/-! ## Force laws and their observable consequences -/
namespace PairForce
open FTN.Hamilton FTN.Hamilton.Scalar
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

-- 2d10bd5:physics/ToE/src/suite/forces.py:12–33. C includes the static
-- term. H weights squared relative speed and S weights magnetic coupling.
def pair (C H S u v : R) := C + (H * ((u + -v) * (u + -v)) + -(S * (u*v)))

-- Positive means attraction. Each neutral wire has one moving species
-- and an equal opposite charge at rest, giving the four signs below.
def attraction (C H S u v : R) :=
  (pair C H S u 0 + pair C H S 0 v) + -(pair C H S u v + pair C H S 0 0)

private theorem diffSq (u v : R) :
    (u + -v) * (u + -v) = (u*u + v*v) + -(two * (u*v)) := by
  rw [add_mul,mul_add,mul_add,mul_neg,neg_mul,neg_mul,mul_neg,neg_neg,mul_comm v u,
    interchange, two,add_mul,one_mul,neg_add]
  rw [add_comm (-(u*v)) (v*v), ← add_assoc, add_assoc (u*u), add_comm (-(u*v)) (v*v),
    ← add_assoc,add_assoc]

theorem fourSigns (C H S u v : R) :
    attraction C H S u v = (two * H + S) * (u*v) := by
  have z (a b : R) : a + -(a + -b) = b := by rw [neg_add,neg_neg,← add_assoc,add_neg,zero_add]
  have p : pair C H S u v + pair C H S 0 0 =
      (pair C H S u 0 + pair C H S 0 v) + -((two * H + S) * (u*v)) := by
    unfold pair
    rw [diffSq u v, mul_add H, mul_add H, mul_neg H, ← mul_assoc H two, mul_comm H two,
      add_assoc (H * _ + H * _), ← neg_add, ← add_mul]
    conv => lhs; simp only [neg_zero,zero_add,zero_mul,mul_zero,add_zero]
    conv => rhs; simp only [neg_zero,zero_add,zero_mul,mul_zero,add_zero,neg_mul,mul_neg,neg_neg]
    conv => lhs; simp only [add_assoc,add_left_comm,add_comm]
    conv => rhs; simp only [add_assoc,add_left_comm,add_comm]
  rw [attraction,p,z]

-- M is the geometric weight, J the same weight times n_z². The same
-- form holds for sums. The common factor k λ² / c² is absorbed into M,J.
def wire (A B s C M J u v : R) :=
  attraction C (A*M + B*J) (s*M) u v

theorem combine (A B s C M J D P Q' u v : R) :
    wire A B s (C+D) (M+P) (J+Q') u v =
    wire A B s C M J u v + wire A B s D P Q' u v := by
  unfold wire
  rw [fourSigns,fourSigns,fourSigns,mul_add A,mul_add B,interchange (A*M),
    mul_add two, mul_add s,interchange (two * _),add_mul]

theorem reverseCurrent (A B s C M J u v : R) :
    wire A B s C M J u (-v) = -(wire A B s C M J u v) := by
  rw [wire,wire,fourSigns,fourSigns,mul_neg,mul_neg]

-- Ideal infinite wires require M = 3J. The quadrature in forces.py
-- only approximates this moment relation. We do not assume M or uv nonzero.
theorem ampere (C M J u v : R) (moments : M = three * J) :
    let ref := M * (u*v)
    wire 0 0 1 C M J u v = ref ∧
    wire three (-(two*three)) 0 C M J u v = two * ref ∧
    wire three (-(two*three)) 1 C M J u v = three * ref := by
  have h : three * M + (-(two*three)) * J = M := by
    rw [neg_mul,mul_assoc two,← moments,three,add_mul,one_mul,add_comm (two*M),
      add_assoc,add_neg,add_zero]
  unfold wire
  rw [fourSigns,fourSigns,fourSigns,h,zero_mul,zero_mul,zero_add,mul_zero,one_mul,
    zero_add,add_zero,mul_assoc]
  exact ⟨rfl,rfl,by rw [three,← mul_assoc (two+1),add_mul two,one_mul]⟩

-- Mirroring the x-coordinate preserves all dot products in the archived
-- radial model. The coefficient function can depend on any of them.
def mirror (x : Q R) : Q R := ⟨x.w,-x.x,x.y,x.z⟩

theorem reflection (a b : Q R) : dot (mirror a) (mirror b) = dot a b := by
  dsimp only [dot,mirror]
  rw [neg_mul,mul_neg,neg_neg]

def radialPair (f : R → R → R → R → R → R → R) (n u v : Q R) :=
  scale (f (norm n) (norm u) (norm v) (dot n u) (dot n v) (dot u v)) n

theorem noHand (f : R → R → R → R → R → R → R) (n u v : Q R) :
    radialPair f (mirror n) (mirror u) (mirror v) = mirror (radialPair f n u v) := by
  unfold radialPair norm
  rw [reflection,reflection,reflection,reflection,reflection,reflection]
  unfold scale mirror
  dsimp only
  rw [mul_neg]

section
variable [OrderedScalar R]

private theorem cancelMul {u x y : R} (nz : u ≠ 0) (h : u*x = u*y) : x = y := by
  have z : u*(x + -y) = 0 := by rw [mul_add,mul_neg,h,add_neg]
  have eq := (OrderedScalar.domain z).resolve_left nz
  exact cancel ((add_comm _ _).trans (eq.trans (neg_add_self y).symm))

-- A nonzero constant term in the Cornell force cannot be absorbed into
-- a changed inverse-square coefficient at two distinct squared radii r,s.
-- Equations have been multiplied through by the respective squared radii.
theorem cornell (A K σ r s : R) (distinct : r ≠ s)
    (first : K = A + σ*r) (last : K = A + σ*s) : σ = 0 := by
  have z : σ*(r + -s) = 0 := by
    rw [mul_add,mul_neg,cancel (first.symm.trans last),add_neg]
  exact (OrderedScalar.domain z).resolve_right fun e =>
    distinct (cancel ((add_comm _ _).trans (e.trans (neg_add_self s).symm)))

-- For separation ratio 1+L, the screened ratio differs from the bare
-- inverse square by the factor (2+L)/(2 exp L). At L = 9 this is
-- 11/(2 exp 9). Supply the elementary bound exp L = 1+L+ε, ε ≥ 0.
open OrderedScalar in
theorem screening (E L ε : R) (gap : Positive L) (remains : nonneg ε)
    (bound : E = 1 + L + ε) : two * E ≠ two + L := by
  have diff : two * E = (two + L) + (L + two*ε) := by
    rw [bound,mul_add,mul_add,mul_one,show (two:R)*L = L+L by rw [two,add_mul,one_mul],
      add_assoc,add_assoc,add_assoc]
  intro e
  have z := cancel (diff.symm.trans (e.trans (add_zero _).symm))
  exact gap.2 (pointed gap.1 (product two_pos.1 remains) z)

-- The reference amplitude fixes just one combination of the coefficients.
theorem ampereIff (A B s C M J u v : R) (moments : M = three * J)
    (nonzero : J * (u*v) ≠ 0) :
    wire A B s C M J u v = M * (u*v) ↔ two*(A*three+B)+s*three = three := by
  rw [wire,fourSigns,moments,← mul_assoc A,← add_mul,← mul_assoc two,
    ← mul_assoc s,← add_mul,mul_assoc _ J,mul_assoc three J,
    mul_comm _ (J * _),mul_comm three (J * _)]
  exact ⟨cancelMul nonzero,fun h => congrArg (_ * ·) h⟩

-- g_factor.py:3–11, natural units. p = nV, E = p+V, S = pR,
-- twice the moment is R and g S = E R. Circular balance is a hypothesis.
theorem circular (g n p V radius : R) (balance : p = n*V)
    (loop : g * (p*radius) = (p+V)*radius)
    (nonzero : V*radius ≠ 0) :
    g*n = n+1 ∧ (g = two ↔ n = 1) := by
  have law : g*n = n+1 := by
    apply cancelMul nonzero
    rw [mul_comm _ (g*n),mul_comm _ (n+1),mul_assoc g,← mul_assoc n,← balance,
      loop,← mul_assoc (n+1),add_mul n 1,one_mul,← balance]
  refine ⟨law,?_,?_⟩
  · intro e
    rw [e,two,add_mul,one_mul] at law
    exact cancel law
  · intro e
    rw [e,mul_one] at law
    exact law

end

-- One possible signed pair reading of current N chains. Dualizing either
-- input negates the dot product. This assigns no electric units or force.
open FTN.Chains N in
theorem signs (a b : Q Int) {x y : Category} (hx : Chain x) (hy : Chain y) :
    let p := value a b x hx
    let q := value a b y hy
    let px := value a b (dual x) hx.flip
    let qy := value a b (dual y) hy.flip
    dot px q = -dot p q ∧ dot p qy = -dot p q ∧ dot px qy = dot p q := by
  have negLeft (x y : Q Int) : dot (neg x) y = -dot x y := by
    rw [← sign,dot_scale,neg_mul,one_mul]
  dsimp only
  rw [valueDual a b hx,valueDual a b hy,negLeft,negLeft,symmetric _ (neg _),negLeft,symmetric (value a b y hy),
    neg_neg]
  exact ⟨rfl,rfl,rfl⟩

end PairForce
#print axioms PairForce.fourSigns
#print axioms PairForce.combine
#print axioms PairForce.reverseCurrent
#print axioms PairForce.ampere
#print axioms PairForce.noHand
#print axioms PairForce.cornell
#print axioms PairForce.screening
#print axioms PairForce.ampereIff
#print axioms PairForce.circular
#print axioms PairForce.signs

/-! ### Gravity from two different choices of potential

A pair (x, dx) records a value and its coefficient at first order.
Equality of pairs compares both coefficients. The product below discards
the term of degree two. No limit, trajectory or unit of time is implicit.
-/
namespace GravityProbe
open FTN.Hamilton FTN.Hamilton.Scalar SpinProbe

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def product (u v : R × R) : R × R :=
  (u.1*v.1, u.2*v.1 + u.1*v.2)

private theorem remove [OrderedScalar R] {r a b : R} (hr : r ≠ 0) (e : r*a = r*b) :
    a = b := by
  have h : r*(a + -b) = 0 := by rw [mul_add,mul_neg,e,add_neg]
  exact cancel ((add_comm _ _).trans
    (((OrderedScalar.domain h).resolve_left hr).trans (neg_add_self b).symm))

-- d4e7889:world_model/lib/gravity.n 94–112. Use the actual relative
-- quaternion for the cosine. Its vector part supplies the squared sine.
def area (z : Q R) := z.x*z.x + (z.y*z.y + z.z*z.z)

theorem relativeCircle (p q : Q R) (hp : norm p = 1) (hq : norm q = 1) :
    let z := relative p q
    z.w*z.w + area z = 1 := by
  have c : norm (conj q) = norm q := by
    dsimp only [norm,dot,conj]
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
  change _ + (_ + _) = _
  rw [← add_assoc]
  change norm (mul p (conj q)) = _
  rw [multiplicative,c,hp,hq,mul_one]

-- Take the unit angular tangent (dc, ds) = (-s,c). The product rule
-- for s V = c, V = cot θ, determines F = -dV/dθ. The archived flux
-- premise is now a consequence. At a pole there is no finite V.
theorem angularForce [OrderedScalar R] (p q : Q R) (hp : norm p = 1) (hq : norm q = 1)
    (s V F : R) (length : s*s = area (relative p q)) :
    let c := (relative p q).w
    product (s,c) (V,-F) = (c,-s) ↔ s*V = c ∧ area (relative p q)*F = 1 := by
  let c := (relative p q).w
  have unit : c*c + s*s = 1 := by rw [length]; exact relativeCircle p q hp hq
  change (s*V, c*V + s*(-F)) = (c,-s) ↔ s*V = c ∧ area _ * F = 1
  rw [← length]
  have rule (e : s*V = c) : s*(c*V + s*(-F)) = s*(-s) ↔ s*s*F = 1 := by
    rw [mul_add,mul_left_comm s c,e,← mul_assoc,mul_neg,mul_neg]
    constructor
    · intro d
      have k := congrArg (s*s + ·) d
      rw [add_neg,← add_assoc,add_comm (s*s),unit] at k
      exact (neg_neg _).symm.trans ((congrArg Neg.neg (neg_unique k)).trans (neg_neg 1))
    · intro d
      rw [d,← unit,neg_add,← add_assoc,add_neg,zero_add]
  constructor
  · intro e
    exact ⟨congrArg Prod.fst e, (rule (congrArg Prod.fst e)).mp
      (congrArg (s * ·) (congrArg Prod.snd e))⟩
  · rintro ⟨e,k⟩
    have nz : s ≠ 0 := by
      intro bad
      rw [bad,zero_mul,zero_mul] at k
      exact one_ne_zero k.symm
    exact Prod.ext e (remove nz ((rule e).mpr k))

-- 89dc53f:physics/ToE/Gravity.lean 165–187, in both directions.
-- At radial distance r and unit direction n, the instantaneous radial
-- velocity is n·v. Conservation of kinetic plus potential energy prescribes
-- dU = -a·v. Require the *same* acceleration for every test velocity.
theorem newton [OrderedScalar R] (r U μ : R) (n a : Q R) (hr : r ≠ 0) :
    (∀ v, product (r,dot n v) (U,-dot a v) = (-μ,0)) ↔
      r*U = -μ ∧ scale (r*r) a = scale (-μ) n := by
  have eq (v : Q R) (k : r*U = -μ) :
      r * (dot n v * U + r * (-dot a v)) =
        dot (add (scale (-μ) n) (neg (scale (r*r) a))) v := by
    have minus (q : Q R) : dot (neg q) v = -dot q v := by
      conv => lhs; simp only [dot,neg,neg_mul]
      conv => rhs; simp only [dot,neg_add]
    rw [dot_add,minus,dot_scale,dot_scale,mul_add,mul_comm (dot n v),
      ← mul_assoc,k,← mul_assoc,mul_neg]
  constructor
  · intro h
    have k : r*U = -μ := congrArg Prod.fst (h n)
    refine ⟨k,?_⟩
    apply Eq.symm
    apply (ToN.Motion.zeroDifference _ _).mp
    apply (definite _).mp
    let v := add (scale (-μ) n) (neg (scale (r*r) a))
    exact (eq v k).symm.trans ((congrArg (r * ·) (congrArg Prod.snd (h v))).trans (mul_zero r))
  · rintro ⟨k,d⟩ v
    refine Prod.ext k (remove hr ?_)
    change r * (dot n v * U + r * (-dot a v)) = r*0
    rw [eq v k,(ToN.Motion.zeroDifference _ _).mpr d.symm,mul_zero]
    dsimp only [dot,scalar]
    rw [zero_mul,zero_mul,zero_mul,zero_mul,zero_add,zero_add]

end
end GravityProbe
#print axioms GravityProbe.relativeCircle
#print axioms GravityProbe.angularForce
#print axioms GravityProbe.newton

namespace GravityProbe
open N N.Category FTN.Chains FTN.Hamilton FTN.Hamilton.Scalar SpinProbe

private theorem unitChain {a b : Q Int} (ha : norm a = 1) (hb : norm b = 1)
    {x} (h : Chain x) : norm (value a b x h) = 1 := by
  induction h with
  | yes | no => rfl
  | up _ ih => rw [value,multiplicative,ha,ih,one_mul]
  | next _ ih => rw [value,multiplicative,hb,ih,one_mul]

private theorem unitAxes (z : Q Int) (u : norm z = 1) :
    (z.w = 0 ∧ area z = 1) ∨ area z = 0 := by
  have n : Exact.HasNorm (Exact.value (.integral z)) 1 := by
    change (1 : Int)*norm z = 1*1
    rw [u]
  obtain ⟨p,s,e⟩ := Exact.Units.exhaustive _ n
  rcases p with ⟨a,c⟩|⟨a,c,d⟩
  · cases a <;> cases c <;> cases s <;> cases e <;>
      first | exact .inl ⟨rfl,rfl⟩ | exact .inr rfl
  · cases e

-- With integral unit letters, every relative quaternion is either a pole
-- or equatorial. No third separation can yield a different finite force.
theorem chainGravity {a b : Q Int} (ha : norm a = 1) (hb : norm b = 1)
    {x y} (h : Chain x) (g : Chain y) (t : Nat) (s V F : Int)
    (length : s*s = area (observe a b h g t)) :
    let c := (observe a b h g t).w
    product (s,c) (V,-F) = (c,-s) ↔ c = 0 ∧ V = 0 ∧ F = 1 := by
  let z := observe a b h g t
  have p := unitChain ha hb (after h t)
  have q := unitChain ha hb (after g t)
  have circle : z.w*z.w + area z = 1 := relativeCircle _ _ p q
  have unit : norm z = 1 := by
    unfold area at circle
    rw [← add_assoc] at circle
    exact circle
  refine (angularForce _ _ p q s V F length).trans ?_
  constructor
  · rintro ⟨e,k⟩
    change area z * F = 1 at k
    change s*V = z.w at e
    rcases unitAxes z unit with ⟨c,r⟩|r
    · rw [r,one_mul] at k
      have nz : s ≠ 0 := by
        intro l
        have eq := length.trans r
        rw [l,zero_mul] at eq
        exact one_ne_zero eq.symm
      exact ⟨c, remove nz (e.trans (c.trans (mul_zero _).symm)),k⟩
    · rw [r,zero_mul] at k
      exact (one_ne_zero k.symm).elim
  · rintro ⟨c,rfl,rfl⟩
    change z.w = 0 at c
    rw [c,zero_mul,zero_add] at circle
    exact ⟨(mul_zero _).trans c.symm,(mul_one _).trans circle⟩

theorem equatorAndPole :
    (∀ t, observe i j (Chain.up .yes) .yes t = i) ∧
    product ((1:Int),0) (0,-1) = (0,-1) ∧
    (∀ t, observe i j .yes .yes t = scalar 1) ∧
    (∀ s V F : Int, s*s = 0 → product (s,1) (V,-F) ≠ (1,-s)) := by
  refine ⟨fun t => simultaneous i j _ _ rfl t, rfl,
    fun t => simultaneous i j _ _ rfl t, ?_⟩
  intro s V F sq e
  have p : s*V = 1 := congrArg Prod.fst e
  rw [(OrderedScalar.domain sq).elim id id,zero_mul] at p
  exact one_ne_zero p.symm

end GravityProbe
#print axioms GravityProbe.chainGravity
#print axioms GravityProbe.equatorAndPole

/-! ### Which velocity information survives a relative reading?

2d10bd5:physics/ToE/src/numerics/gravity/tests1to6.py 1–10 uses
c² + K(3,-6,n,w,w) as the numerator of its correction for relative
velocity w. The Darwin term in 89dc53f:physics/ToE/Gravity.lean
1002–1025 instead uses K(1,1,n,u,v) for the two velocities separately.
-/
namespace GravityProbe
open FTN.Hamilton FTN.Hamilton.Scalar SpinProbe

def kernel (a b : Int) (n u v : Q Int) :=
  a * dot u v + b * (dot n u * dot n v)

theorem exchange (a b : Int) (n u v : Q Int) :
    kernel a b n u v = kernel a b n v u := by
  rw [kernel,kernel,symmetric u v,mul_comm (dot n u)]

theorem sharedClock (a b : Int) (n u v r : Q Int) (unit : norm r = 1) :
    kernel a b (mul n r) (mul u r) (mul v r) = kernel a b n u v := by
  have d (p q : Q Int) : dot (mul p r) (mul q r) = dot p q :=
    (dot_conj _ _).trans ((congrArg Q.w (commonUnit p q r unit)).trans (dot_conj _ _).symm)
  rw [kernel,kernel,d,d,d]

-- The direction n is unit in the reflection interpretation. The identity
-- still holds without normalization. No magnitude k is selected by it.
theorem reflection (k : Int) (n w : Q Int) :
    k * dot (add w (scale (-(2 * dot n w)) n)) w = kernel k (-(2*k)) n w w := by
  rw [kernel,dot_add,dot_scale,mul_add,neg_mul,neg_mul,mul_neg,mul_assoc,
    mul_left_comm k (2:Int),← mul_assoc (2:Int)]

-- Fixing the two measured responses determines both coefficients in this family.
theorem calibrate (a b : Int) :
    kernel a b i j j = 3 ∧ kernel a b i i i = -3 ↔ a = 3 ∧ b = -6 := by
  change a*1 + b*0 = 3 ∧ a*1 + b*1 = -3 ↔ _
  rw [mul_one,mul_zero,add_zero,mul_one]
  constructor
  · rintro ⟨rfl,k⟩
    exact ⟨rfl,cancel (k.trans (show (3 : Int) + -6 = -3 from rfl).symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

-- Even if the line n is retained, no function of the velocity difference
-- alone can recover a nonzero kernel. Equal velocities already suffice.
theorem differenceOnly (a b : Int) :
    (∃ f : Q Int → Q Int → Int, ∀ n u v, kernel a b n u v = f n (add u (neg v))) ↔
      a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨f,h⟩
    have z : f i (scalar 0) = 0 := by
      have e : a*0 + b*0 = f i (scalar 0) := h i (scalar 0) (scalar 0)
      rw [mul_zero,mul_zero,zero_add] at e
      exact e.symm
    have p : a*1 + b*0 = f i (scalar 0) := h i j j
    have q : a*1 + b*1 = f i (scalar 0) := h i i i
    rw [mul_one,mul_zero,add_zero,z] at p
    rw [mul_one,mul_one,p,zero_add,z] at q
    exact ⟨p,q⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ _ => 0, fun _ _ _ => by rw [kernel,zero_mul,zero_mul,zero_add]⟩

end GravityProbe
#print axioms GravityProbe.exchange
#print axioms GravityProbe.sharedClock
#print axioms GravityProbe.reflection
#print axioms GravityProbe.calibrate
#print axioms GravityProbe.differenceOnly

/-! ### Eliminating the e-fold count

be38ddf:verified_model/world_model/cosmology.n 7–9 uses nₛ = N/(N+2)
and rₜ = nᵇ/(N+2)². Its numerator comes from the Hurwitz split
(stdlib/quaternions/hurwitz.n 28–33). Enumerate the actual pair labels
of FTN.Hamilton.Exact.Units. The choice to use one term per antipodal
pair in this observation is a physical input.
-/
namespace Cosmos
open FTN.Hamilton.Exact.Units FTN.Arithmetic

def labels : List Pair :=
  [.inl (false,false),.inl (false,true),.inl (true,false),.inl (true,true),
   .inr (false,false,false),.inr (false,false,true),.inr (false,true,false),.inr (false,true,true),
   .inr (true,false,false),.inr (true,false,true),.inr (true,true,false),.inr (true,true,true)]

theorem census : labels.Nodup ∧ (∀ p : Pair, p ∈ labels) ∧ labels.length = 8 + 3 + 1 := by
  refine ⟨by decide,?_,rfl⟩
  rintro (⟨a,b⟩|⟨a,b,c⟩)
  · cases a <;> cases b <;> (repeat' first | exact List.Mem.head .. | apply List.Mem.tail)
  · cases a <;> cases b <;> cases c <;> (repeat' first | exact List.Mem.head .. | apply List.Mem.tail)

-- Use a/(a+g) for the observed scalar index and p/q for the tensor ratio.
-- The two denominators are positive when g,q > 0. Fractions need not be reduced.
def Fit (n a g p q : Nat) :=
  a*(n+2) = (a+g)*n ∧ ((n+2)*(n+2))*p = labels.length*q ∧ 0 < q

private theorem recover (a g n : Nat) :
    a*(n+2) = (a+g)*n ↔ a*2 = g*n := by
  rw [Nat.mul_add,addMul]
  exact ⟨addCancel,congrArg (a*n + ·)⟩

private theorem swap (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [mulAssoc,← mulAssoc b,Nat.mul_comm b c,mulAssoc c,mulAssoc]

private theorem tensor {a g n : Nat} (hg : 0 < g) (h : a*2 = g*n) (p q : Nat) :
    ((n+2)*(n+2))*p = labels.length*q ↔ ((a+g)*(a+g))*p = 3*(g*g)*q := by
  have shift : g*(n+2) = 2*(a+g) := by
    rw [Nat.mul_add,← h,← addMul,Nat.mul_comm]
  have l : (g*g)*(((n+2)*(n+2))*p) = 4*(((a+g)*(a+g))*p) := by
    rw [← mulAssoc,swap g g,shift,swap 2 (a+g),mulAssoc (2*2)]
  have r : (g*g)*(labels.length*q) = 4*(3*(g*g)*q) := by
    rw [← mulAssoc,Nat.mul_comm (g*g),← mulAssoc 4,← mulAssoc 4]
    rfl
  constructor
  · intro e
    exact mulCancel (by decide : 0 < 4) (l.symm.trans ((congrArg (g*g * ·) e).trans r))
  · intro e
    exact mulCancel (Nat.mul_pos hg hg) (l.trans ((congrArg (4 * ·) e).trans r.symm))

-- d4e7889:world_model/lib/cluster5_cosmology_horizon.n 123–127
-- eliminates N algebraically. The integer model also needs divisibility.
theorem admissible {a g p q : Nat} (hg : 0 < g) :
    (∃ n, Fit n a g p q) ↔ 0 < q ∧ g ∣ a*2 ∧ ((a+g)*(a+g))*p = 3*(g*g)*q := by
  constructor
  · rintro ⟨n,l,r,hq⟩
    have h := (recover _ _ _).mp l
    exact ⟨hq,⟨n,h⟩,(tensor hg h p q).mp r⟩
  · rintro ⟨hq,⟨n,h⟩,r⟩
    exact ⟨n,(recover _ _ _).mpr h,(tensor hg h p q).mpr r,hq⟩

theorem unique {a g n m p q r s : Nat} (hg : 0 < g)
    (first : Fit n a g p q) (second : Fit m a g r s) : n = m :=
  mulCancel hg (((recover _ _ _).mp first.1).symm.trans ((recover _ _ _).mp second.1))

-- Conversely, a single exact point on rₜ = 3(1−nₛ)² fixes the numerator
-- among all laws rₜ = c/(N+2)² with the prescribed scalar index.
theorem coefficient {a g n p q c : Nat} (hg : 0 < g) (hq : 0 < q)
    (scalar : a*(n+2) = (a+g)*n) (ratio : ((n+2)*(n+2))*p = c*q) :
    ((a+g)*(a+g))*p = 3*(g*g)*q ↔ c = labels.length := by
  have fit := tensor hg ((recover _ _ _).mp scalar) p q
  constructor
  · intro h
    exact mulCancel hq ((Nat.mul_comm q c).trans
      (ratio.symm.trans ((fit.mpr h).trans (Nat.mul_comm _ _))))
  · rintro rfl
    exact fit.mp ratio

-- A rational e-fold count n/d has no divisibility obstruction.
def RationalFit (n d a g p q : Nat) :=
  0 < d ∧ 0 < q ∧ a*(n+2*d) = (a+g)*n ∧
    ((n+2*d)*(n+2*d))*p = labels.length*(d*d)*q

theorem rational {a g p q : Nat} (hg : 0 < g) :
    (∃ n d, RationalFit n d a g p q) ↔
    0 < q ∧ ((a+g)*(a+g))*p = 3*(g*g)*q := by
  have scale : ((2*(a+g))*(2*(a+g)))*p = 4*(((a+g)*(a+g))*p) := by
    rw [swap 2 (a+g),mulAssoc (2*2)]
  have rhs : labels.length*(g*g)*q = 4*(3*(g*g)*q) := by
    rw [← mulAssoc 4,← mulAssoc 4]
    rfl
  constructor
  · rintro ⟨n,d,hd,hq,index,tensorEq⟩
    rw [Nat.mul_add,addMul] at index
    have shift : g*(n+2*d) = d*(2*(a+g)) := by
      rw [Nat.mul_add,← addCancel index,← addMul,Nat.mul_comm (a+g),Nat.mul_comm 2 d,mulAssoc]
    have e := congrArg (g*g * ·) tensorEq
    change (g*g)*(((n+2*d)*(n+2*d))*p) = (g*g)*(labels.length*(d*d)*q) at e
    have move : (g*g)*(labels.length*(d*d)*q) = (d*d)*(labels.length*(g*g)*q) := by
      rw [← mulAssoc,← mulAssoc (d*d),Nat.mul_comm labels.length (d*d),
        Nat.mul_comm labels.length (g*g),← mulAssoc,← mulAssoc (d*d),
        Nat.mul_comm (g*g) (d*d)]
    rw [move,← mulAssoc,swap g g,shift,swap d (2*(a+g)),mulAssoc (d*d),scale,rhs] at e
    exact ⟨hq,mulCancel (by decide : 0 < 4) (mulCancel (Nat.mul_pos hd hd) e)⟩
  · rintro ⟨hq,e⟩
    refine ⟨2*a,g,hg,hq,?_,?_⟩
    · rw [← Nat.mul_add,← mulAssoc,Nat.mul_comm a 2,Nat.mul_comm (2*a)]
    · rw [← Nat.mul_add,scale,rhs,e]

-- nₛ = 1/4 and rₜ = 27/16 satisfy the consistency relation. Their
-- unshifted e-fold count would be 2/3, excluded by natural counts.
theorem separates :
    RationalFit 2 3 1 3 27 16 ∧ ¬ ∃ n, Fit n 1 3 27 16 := by
  refine ⟨⟨by decide,by decide,rfl,rfl⟩,fun h => ?_⟩
  have b := divisorBound (by decide : 0 < 1*2) ((admissible (by decide : 0 < 3)).mp h).2.1
  exact Nat.not_succ_le_self 2 b

-- Even under the prescribed numerator, a missing e-fold count leaves
-- distinct predictions, including two in the historical 55…60 window.
theorem distinct : Fit 53 53 2 12 3025 ∧ Fit 58 58 2 12 3600 ∧
    (12 : Nat)*3600 ≠ 12*3025 := by
  exact ⟨⟨rfl,rfl,by decide⟩,⟨rfl,rfl,by decide⟩,by decide⟩

end Cosmos
#print axioms Cosmos.census
#print axioms Cosmos.admissible
#print axioms Cosmos.unique
#print axioms Cosmos.rational
#print axioms Cosmos.separates
#print axioms Cosmos.distinct
#print axioms Cosmos.coefficient

/-! ### CatWISE and the information retained by a sky mask

f67ea2b:verified_model/world_model/ToE.n 235 gives the two mask terms of
be38ddf:verified_model/world_model/cosmology.n 12. Use the archive's
nonnegative integer model. The inputs and bands are external. The
stream specification in streams.n 7–15 supplies no catalogue here.
-/
namespace CatWISE
open FTN FTN.Arithmetic FTN.Erasure

def masked (k a b : Nat) (s : Nat × Nat) := k + (a*s.1 + b*s.2)

-- Two observations of the same unknown monopole and quadrupole. The
-- kinematic baseline and both sets of mask coefficients are known.
def pair (k a b c d : Nat) (s : Nat × Nat) :=
  (masked k a b s, masked k c d s)

private theorem separate {m n x y : Nat} (diff : m ≠ n)
    (e : m*x + n*y = m*y + n*x) : x = y := by
  have larger {u v : Nat} (lt : v < u) (h : u*x + v*y = u*y + v*x) : x = y := by
    obtain ⟨r,rfl⟩ := Nat.le.dest lt
    rw [Nat.add_assoc v 1 r, addMul v _ x, addMul v _ y, Nat.add_right_comm,
      Nat.add_right_comm (v*y), Nat.add_comm (v*y) (v*x)] at h
    exact mulCancel (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 r)) (addCancel h)
  rcases Nat.lt_trichotomy m n with h|h|h
  · exact larger h ((Nat.add_comm _ _).trans (e.symm.trans (Nat.add_comm _ _)))
  · exact (diff h).elim
  · exact larger h e

private theorem first {a b c d x y u v : Nat} (det : a*d ≠ b*c)
    (p : a*x + b*y = a*u + b*v) (q : c*x + d*y = c*u + d*v) : x = u := by
  have h := congr (congrArg (· + · : Nat → Nat → Nat) (congrArg (d * ·) p)) (congrArg (b * ·) q.symm)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,
    Nat.add_add_add_comm, Nat.add_add_add_comm (d*(a*u)),
    ← mulAssoc, ← mulAssoc, ← mulAssoc, ← mulAssoc,
    ← mulAssoc, ← mulAssoc, ← mulAssoc, ← mulAssoc,
    Nat.mul_comm d b, Nat.mul_comm d a,
    Nat.add_comm (b*d*y) (b*d*v)] at h
  exact separate det (addCancel ((Nat.add_comm _ _).trans (h.trans (Nat.add_comm _ _))))

theorem twoMasks (k a b c d : Nat) :
    Identifies (pair k a b c d) id ↔ a*d ≠ b*c := by
  refine (identifiesIff _ _).trans ?_
  constructor
  · intro inj eq
    have e : (b,0) = (0,a) := inj (b,0) (0,a) (by
      dsimp only [pair,masked]
      rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,
        Nat.zero_add,Nat.zero_add,Nat.add_zero,Nat.add_zero,
        Nat.mul_comm a b, Nat.mul_comm c b, ← eq, Nat.mul_comm d a])
    have f : (d,0) = (0,c) := inj (d,0) (0,c) (by
      dsimp only [pair,masked]
      rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,
        Nat.zero_add,Nat.zero_add,Nat.add_zero,Nat.add_zero,eq,Nat.mul_comm c d])
    have ha : a = 0 := congrArg Prod.snd e.symm
    have hb : b = 0 := congrArg Prod.fst e
    have hc : c = 0 := congrArg Prod.snd f.symm
    have hd : d = 0 := congrArg Prod.fst f
    rw [ha,hb,hc,hd] at inj
    exact Nat.noConfusion (congrArg Prod.fst (show (1,0) = (0,0) from inj _ _ rfl))
  · rintro det ⟨x,y⟩ ⟨u,v⟩ e
    have p := addCancel (c := k) (congrArg Prod.fst e)
    have q := addCancel (c := k) (congrArg Prod.snd e)
    exact Prod.ext (first det p q) (first (a := b) (b := a) (c := d) (d := c) (Ne.symm det)
      ((Nat.add_comm _ _).trans (p.trans (Nat.add_comm _ _)))
      ((Nat.add_comm _ _).trans (q.trans (Nat.add_comm _ _))))

-- No downstream reading of a single masked total can recover both
-- inputs over the unrestricted natural grid.
theorem oneMask {Y : Type} (k a b : Nat) (read : Nat → Y) :
    ¬ Identifies (fun s => read (masked k a b s)) id := by
  intro h
  apply (twoMasks k a b a b).mp _ (Nat.mul_comm a b)
  apply (identifiesIff _ _).mpr
  intro s t e
  exact (identifiesIff _ _).mp h s t (congrArg read (congrArg Prod.fst e))

-- be38ddf:verified_model/world_model/observations.n 13,86–89,194–196.
-- Dipoles use ten-thousandths. For the joint comparison take the
-- predicted kinematic dipole (73) as the denominator of the ratio.
def fits (n : Nat) := 140 ≤ n ∧ n ≤ 170 ∧ 195*73 ≤ 100*n ∧ 100*n ≤ 245*73

theorem compatible (a b : Nat) (s : Nat × Nat) :
    fits (masked 73 a b s) ↔ 70 ≤ a*s.1 + b*s.2 ∧ a*s.1 + b*s.2 ≤ 97 := by
  let m := a*s.1 + b*s.2
  change fits (73+m) ↔ 70 ≤ m ∧ m ≤ 97
  constructor
  · rintro ⟨_,hi,lo,_⟩
    refine ⟨Nat.le_of_not_gt (fun lt => ?_),Nat.le_of_not_gt (fun bad => Nat.not_le_of_lt (Nat.add_lt_add_left bad 73) hi)⟩
    have h : 100*(73+m) ≤ 100*(73+69) :=
      Nat.mul_le_mul_left 100 (Nat.add_le_add_left (Nat.le_of_lt_succ lt) 73)
    exact Nat.not_le_of_lt (by decide : 100*(73+69) < 195*73) (Nat.le_trans lo h)
  · rintro ⟨lo,hi⟩
    have l := Nat.add_le_add_left lo 73
    have r := Nat.add_le_add_left hi 73
    exact ⟨Nat.le_trans (by decide : 140 ≤ 73+70) l,r,
      Nat.le_trans (by decide : 195*73 ≤ 100*(73+70)) (Nat.mul_le_mul_left 100 l),
      Nat.le_trans (Nat.mul_le_mul_left 100 r) (by decide)⟩

theorem benchmark :
    masked 73 1 0 (82,0) = 155 ∧ fits 155 ∧ ¬ fits 73 ∧
    100*155 ≠ 215*73 ∧ 59 > (10 : Nat) :=
  ⟨rfl,⟨by decide,by decide,by decide,by decide⟩,fun h => (by decide : ¬ 140 ≤ 73) h.1,
    by decide,by decide⟩

-- The earlier sweep used a different baseline. Its raw dipole ratio
-- is slightly below 2.15. Both baselines pass the same ratio window.
-- The significance (tenths of sigma) changes sides of 5 for every
-- corrected score in the archived interval. No mask correction is
-- inferred from these comparisons.
-- d4e7889:world_model/lib/obs_horizon_and_astro_anomalies.n 188–192
-- and obs_2025_2026_external_and_catwise.n 55–65,150–156.
theorem earlier :
    721 + 829 = 1550 ∧ 195*721 ≤ 100*1550 ∧ 100*1550 + 15 = 215*721 ∧
    100*1550 ≤ 245*721 ∧ 71*10 = 59*12 + 2 ∧
    ∀ score : Nat, 33 ≤ score → score ≤ 36 → score < 50 ∧ 50 < 51 :=
  ⟨rfl,by decide,rfl,by decide,rfl,fun _ _ h =>
    ⟨Nat.lt_of_le_of_lt h (by decide),by decide⟩⟩
end CatWISE
#print axioms CatWISE.twoMasks
#print axioms CatWISE.compatible
#print axioms CatWISE.benchmark

#print axioms CatWISE.oneMask
#print axioms CatWISE.earlier

/-! The simultaneous one-sigma test from be38ddf:verified_model/world_model/streams.n.
A key is all information the predictor may use. Bounds use a common fixed-point
scale and origin. Rows may pool streams, repeated clocks or calibration runs.
No assumption of independence or a probability distribution enters feasibility. -/
namespace Streams
open FTN.Erasure

structure Row (X : Type) where
  key : X
  low : Nat
  high : Nat

variable {X : Type}

def Fits (rs : List (Row X)) (f : X → Nat) :=
  ∀ r ∈ rs, r.low ≤ f r.key ∧ f r.key ≤ r.high

def Compatible (rs : List (Row X)) :=
  ∀ r ∈ rs, ∀ s ∈ rs, r.key = s.key → r.low ≤ s.high

variable [DecidableEq X]

private def larger (a b : Nat) := if a ≤ b then b else a

private theorem largerIff (a b n : Nat) : larger a b ≤ n ↔ a ≤ n ∧ b ≤ n := by
  by_cases e : a ≤ b
  · rw [larger,ite_eq_left e]
    exact ⟨fun h => ⟨Nat.le_trans e h,h⟩, fun h => h.2⟩
  · rw [larger,ite_eq_right e]
    exact ⟨fun h => ⟨h,Nat.le_trans (Nat.le_of_not_ge e) h⟩, fun h => h.1⟩

def floorAt (x : X) : List (Row X) → Nat
  | [] => 0
  | r :: rs => if r.key = x then larger r.low (floorAt x rs) else floorAt x rs

theorem floorIff (x : X) (rs : List (Row X)) (n : Nat) :
    floorAt x rs ≤ n ↔ ∀ r ∈ rs, r.key = x → r.low ≤ n := by
  induction rs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => Nat.zero_le _⟩
  | cons r rs ih =>
    by_cases e : r.key = x
    · rw [floorAt,ite_eq_left e]
      constructor
      · intro h s mem
        cases mem with
        | head => exact fun _ => ((largerIff _ _ _).mp h).1
        | tail _ p => exact ih.mp (((largerIff _ _ _).mp h).2) s p
      · intro h
        exact (largerIff _ _ _).mpr ⟨h r (.head _) e, ih.mpr (fun s p => h s (.tail _ p))⟩
    · rw [floorAt,ite_eq_right e]
      constructor
      · intro h s mem
        cases mem with
        | head => exact fun eq => False.elim (e eq)
        | tail _ p => exact ih.mp h s p
      · exact fun h => ih.mpr (fun s p => h s (.tail _ p))

theorem feasible (rs : List (Row X)) :
    (∃ f, Fits rs f) ↔ Compatible rs := by
  constructor
  · rintro ⟨f,h⟩ r hr s hs e
    exact Nat.le_trans (h r hr).1 (e.symm ▸ (h s hs).2 : f r.key ≤ s.high)
  · intro h
    refine ⟨fun x => floorAt x rs,fun r hr => ⟨?_,?_⟩⟩
    · exact (floorIff r.key rs _).mp (Nat.le_refl _) r hr rfl
    · exact (floorIff r.key rs _).mpr (fun s hs e => h s hs r hr e)

-- A requested value can be added to the whole calibration set exactly
-- when it lies in the band of every calibration row at that key.
theorem extend (rs : List (Row X)) (ok : Compatible rs) (x : X) (n : Nat) :
    (∃ f, Fits rs f ∧ f x = n) ↔
    ∀ r ∈ rs, r.key = x → r.low ≤ n ∧ n ≤ r.high := by
  constructor
  · rintro ⟨f,h,rfl⟩ r hr e
    rw [← e]
    exact h r hr
  · intro h
    obtain ⟨f,hf⟩ := (feasible rs).mpr ok
    refine ⟨fun y => if y = x then n else f y,fun r hr => ?_,ite_eq_left rfl⟩
    dsimp only
    by_cases e : r.key = x
    · rw [ite_eq_left e]; exact h r hr e
    · rw [ite_eq_right e]; exact hf r hr

private theorem tightOrSlack (rs : List (Row X)) (x : X) (n : Nat) :
    (∃ r ∈ rs, r.key = x ∧ r.high ≤ n) ∨ ∀ r ∈ rs, r.key = x → n < r.high := by
  induction rs with
  | nil => exact .inr (fun _ h => nomatch h)
  | cons r rs ih =>
    cases ih with
    | inl h =>
      obtain ⟨s,p,e,b⟩ := h
      exact .inl ⟨s,.tail _ p,e,b⟩
    | inr h =>
      by_cases e : r.key = x ∧ r.high ≤ n
      · exact .inl ⟨r,.head _,e⟩
      · right
        intro s mem
        cases mem with
        | head => exact fun eq => Nat.lt_of_not_ge (fun p => e ⟨eq,p⟩)
        | tail _ p => exact h _ p

-- All admissible predictors receive the same calibration evidence.
-- A held-out reading is identified iff some upper bound meets the
-- greatest lower bound at its key. No row at the key leaves it free.
theorem heldOut (rs : List (Row X)) (ok : Compatible rs) (x : X) :
    Identifies (fun _ : Subtype (Fits rs) => ()) (fun f => f.val x) ↔
      ∃ r ∈ rs, r.key = x ∧ r.high = floorAt x rs := by
  have bounds (f : Subtype (Fits rs)) : floorAt x rs ≤ f.val x ∧
      ∀ r ∈ rs, r.key = x → f.val x ≤ r.high := by
    have p := (extend rs ok x (f.val x)).mp ⟨_,f.property,rfl⟩
    exact ⟨(floorIff x rs _).mpr (fun r hr e => (p r hr e).1),
      fun r hr e => (p r hr e).2⟩
  refine (identifiesIff _ _).trans ?_
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (feasible rs).mpr ok
    have bf := bounds ⟨f,hf⟩
    have lo := (floorIff x rs _).mp (Nat.le_refl _)
    cases tightOrSlack rs x (floorAt x rs) with
    | inl p =>
      obtain ⟨r,hr,e,b⟩ := p
      exact ⟨r,hr,e,Nat.le_antisymm b (Nat.le_trans bf.1 (bf.2 r hr e))⟩
    | inr p =>
      obtain ⟨g,hg,eg⟩ := (extend rs ok x _).mpr
        (fun r hr e => ⟨lo r hr e,Nat.le_trans bf.1 (bf.2 r hr e)⟩)
      obtain ⟨k,hk,ek⟩ := (extend rs ok x _).mpr
        (fun r hr e => ⟨Nat.le.step (lo r hr e),p r hr e⟩)
      exact False.elim (Nat.succ_ne_self _ (ek.symm.trans ((h ⟨k,hk⟩ ⟨g,hg⟩ rfl).trans eg)))
  · rintro ⟨r,hr,e,b⟩ f g _
    have unique (a : Subtype (Fits rs)) := Nat.le_antisymm
      (bounds a).1 (Nat.le_trans ((bounds a).2 r hr e) (Nat.le_of_eq b))
    exact (unique f).symm.trans (unique g)

-- Two distinct objects at the same published zHD = zHEL = 0.01826.
-- 2d10bd5:physics/ToE/src/suite/data/pantheon_plus.dat:250–251,
-- SHA-256 1cb0fc379ef066afdc2ffd1857681cc478024570d8a3eba284fb645775198cf8.
-- 2010ai and ASASSN-17co both pass the noncalibrator cut of cosmology.py.
-- MU_SH0ES and m_b_corr with their diagonal errors, in millionths.
-- These are transcribed catalogue columns, not raw detector signals.
def band (k center err : Nat) : Row Nat := ⟨k, center - err, center + err⟩
def mu₁ := band 1826 34979200 218480
def mu₂ := band 1826 34200500 280568
def mag₁ := band 1826 15726200 216805
def mag₂ := band 1826 14947500 279266

theorem pantheon :
    mu₁.low = mu₂.high + 279652 ∧ mag₁.low = mag₂.high + 282629 ∧
    ¬ (∃ f, Fits [mu₁,mu₂] f) ∧ ¬ (∃ f, Fits [mag₁,mag₂] f) := by
  refine ⟨rfl,rfl,fun h => ?_,fun h => ?_⟩
  · exact (show ¬ mu₁.low ≤ mu₂.high by decide)
      ((feasible _).mp h _ (.head _) _ (.tail _ (.head _)) rfl)
  · exact (show ¬ mag₁.low ≤ mag₂.high by decide)
      ((feasible _).mp h _ (.head _) _ (.tail _ (.head _)) rfl)

-- The gap persists even for unquantized predictions in any transitive
-- order reflecting the order on the published endpoints.
theorem conflict {Y : Type} (le : Y → Y → Prop) (embed : Nat → Y)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (reflect : ∀ i j, le (embed i) (embed j) → i ≤ j)
    (p : Y) : ¬ (le (embed mu₁.low) p ∧ le p (embed mu₂.high)) := by
  exact fun h => (show ¬ mu₁.low ≤ mu₂.high by decide)
    (reflect _ _ (trans _ _ _ h.1 h.2))

-- streams.n:8–9 divides diagonal chi-square by row count. For a nonempty
-- list of standardized residuals, each within one sigma, the additional
-- mean-square test is automatic. State it with the denominator cleared.
section
open FTN.Hamilton FTN.Hamilton.Scalar FTN.Hamilton.OrderedScalar
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R] [OrderedScalar R]

def total (f : R → R) : List R → R
  | [] => 0
  | r :: rs => f r + total f rs

theorem meanSquare (rs : List R) (within : ∀ r ∈ rs, nonneg (1 + -(r*r))) :
    nonneg (total (fun _ => 1) rs + -total (fun r => r*r) rs) := by
  induction rs with
  | nil =>
    rw [total,total,neg_zero,zero_add]
    exact (zero_mul (0:R)) ▸ sq_nonneg (0:R)
  | cons r rs ih =>
    rw [total,total,neg_add,interchange]
    exact sum (within r (.head _)) (ih (fun s hs => within s (.tail _ hs)))

-- Four standardized residuals (2,0,0,0) give a mean square of one.
theorem converseFails :
    total (fun r : Int => r*r) [2,0,0,0] = total (fun _ : Int => 1) [2,0,0,0] ∧
    ¬ ((2:Int)*2 ≤ 1) := ⟨rfl,by decide⟩
end

end Streams
#print axioms Streams.floorIff
#print axioms Streams.feasible
#print axioms Streams.extend
#print axioms Streams.heldOut
#print axioms Streams.pantheon
#print axioms Streams.conflict
#print axioms Streams.meanSquare
#print axioms Streams.converseFails

/-! ### Yang–Mills. A finite crossing and the deferred continuum question

The two products below occur in d4e7889:world_model/lib/ym_mass_gap_foundations.n
218–223 and ym_vortex_and_obstructions.n 220–230. Work with twice the
difference of real parts so the identity also applies to integer chains.
-/
namespace YangMills
open FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion ToN.Compass

section
variable {R : Type} [Zero R] [One R] [Add R] [Mul R] [Neg R] [Scalar R]

def crossing (p q : Q R) :=
  (mul (mul (mul p q) (conj p)) q).w + -(norm p * (mul q q).w)

private theorem minusDot (a b : Q R) : dot (neg a) b = -dot a b := by
  conv => lhs; simp only [dot,neg,neg_mul]
  conv => rhs; simp only [dot,neg_add]

private theorem opposite (u v : Q R) : mul (neg u) v = neg (mul u v) := by
  have m (z : Q R) : neg z = scale (-1) z := by
    apply Q.eq <;> dsimp only [neg,scale] <;> rw [neg_mul,one_mul]
  rw [m,homogeneous,← m]

private theorem projection (p q : Q R) : crossing p q = -dot (delta p q) (mul q p) := by
  let d := mul (delta p q) (conj p)
  have pure : d.w = 0 := by
    rw [show d.w = dot (delta p q) p from (dot_conj _ _).symm,cyclic,symmetric,perpendicular]
  have h : (mul d q).w = -dot d q := by
    dsimp only [mul,dot]
    rw [pure,zero_mul,zero_add,zero_add,neg_add,neg_add]
  have eq : dot d q = dot (delta p q) (mul q p) := by
    rw [dot_conj,dot_conj,reverse,← associative]
  rw [eq] at h
  rw [← h]
  unfold d delta
  rw [linear,opposite,linear,opposite,associative q p,product_conj,right_scalar,homogeneous]
  rfl

theorem crossingExact (p q : Q R) : two * crossing p q = norm (delta p q) := by
  have h : dot (delta p q) (mul p q) = -dot (delta p q) (mul q p) := by
    rw [delta,dot_add,dot_add,minusDot,minusDot,neg_add,neg_neg,symmetric (mul q p) (mul p q)]
    change norm (mul p q) + -_ = -_ + norm (mul q p)
    rw [multiplicative,multiplicative,mul_comm (norm q),add_comm]
  have e : norm (delta p q) = dot (delta p q) (mul p q) + -dot (delta p q) (mul q p) := by
    change dot (add _ _) (delta p q) = _
    rw [dot_add,minusDot,symmetric (mul p q),symmetric (mul q p)]
  rw [e,h,projection,two,add_mul,one_mul]

theorem crossingZero [OrderedScalar R] (p q : Q R) :
    crossing p q = 0 ↔ mul p q = mul q p := by
  refine Iff.trans ?_ (((definite (delta p q)).trans (zeroDifference _ _)))
  rw [← crossingExact]
  exact ⟨fun h => by rw [h,mul_zero],
    fun h => (OrderedScalar.domain h).resolve_left two_pos.2⟩

theorem crossingTurn [OrderedScalar R] (p q : Q R) :
    crossing p q = two * norm (cross p q) := by
  have e := crossingExact p q
  rw [commuteDiff,norm,dot_scale,symmetric,dot_scale] at e
  have z : two * (crossing p q + -(two * norm (cross p q))) = 0 := by
    rw [mul_add, mul_neg, e]; exact add_neg _
  have d := (OrderedScalar.domain z).resolve_left two_pos.2
  exact cancel ((add_comm _ _).trans (d.trans (neg_add_self _).symm))

theorem crossingNonnegative [OrderedScalar R] (p q : Q R) :
    OrderedScalar.nonneg (crossing p q) := by
  rw [crossingTurn]
  exact OrderedScalar.product two_pos.1 (norm_nonneg _)

end

open N FTN.Chains in
theorem chainCrossing {x y : Category} (h : Chain x) (g : Chain y) :
    crossing (value A B x h) (value A B y g) = 0 ↔ act x y = act y x := by
  refine (crossingZero _ _).trans ?_
  rw [← valueAct A B h g,← valueAct A B g h]
  constructor
  · exact faithful _ _
  · intro e
    have same {a b} (p : Chain a) (q : Chain b) (eq : a = b) :
        value A B a p = value A B b q := by cases eq; rfl
    exact same _ _ e

-- Integer unit probes in the two-generator reading. The equal direction
-- gives zero, whereas the two orthogonal generators give two.
theorem probes : crossing i (i : Q Int) = 0 ∧ crossing i (j : Q Int) = 2 :=
  ⟨rfl,rfl⟩

/-! The archived scale record (ym_mass_gap_foundations.n 555–572) asks
for positivity at each index of a supplied type. That type may be empty.
Even on all natural indices, pointwise positivity does not give a common
lower bound in physical units. For the test energies 1/(n+1), a proposed
bound 1/d reads n+1 ≤ d after clearing denominators. -/
theorem finiteCutoffs :
    (∀ k : Nat, ∃ d : Nat, 0 < d ∧ ∀ n ≤ k, n+1 ≤ d) ∧
    ¬ (∃ d : Nat, 0 < d ∧ ∀ n : Nat, n+1 ≤ d) := by
  refine ⟨fun k => ⟨k+1,Nat.zero_lt_succ _,fun _ h => Nat.succ_le_succ h⟩,?_⟩
  rintro ⟨d,_,h⟩
  exact Nat.not_succ_le_self d (h d)

/-! This is only the spectral part of the deferred question. The future
construction must fix the gauge group and physical units, construct a
nontrivial four-dimensional continuum theory, and identify the full
spectrum of its positive Hamiltonian, including continuous spectrum.
The energy type is intended to be the ordered reals. No continuum model,
existence claim or proof of a mass gap is provided here. -/
structure Spectrum (E : Type) [Zero E] [LT E] where
  support : E → Prop
  vacuum : support 0
  positiveEnergy : ∀ e, support e → e = 0 ∨ 0 < e
  excitation : ∃ e, support e ∧ 0 < e

-- Fix the actual spectrum before asking for a threshold.
def MassGap {E : Type} [Zero E] [LT E] (S : Spectrum E) :=
  ∃ m : E, 0 < m ∧ ∀ e, S.support e → 0 < e → ¬ e < m

end YangMills
#print axioms YangMills.crossingExact
#print axioms YangMills.crossingZero
#print axioms YangMills.chainCrossing
#print axioms YangMills.crossingTurn
#print axioms YangMills.crossingNonnegative
#print axioms YangMills.probes
#print axioms YangMills.finiteCutoffs
