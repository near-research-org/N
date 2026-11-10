/-
Namespaced copy of outputs/proof-foundations/FundamentalTheorem.lean.
Source SHA-256: 8d344bd4bd8099029eccc141c310579c7b4e55115c6661d51731a2fd87e20f66.
Only namespace isolation and explicit root references have been changed.
The original source remains unmodified.
-/
namespace PrimeFoundation

/-
The fundamental theorem of mathematics, in plain Lean with no libraries.

The foundation is one inference rule, `1`, and a space with one axis per
prime. With no input the rule mints a mark, and given a mark it mints the
next; it mints the axes the same way, one after another. Every object is a
point in the space: a whole number of steps along each axis, finitely many
steps in total. Composition adds the steps along each axis and never mixes
axes, so it commutes. The axioms that derive every point but the origin,
none of which follows from the others, are exactly the points one step along
one axis, and there is no last axis.

There is only the one rule, named by what it is given. Given a mark it is
adding one; given two axioms it is multiplication, which gives exactly the
points of two steps; given a theorem as an input it is what this theory calls
exponentiation, and every point of three or more steps needs it.

The naturals come after, as the bridge. The rule grows a tree from 1 in which
every natural picks its own path, and the branches from the root are the
primes. Reading the `k`-th axis as the `k`-th prime, every point multiplies
out to one natural from 1 up, every natural from 1 up comes from exactly one
point, and composition becomes multiplication.

Each prime `p` is a dial with `p` notches. Each next mark clicks every dial
one notch, and `p` clicks are a whole turn, so a natural sits on the `p`-dial
at a fraction of a turn with the whole turns dropped. Clicks add, and a
natural is home exactly when `p` divides it; a point is home exactly when it
takes a step along `p`'s axis.
-/

/-! ## The space

The rule `1` mints the axes one after another, one axis for each prime. A
point of the space is a whole number of steps along each axis, finitely many
steps in total. A point is written as its list of steps, each step named by
the axis it is taken along, from the first axis up, so the origin is the
empty list. Here Lean's naturals only count steps and name each axis by its
place in line. -/

/-- `Rises b ks`: every axis in `ks` is at least `b` and at least the one
before it. -/
inductive Rises : Nat → List Nat → Prop
  | nil {b} : Rises b []
  | cons {b k ks} : b ≤ k → Rises k ks → Rises b (k :: ks)

theorem Rises.weaken {b c : Nat} {ks : List Nat} (h : Rises c ks) (hbc : b ≤ c) :
    Rises b ks := by
  cases h with
  | nil => exact .nil
  | cons hck hk => exact .cons (Nat.le_trans hbc hck) hk

/-- Dropping the first step leaves steps that still rise. -/
theorem Rises.tail {b k : Nat} {ks : List Nat} (h : Rises b (k :: ks)) : Rises b ks := by
  cases h with
  | cons hbk hk => exact hk.weaken hbk

theorem lt_of_ble_false {k j : Nat} (h : Nat.ble k j = false) : j < k :=
  Nat.gt_of_not_le (Nat.not_le_of_not_ble_eq_true fun h' => Bool.noConfusion (h.symm.trans h'))

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- Put one step along axis `k` among the steps `js`, keeping them in order. -/
def place (k : Nat) : List Nat → List Nat
  | [] => [k]
  | j :: js => bif Nat.ble k j then k :: j :: js else j :: place k js

/-- Put the steps `ks` among the steps `js`. -/
def merge : List Nat → List Nat → List Nat
  | [], js => js
  | k :: ks, js => place k (merge ks js)

theorem rises_place {k : Nat} : ∀ {b : Nat} {js : List Nat}, Rises b js → b ≤ k →
    Rises b (place k js)
  | _, [], _, hbk => .cons hbk .nil
  | _, j :: js, .cons hbj hj, hbk => by
    show Rises _ (bif Nat.ble k j then k :: j :: js else j :: place k js)
    cases h : Nat.ble k j with
    | true => exact .cons hbk (.cons (Nat.le_of_ble_eq_true h) hj)
    | false => exact .cons hbj (rises_place hj (Nat.le_of_lt (lt_of_ble_false h)))

theorem rises_merge {b : Nat} {js : List Nat} (hj : Rises b js) :
    ∀ {ks : List Nat}, Rises b ks → Rises b (merge ks js)
  | [], _ => hj
  | _ :: _, .cons hbk hk => rises_place (rises_merge hj (hk.weaken hbk)) hbk

/-- A step along an axis no later than all the others goes first. -/
theorem place_front {k : Nat} : ∀ {js : List Nat}, Rises k js → place k js = k :: js
  | [], _ => rfl
  | j :: js, .cons hkj _ => by
    show (bif Nat.ble k j then k :: j :: js else j :: place k js) = k :: j :: js
    rw [Nat.ble_eq_true_of_le hkj]
    rfl

theorem length_place (k : Nat) : ∀ js : List Nat, (place k js).length = js.length + 1
  | [] => rfl
  | j :: js => by
    show (bif Nat.ble k j then k :: j :: js else j :: place k js).length = js.length + 1 + 1
    cases Nat.ble k j with
    | true => rfl
    | false => show (place k js).length + 1 = _; rw [length_place k js]

theorem length_merge (js : List Nat) : ∀ ks : List Nat,
    (merge ks js).length = ks.length + js.length
  | [] => (Nat.zero_add _).symm
  | k :: ks => by
    show (place k (merge ks js)).length = ks.length + 1 + js.length
    rw [length_place, length_merge js ks, Nat.succ_add]

/-- How many steps the list `js` takes along axis `k`. -/
def along (k : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => bif Nat.beq j k then along k js + 1 else along k js

theorem along_swap (k i j : Nat) (l : List Nat) : along k (i :: j :: l) = along k (j :: i :: l) := by
  show (bif Nat.beq i k then (bif Nat.beq j k then along k l + 1 else along k l) + 1
      else (bif Nat.beq j k then along k l + 1 else along k l)) =
    (bif Nat.beq j k then (bif Nat.beq i k then along k l + 1 else along k l) + 1
      else (bif Nat.beq i k then along k l + 1 else along k l))
  cases Nat.beq i k <;> cases Nat.beq j k <;> rfl

theorem along_place (k j : Nat) : ∀ l : List Nat, along k (place j l) = along k (j :: l)
  | [] => rfl
  | i :: is => by
    show along k (bif Nat.ble j i then j :: i :: is else i :: place j is) = along k (j :: i :: is)
    cases Nat.ble j i with
    | true => rfl
    | false =>
      show (bif Nat.beq i k then along k (place j is) + 1 else along k (place j is)) = _
      rw [along_place k j is]
      exact along_swap k i j is

/-- Merging adds the steps along each axis. -/
theorem along_merge (k : Nat) (js : List Nat) : ∀ ks : List Nat,
    along k (merge ks js) = along k ks + along k js
  | [] => (Nat.zero_add _).symm
  | i :: ks => by
    show along k (place i (merge ks js)) = along k (i :: ks) + along k js
    rw [along_place]
    show (bif Nat.beq i k then along k (merge ks js) + 1 else along k (merge ks js)) =
      (bif Nat.beq i k then along k ks + 1 else along k ks) + along k js
    rw [along_merge k js ks]
    cases Nat.beq i k with
    | true => exact (Nat.succ_add _ _).symm
    | false => rfl

theorem along_head (k : Nat) (l : List Nat) : 1 ≤ along k (k :: l) := by
  show 1 ≤ (bif Nat.beq k k then along k l + 1 else along k l)
  rw [beq_self]
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- No steps along an axis before the first one taken. -/
theorem along_before {k b : Nat} {l : List Nat} (h : Rises b l) (hkb : k < b) : along k l = 0 := by
  induction h with
  | nil => rfl
  | @cons b j js hbj _ ih =>
    show (bif Nat.beq j k then along k js + 1 else along k js) = 0
    cases h : Nat.beq j k with
    | true =>
      rw [Nat.eq_of_beq_eq_true h] at hbj
      exact absurd (Nat.lt_of_lt_of_le hkb hbj) (Nat.lt_irrefl k)
    | false => exact ih (Nat.lt_of_lt_of_le hkb hbj)

/-- A point is fixed by how many steps it takes along each axis. -/
theorem Rises.eq_of_along {b c : Nat} {ks js : List Nat} (hk : Rises b ks) (hj : Rises c js)
    (h : ∀ i, along i ks = along i js) : ks = js := by
  induction ks generalizing b c js with
  | nil =>
    cases hj with
    | nil => rfl
    | @cons _ j js _ _ =>
      have hh := along_head j js
      rw [← h j] at hh
      exact absurd hh (Nat.not_succ_le_zero 0)
  | cons k ks ih =>
    cases hj with
    | nil =>
      have hh := along_head k ks
      rw [h k] at hh
      exact absurd hh (Nat.not_succ_le_zero 0)
    | @cons _ j js _ hj' =>
      cases hk with
      | cons _ hk' =>
      have hkj : k = j := by
        cases Nat.lt_or_ge k j with
        | inl hlt =>
          have hh := along_head k ks
          rw [h k, along_before (.cons (Nat.le_refl j) hj') hlt] at hh
          exact absurd hh (Nat.not_succ_le_zero 0)
        | inr hge =>
          cases Nat.lt_or_ge j k with
          | inl hlt =>
            have hh := along_head j js
            rw [← h j, along_before (.cons (Nat.le_refl k) hk') hlt] at hh
            exact absurd hh (Nat.not_succ_le_zero 0)
          | inr hle => exact Nat.le_antisymm hle hge
      subst hkj
      have ht : ∀ i, along i ks = along i js := by
        intro i
        have hi := h i
        revert hi
        show (bif Nat.beq k i then along i ks + 1 else along i ks) =
          (bif Nat.beq k i then along i js + 1 else along i js) → _
        cases Nat.beq k i with
        | true => exact Nat.succ.inj
        | false => exact id
      rw [ih hk' hj' ht]

/-- A point: its steps, listed axis by axis from the first axis up. -/
structure Point where
  steps : List Nat
  rises : Rises 0 steps

namespace Point

/-- Two points are the same when they take the same steps. -/
theorem ext : ∀ {p q : Point}, p.steps = q.steps → p = q
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- The origin: no steps at all. -/
def origin : Point := ⟨[], .nil⟩

/-- One step along axis `k`. -/
def axis (k : Nat) : Point := ⟨[k], .cons (Nat.zero_le k) .nil⟩

/-- `p` is one step along one axis. -/
def IsAxis (p : Point) : Prop := ∃ k, p = axis k

/-- How many steps a point takes in total. -/
def size (p : Point) : Nat := p.steps.length

/-- Composition: take the steps of both points, axis by axis. -/
def compose (a b : Point) : Point := ⟨merge a.steps b.steps, rises_merge b.rises a.rises⟩

/-- Composition adds the steps along each axis and never mixes axes. -/
theorem along_compose (k : Nat) (a b : Point) :
    along k (compose a b).steps = along k a.steps + along k b.steps :=
  along_merge k b.steps a.steps

/-- So composition commutes. -/
theorem compose_comm (a b : Point) : compose a b = compose b a :=
  ext (Rises.eq_of_along (compose a b).rises (compose b a).rises fun k =>
    (along_compose k a b).trans ((Nat.add_comm _ _).trans (along_compose k b a).symm))

theorem compose_assoc (a b c : Point) : compose (compose a b) c = compose a (compose b c) :=
  ext (Rises.eq_of_along (compose (compose a b) c).rises (compose a (compose b c)).rises fun k => by
    rw [along_compose, along_compose, along_compose, along_compose, Nat.add_assoc])

/-- The origin changes nothing. -/
theorem compose_origin (a : Point) : compose origin a = a := rfl

theorem size_compose (a b : Point) : size (compose a b) = size a + size b :=
  length_merge b.steps a.steps

theorem size_pos {p : Point} (h : p ≠ origin) : 1 ≤ size p := by
  cases p with
  | mk steps rises =>
    cases steps with
    | nil => exact absurd rfl h
    | cons k ks => exact Nat.succ_le_succ (Nat.zero_le _)

theorem IsAxis.ne_origin {p : Point} : IsAxis p → p ≠ origin
  | ⟨_, h⟩, h' => nomatch congrArg steps (h.symm.trans h')

theorem IsAxis.size {p : Point} : IsAxis p → size p = 1
  | ⟨_, h⟩ => h ▸ rfl

/-! ## The theorem -/

/-- What the rule `1` derives from the axioms `A`: each axiom, and the
composite of any two points already derived. -/
inductive Derives (A : Point → Prop) : Point → Prop
  | given {p} : A p → Derives A p
  | rule {a b} : Derives A a → Derives A b → Derives A (compose a b)

theorem Derives.mono {A B : Point → Prop} (hAB : ∀ p, A p → B p) {p : Point}
    (h : Derives A p) : Derives B p := by
  induction h with
  | given ha => exact .given (hAB _ ha)
  | rule _ _ iha ihb => exact .rule iha ihb

/-- If no axiom is the origin, everything derived takes a step. -/
theorem Derives.size_pos {A : Point → Prop} (hA : ∀ a, A a → a ≠ origin) {p : Point}
    (h : Derives A p) : 1 ≤ size p := by
  induction h with
  | given ha => exact Point.size_pos (hA _ ha)
  | rule _ _ iha _ => rw [size_compose]; exact Nat.le_trans iha (Nat.le_add_right _ _)

/-- A derived point of one step is an axiom, since a composite takes at least
two steps. -/
theorem Derives.single {A : Point → Prop} (hA : ∀ a, A a → a ≠ origin) {p : Point}
    (h : Derives A p) (hs : size p = 1) : A p := by
  cases h with
  | given ha => exact ha
  | rule ha hb =>
    have h2 := Nat.add_le_add (ha.size_pos hA) (hb.size_pos hA)
    rw [← size_compose, hs] at h2
    exact absurd h2 (Nat.not_succ_le_self 1)

/-- A derivation only uses axioms no bigger than what it derives. -/
theorem Derives.small {A : Point → Prop} {p : Point} (h : Derives A p) :
    Derives (fun x => A x ∧ size x ≤ size p) p := by
  induction h with
  | given ha => exact .given ⟨ha, Nat.le_refl _⟩
  | @rule a b _ _ iha ihb =>
    refine .rule (iha.mono fun x hx => ⟨hx.1, ?_⟩) (ihb.mono fun x hx => ⟨hx.1, ?_⟩)
    · rw [size_compose]; exact Nat.le_trans hx.2 (Nat.le_add_right _ _)
    · rw [size_compose]; exact Nat.le_trans hx.2 (Nat.le_add_left _ _)

/-- A point is its first step composed with the rest. -/
theorem split_first {k : Nat} {ks : List Nat} (h : Rises 0 (k :: ks)) :
    (⟨k :: ks, h⟩ : Point) = compose (axis k) ⟨ks, h.tail⟩ := by
  cases h with
  | cons _ hk => exact ext (place_front hk).symm

theorem axes_derive_steps : ∀ (ks : List Nat) (hr : Rises 0 ks), ks ≠ [] →
    Derives IsAxis ⟨ks, hr⟩
  | [], _, h => absurd rfl h
  | [k], _, _ => .given ⟨k, rfl⟩
  | k :: j :: js, hr, _ => by
    rw [split_first hr]
    exact .rule (.given ⟨k, rfl⟩) (axes_derive_steps (j :: js) _ fun h => nomatch h)

/-- The axis points derive every point but the origin. -/
theorem axes_derive (p : Point) (hp : p ≠ origin) : Derives IsAxis p := by
  cases p with
  | mk ks hr => exact axes_derive_steps ks hr fun h => hp (ext h)

/-- No axis follows from the other axes. -/
theorem axes_independent (a : Point) (ha : IsAxis a) :
    ¬ Derives (fun x => IsAxis x ∧ x ≠ a) a :=
  fun h => (h.single (fun _ hx => hx.1.ne_origin) ha.size).2 rfl

/-- Any set of axioms that derives every point but the origin, where no
axiom follows from the others, is exactly the axis points. -/
theorem axioms_are_axes (A : Point → Prop)
    (hA : ∀ a, A a → a ≠ origin)
    (derives : ∀ p, p ≠ origin → Derives A p)
    (independent : ∀ a, A a → ¬ Derives (fun x => A x ∧ x ≠ a) a) :
    ∀ p, A p ↔ IsAxis p := by
  intro p
  constructor
  · intro hp
    cases p with
    | mk ks hr =>
      cases ks with
      | nil => exact absurd rfl (hA _ hp)
      | cons k ks =>
        cases ks with
        | nil => exact ⟨k, rfl⟩
        | cons j js =>
          exfalso
          have hq : (⟨j :: js, hr.tail⟩ : Point) ≠ origin :=
            fun h => nomatch congrArg steps h
          have hk : A (axis k) :=
            (derives _ (IsAxis.ne_origin ⟨k, rfl⟩)).single hA rfl
          have hne : axis k ≠ ⟨k :: j :: js, hr⟩ := fun h => by
            have h1 := congrArg size h
            exact nomatch Nat.succ.inj h1
          have rest : Derives (fun x => A x ∧ x ≠ ⟨k :: j :: js, hr⟩) ⟨j :: js, hr.tail⟩ :=
            (derives _ hq).small.mono fun x hx => ⟨hx.1, fun h => by
            have h2 := hx.2
            rw [h] at h2
            exact Nat.not_succ_le_self _ h2⟩
          have whole := Derives.rule (.given ⟨hk, hne⟩) rest
          rw [← split_first hr] at whole
          exact independent _ hp whole
  · intro ⟨k, hk⟩
    rw [hk]
    exact (derives _ (IsAxis.ne_origin ⟨k, rfl⟩)).single hA rfl

/-- There is no last axis: past the first `k + 1` axes there is another. -/
theorem axes_infinite (k : Nat) : ∃ p, IsAxis p ∧ ∀ j, j ≤ k → p ≠ axis j :=
  ⟨axis (k + 1), ⟨k + 1, rfl⟩, fun j hj h => by
    have hkj := (List.cons.inj (congrArg steps h)).1
    rw [← hkj] at hj
    exact Nat.not_succ_le_self k hj⟩

/-- So the axis points are the one and only such set of axioms. -/
theorem fundamental_theorem :
    (∀ p, p ≠ origin → Derives IsAxis p) ∧
    (∀ a, IsAxis a → ¬ Derives (fun x => IsAxis x ∧ x ≠ a) a) ∧
    (∀ A : Point → Prop, (∀ a, A a → a ≠ origin) → (∀ p, p ≠ origin → Derives A p) →
      (∀ a, A a → ¬ Derives (fun x => A x ∧ x ≠ a) a) → ∀ p, A p ↔ IsAxis p) ∧
    (∀ k, ∃ p, IsAxis p ∧ ∀ j, j ≤ k → p ≠ axis j) :=
  ⟨axes_derive, axes_independent, axioms_are_axes, axes_infinite⟩

/-! ## One rule, named by its inputs

There is only the one rule; the names are for what it is given. Given a mark,
`1` mints the next mark, which is adding one. Given two axioms, composing them
is multiplication, and it gives exactly the points of two steps. Given a
theorem, a point already composed, as an input, it is what this theory calls
exponentiation, and only that reaches the deeper composites such as 2 · 2 · 2
or 2 · 3 · 5: no derivation of a point of three or more steps gets by without
it. Steps that are given an axiom first reach every point but the origin. -/

/-- What the rule derives from the axioms `A` when each step must be given
inputs `a` and `b` with `R a b`. -/
inductive DerivesBy (R : Point → Point → Prop) (A : Point → Prop) : Point → Prop
  | given {p} : A p → DerivesBy R A p
  | rule {a b} : R a b → DerivesBy R A a → DerivesBy R A b → DerivesBy R A (compose a b)

/-- A step given two axioms. -/
def TwoAxioms (a b : Point) : Prop := IsAxis a ∧ IsAxis b

/-- A step given an axiom first. -/
def AxiomFirst (a _ : Point) : Prop := IsAxis a

/-- Every derivation is one whose steps are named by their inputs. -/
theorem derives_iff_by {A : Point → Prop} {p : Point} :
    Derives A p ↔ DerivesBy (fun _ _ => True) A p := by
  constructor
  · intro h
    induction h with
    | given ha => exact .given ha
    | rule _ _ iha ihb => exact .rule trivial iha ihb
  · intro h
    induction h with
    | given ha => exact .given ha
    | rule _ _ _ iha ihb => exact .rule iha ihb

/-- Composing two axis points gives exactly the points of two steps. -/
theorem two_axioms_compose (p : Point) :
    (∃ a b, TwoAxioms a b ∧ p = compose a b) ↔ size p = 2 := by
  constructor
  · intro ⟨a, b, ⟨ha, hb⟩, hp⟩
    rw [hp, size_compose, ha.size, hb.size]
  · intro h
    cases p with
    | mk ks hr =>
      cases ks with
      | nil => exact Nat.noConfusion (h : 0 = 2)
      | cons k ks =>
        cases ks with
        | nil => exact Nat.noConfusion (Nat.succ.inj (h : 1 = 2))
        | cons j js =>
          cases js with
          | nil => exact ⟨axis k, axis j, ⟨⟨k, rfl⟩, ⟨j, rfl⟩⟩, split_first hr⟩
          | cons i is => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))

/-- Steps given only axioms derive nothing of more than two steps. -/
theorem DerivesBy.twoAxioms_size {p : Point} (h : DerivesBy TwoAxioms IsAxis p) : size p ≤ 2 := by
  induction h with
  | given ha => rw [ha.size]; exact Nat.le_succ 1
  | rule hab _ _ _ _ => rw [size_compose, hab.1.size, hab.2.size]; exact Nat.le_refl 2

/-- So a point of three or more steps has no derivation from the axis points
in which every step is given two axioms: some step must be given a theorem. -/
theorem needs_theorem {p : Point} (hp : 3 ≤ size p) : ¬ DerivesBy TwoAxioms IsAxis p :=
  fun h => Nat.not_succ_le_self 2 (Nat.le_trans hp h.twoAxioms_size)

/-- Every point that is neither the origin nor an axis point is an axis point
composed with a point one step smaller, which is not the origin. -/
theorem split_axiom {p : Point} (h0 : p ≠ origin) (h1 : ¬ IsAxis p) :
    ∃ a q, IsAxis a ∧ q ≠ origin ∧ size q + 1 = size p ∧ p = compose a q := by
  cases p with
  | mk ks hr =>
    match ks, hr, h0, h1 with
    | [], _, h0, _ => exact absurd rfl h0
    | [k], _, _, h1 => exact absurd ⟨k, rfl⟩ h1
    | k :: j :: js, hr, _, _ =>
      have hq : (⟨j :: js, hr.tail⟩ : Point) ≠ origin := fun h => nomatch congrArg steps h
      exact ⟨axis k, _, ⟨k, rfl⟩, hq, rfl, split_first hr⟩

theorem axiom_first_steps : ∀ (ks : List Nat) (hr : Rises 0 ks), ks ≠ [] →
    DerivesBy AxiomFirst IsAxis ⟨ks, hr⟩
  | [], _, h => absurd rfl h
  | [k], _, _ => .given ⟨k, rfl⟩
  | k :: j :: js, hr, _ => by
    rw [split_first hr]
    exact .rule ⟨k, rfl⟩ (.given ⟨k, rfl⟩) (axiom_first_steps (j :: js) _ fun h => nomatch h)

/-- So steps given an axiom first derive every point but the origin. -/
theorem axiom_first_derives (p : Point) (hp : p ≠ origin) : DerivesBy AxiomFirst IsAxis p := by
  cases p with
  | mk ks hr => exact axiom_first_steps ks hr fun h => hp (ext h)

/-- The one rule, named by its inputs: given two axioms it gives exactly the
points of two steps, every point of three or more steps needs a step given a
theorem, and steps given an axiom first reach every point but the origin. -/
theorem one_rule :
    (∀ p, (∃ a b, TwoAxioms a b ∧ p = compose a b) ↔ size p = 2) ∧
    (∀ p, 3 ≤ size p → ¬ DerivesBy TwoAxioms IsAxis p) ∧
    (∀ p, p ≠ origin → ¬ IsAxis p →
      ∃ a q, IsAxis a ∧ q ≠ origin ∧ size q + 1 = size p ∧ p = compose a q) ∧
    (∀ p, p ≠ origin → DerivesBy AxiomFirst IsAxis p) :=
  ⟨two_axioms_compose, fun _ => needs_theorem, fun _ => split_axiom, axiom_first_derives⟩

end Point

/-! ## The naturals

The naturals are the bridge to the space. The sections below build them with
Lean's naturals as the objects: the tree of primes, the theorem on the
naturals, and the same theorem from the rule's marks alone. The last section
reads every point as a natural. -/

/-- `p` is prime: at least 2, and divisible only by 1 and itself. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ## Arithmetic by hand

Core's divisibility and remainder lemmas use the axiom `propext`, so the few
facts needed here are proved from the definitions. Nothing in this file
depends on any axiom. -/

theorem mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, mul_assoc a b c]

theorem dvd_refl (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

theorem dvd_trans {a b c : Nat} : a ∣ b → b ∣ c → a ∣ c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d * e, by rw [he, hd, mul_assoc]⟩

theorem le_of_dvd {d n : Nat} (hn : 0 < n) : d ∣ n → d ≤ n
  | ⟨0, h⟩ => by rw [h, Nat.mul_zero] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | ⟨c + 1, h⟩ => by rw [h, Nat.mul_succ]; exact Nat.le_add_left d (d * c)

/-- Whether `k` divides `n`, found by trying every quotient up to `n`. -/
theorem dvd_or_not (k n : Nat) : k ∣ n ∨ ¬ k ∣ n := by
  have search : ∀ j, k ∣ n ∨ ∀ c, c < j → n ≠ k * c := by
    intro j
    induction j with
    | zero => exact Or.inr fun c h => absurd h (Nat.not_lt_zero c)
    | succ j ih =>
      cases ih with
      | inl found => exact Or.inl found
      | inr none =>
        if h : n = k * j then exact Or.inl ⟨j, h⟩ else
        refine Or.inr fun c hc => ?_
        if hcj : c = j then rw [hcj]; exact h else
        exact none c (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hcj)
  cases search (n + 1) with
  | inl found => exact Or.inl found
  | inr none =>
    refine Or.inr fun ⟨c, hc⟩ => ?_
    cases k with
    | zero => exact none 0 (Nat.succ_pos n) (by rw [hc, Nat.zero_mul, Nat.zero_mul])
    | succ k =>
      have hle := Nat.mul_le_mul (Nat.succ_pos k) (Nat.le_refl c)
      rw [Nat.one_mul, ← hc] at hle
      exact none c (Nat.lt_succ_of_le hle) hc

/-- A natural that is neither 0 nor 1 is at least 2. -/
theorem two_le : ∀ {n : Nat}, n ≠ 0 → n ≠ 1 → 2 ≤ n
  | 0, h0, _ => absurd rfl h0
  | 1, _, h1 => absurd rfl h1
  | n + 2, _, _ => Nat.le_add_left 2 n

theorem ne_zero_of_two_le {n : Nat} (h : 2 ≤ n) : n ≠ 0 :=
  Nat.ne_zero_of_lt (Nat.le_of_succ_le h)

/-- A factor from 2 up makes a product bigger than the other factor. -/
theorem lt_mul {d e : Nat} (hd : 1 ≤ d) (he : 2 ≤ e) : d < d * e := by
  have h := Nat.mul_le_mul_left d he
  rw [Nat.mul_two] at h
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.le_trans (Nat.add_le_add_left hd d) h)

/-- Nothing from 2 up divides two neighbours. -/
theorem not_dvd_succ {d m : Nat} (hd : 2 ≤ d) : d ∣ m → ¬ d ∣ m + 1
  | ⟨a, ha⟩, ⟨b, hb⟩ => by
    cases Nat.lt_or_ge a b with
    | inl hab =>
      have h := Nat.mul_le_mul_left d hab
      rw [Nat.mul_succ, ← ha, ← hb] at h
      exact Nat.not_succ_le_self (m + 1) (Nat.le_trans (Nat.add_le_add_left hd m) h)
    | inr hab =>
      have h := Nat.mul_le_mul_left d hab
      rw [← ha, ← hb] at h
      exact Nat.not_succ_le_self m h

/-! ## The tree of primes

The rule grows a tree, and the tree produces the primes and the composites
together. Its root is 1. Every natural from 2 up picks its own path from the
root: its first branch is the least number from 2 up that divides it, and the
rest of its path is the path of what is left. The branches hanging from the
root are the primes; everything deeper is a composite. Along any path the
branches never get smaller, every list of primes that never gets smaller is a
path, and no natural has two paths. -/

/-- If something holds of `n`, it holds of a least number. -/
theorem least_of {P : Nat → Prop} (dec : ∀ k, P k ∨ ¬ P k) {n : Nat} (hn : P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  have search : ∀ j, (∀ k, k < j → ¬ P k) ∨ ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
    intro j
    induction j with
    | zero => exact Or.inl fun k h => absurd h (Nat.not_lt_zero k)
    | succ j ih =>
      cases ih with
      | inr found => exact Or.inr found
      | inl none =>
        cases dec j with
        | inl hj => exact Or.inr ⟨j, hj, none⟩
        | inr hj =>
          refine Or.inl fun k hk => ?_
          if hkj : k = j then rw [hkj]; exact hj else
          exact none k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  cases search (n + 1) with
  | inl none => exact absurd hn (none n (Nat.lt_succ_self n))
  | inr found => exact found

/-- `d` is the least number from 2 up that divides `n`: the branch `n` takes
from the root. -/
def Least (d n : Nat) : Prop := 2 ≤ d ∧ d ∣ n ∧ ∀ k, 2 ≤ k → k ∣ n → d ≤ k

theorem least_exists {n : Nat} (hn : 2 ≤ n) : ∃ d, Least d n := by
  have dec : ∀ k, (2 ≤ k ∧ k ∣ n) ∨ ¬ (2 ≤ k ∧ k ∣ n) := fun k =>
    if hk2 : 2 ≤ k then
      (dvd_or_not k n).elim (fun h => .inl ⟨hk2, h⟩) (fun h => .inr fun h' => h h'.2)
    else .inr fun h' => hk2 h'.1
  obtain ⟨d, ⟨hd2, hdn⟩, hmin⟩ := least_of dec ⟨hn, dvd_refl n⟩
  refine ⟨d, hd2, hdn, fun k hk2 hkn => ?_⟩
  cases Nat.lt_or_ge k d with
  | inl hlt => exact absurd ⟨hk2, hkn⟩ (hmin k hlt)
  | inr hge => exact hge

theorem Least.unique {d e n : Nat} (hd : Least d n) (he : Least e n) : d = e :=
  Nat.le_antisymm (hd.2.2 e he.1 he.2.1) (he.2.2 d hd.1 hd.2.1)

/-- The branch a natural takes from the root is prime. -/
theorem Least.prime {d n : Nat} (h : Least d n) : Prime d := by
  refine ⟨h.1, fun e he => ?_⟩
  if he1 : e = 1 then exact Or.inl he1 else
  have he0 : e ≠ 0 := fun h0 => by
    rw [h0] at he; exact ne_zero_of_two_le h.1 (Nat.eq_zero_of_zero_dvd he)
  have hle := le_of_dvd (Nat.le_of_succ_le h.1) he
  exact Or.inr (Nat.le_antisymm hle (h.2.2 e (two_le he0 he1) (dvd_trans he h.2.1)))

/-- `Path n ps`: from the root, `n` takes the branches `ps`. The root is 1,
and `d * m` takes its least branch `d`, then the path of `m`. -/
inductive Path : Nat → List Nat → Prop
  | root : Path 1 []
  | branch {d m ps} : Least d (d * m) → Path m ps → Path (d * m) (d :: ps)

theorem Path.inv {n : Nat} {ps : List Nat} (h : Path n ps) :
    (n = 1 ∧ ps = []) ∨ ∃ d m rs, n = d * m ∧ ps = d :: rs ∧ Least d n ∧ Path m rs := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | branch hd hm => exact Or.inr ⟨_, _, _, rfl, rfl, hd, hm⟩

theorem Path.pos {n : Nat} {ps : List Nat} (h : Path n ps) : 1 ≤ n := by
  induction h with
  | root => exact Nat.le_refl 1
  | branch hd _ ih => exact Nat.mul_le_mul (Nat.le_of_succ_le hd.1) ih

/-- Every natural from 1 up has a path. -/
theorem path_exists (n : Nat) (hn : 1 ≤ n) : ∃ ps, Path n ps := by
  have fuel : ∀ k m, m < k → 1 ≤ m → ∃ ps, Path m ps := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm hm1
      if h1 : m = 1 then rw [h1]; exact ⟨[], .root⟩ else
      obtain ⟨d, hd⟩ := least_exists (two_le (Nat.ne_zero_of_lt hm1) h1)
      obtain ⟨e, he⟩ := hd.2.1
      have he0 : e ≠ 0 := fun h => by
        rw [h, Nat.mul_zero] at he; rw [he] at hm1; exact Nat.not_succ_le_zero 0 hm1
      have helt : e < m := by
        rw [he, Nat.mul_comm]; exact lt_mul (Nat.pos_of_ne_zero he0) hd.1
      obtain ⟨ps, hps⟩ := ih e (Nat.lt_of_lt_of_le helt (Nat.le_of_lt_succ hm))
        (Nat.pos_of_ne_zero he0)
      rw [he] at hd
      rw [he]
      exact ⟨d :: ps, .branch hd hps⟩
  exact fuel (n + 1) n (Nat.lt_succ_self n) hn

/-- No natural has two paths. -/
theorem Path.unique {n : Nat} {ps : List Nat} (hp : Path n ps) :
    ∀ {qs}, Path n qs → ps = qs := by
  induction hp with
  | root =>
    intro qs hq
    cases hq.inv with
    | inl h => exact h.2.symm
    | inr h =>
      obtain ⟨d, _, _, _, _, hd, _⟩ := h
      exact absurd (Nat.le_trans hd.1 (le_of_dvd Nat.one_pos hd.2.1)) (Nat.not_succ_le_self 1)
  | @branch d m ps hd _ ih =>
    intro qs hq
    cases hq.inv with
    | inl h =>
      have h1 := h.1
      have := hd.2.1
      rw [h1] at this
      exact absurd (Nat.le_trans hd.1 (le_of_dvd Nat.one_pos this)) (Nat.not_succ_le_self 1)
    | inr h =>
      obtain ⟨d', m', rs, hn, hqs, hd', hm'⟩ := h
      have hdd : d = d' := hd.unique hd'
      rw [← hdd] at hn
      have hmm : m = m' := Nat.eq_of_mul_eq_mul_left (Nat.le_of_succ_le hd.1) hn
      rw [← hmm] at hm'
      rw [hqs, ← hdd, ih hm']

/-- A list's product. -/
def product : List Nat → Nat
  | [] => 1
  | p :: ps => p * product ps

/-- `Climbs b ps`: `ps` are primes, each at least `b` and at least the one
before it. -/
inductive Climbs : Nat → List Nat → Prop
  | nil {b} : Climbs b []
  | cons {b p ps} : Prime p → b ≤ p → Climbs p ps → Climbs b (p :: ps)

/-- A path multiplies out to where it ends. -/
theorem Path.ends {n : Nat} {ps : List Nat} (h : Path n ps) : product ps = n := by
  induction h with
  | root => rfl
  | @branch d m ps _ _ ih => show d * product ps = d * m; rw [ih]

theorem Path.climbs_from {n : Nat} {ps : List Nat} (h : Path n ps) :
    ∀ b, (∀ k, 2 ≤ k → k ∣ n → b ≤ k) → Climbs b ps := by
  induction h with
  | root => intro b _; exact .nil
  | @branch d m ps hd _ ih =>
    intro b hb
    refine .cons hd.prime (hb d hd.1 hd.2.1) (ih d fun k hk2 hkm => ?_)
    exact hd.2.2 k hk2 (dvd_trans hkm (Nat.dvd_mul_left m d))

/-- Along a path the branches are primes that never get smaller. -/
theorem Path.climbs {n : Nat} {ps : List Nat} (h : Path n ps) : Climbs 2 ps :=
  h.climbs_from 2 fun _ hk _ => hk

/-! Euclid's lemma, by hand. -/

theorem add_right_cancel {m k : Nat} : ∀ n, m + n = k + n → m = k
  | 0, h => h
  | n + 1, h => add_right_cancel n (Nat.succ.inj h)

theorem dvd_of_dvd_add {p x y : Nat} (hp : 0 < p) : p ∣ x → p ∣ x + y → p ∣ y
  | ⟨s, hs⟩, ⟨t, ht⟩ => by
    have hle : p * s ≤ p * t := by rw [← hs, ← ht]; exact Nat.le_add_right x y
    obtain ⟨u, hu⟩ := Nat.le.dest (Nat.le_of_mul_le_mul_left hle hp)
    refine ⟨u, add_right_cancel x ?_⟩
    rw [Nat.add_comm y x, ht, ← hu, Nat.left_distrib, hs, Nat.add_comm]

/-- Division with remainder. -/
theorem div_mod {d : Nat} (hd : 0 < d) : ∀ k, ∃ q r, r < d ∧ k = d * q + r
  | 0 => ⟨0, 0, hd, rfl⟩
  | k + 1 => by
    obtain ⟨q, r, hr, hk⟩ := div_mod hd k
    if h : r + 1 < d then exact ⟨q, r + 1, h, by rw [hk]; exact rfl⟩ else
    have heq : r + 1 = d := Nat.le_antisymm (Nat.succ_le_of_lt hr) (Nat.ge_of_not_lt h)
    refine ⟨q + 1, 0, hd, ?_⟩
    rw [hk, Nat.mul_succ]
    exact congrArg (fun x => d * q + x) heq

/-- Euclid's lemma: a prime that divides a product divides one of its factors. -/
theorem euclid {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hp0 : 0 < p := Nat.le_of_succ_le hp.1
  rw [Nat.mul_comm] at h
  have dec : ∀ k, (1 ≤ k ∧ p ∣ b * k) ∨ ¬ (1 ≤ k ∧ p ∣ b * k) := fun k =>
    if hk : 1 ≤ k then
      (dvd_or_not p (b * k)).elim (fun h => .inl ⟨hk, h⟩) (fun h => .inr fun h' => h h'.2)
    else .inr fun h' => hk h'.1
  obtain ⟨d, ⟨hd1, hdb⟩, hmin⟩ := least_of dec ⟨hp0, Nat.dvd_mul_left p b⟩
  -- The least such `d` divides every such `k`.
  have divides : ∀ k, p ∣ b * k → d ∣ k := by
    intro k hk
    obtain ⟨q, r, hr, hkq⟩ := div_mod hd1 k
    have hq : p ∣ b * (d * q) := by
      rw [← mul_assoc]; exact dvd_trans hdb (Nat.dvd_mul_right (b * d) q)
    rw [hkq, Nat.left_distrib] at hk
    have hr' := dvd_of_dvd_add hp0 hq hk
    cases r with
    | zero => exact ⟨q, hkq⟩
    | succ r => exact absurd ⟨Nat.succ_pos r, hr'⟩ (hmin (r + 1) hr)
  cases hp.2 d (divides p (Nat.dvd_mul_left p b)) with
  | inl h1 => rw [h1, Nat.mul_one] at hdb; exact Or.inr hdb
  | inr hdp =>
    cases a with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ a => rw [← hdp]; exact Or.inl (divides _ h)

/-- A prime that divides a climbing product is at least its bound. -/
theorem Climbs.bound {b : Nat} {ps : List Nat} (hc : Climbs b ps) :
    ∀ {q}, Prime q → q ∣ product ps → b ≤ q := by
  induction hc with
  | nil =>
    intro q hq hdvd
    exact absurd (Nat.le_trans hq.1 (le_of_dvd Nat.one_pos hdvd)) (Nat.not_succ_le_self 1)
  | @cons b p ps hp hbp _ ih =>
    intro q hq hdvd
    cases euclid hq hdvd with
    | inl hqp =>
      cases hp.2 q hqp with
      | inl h1 => rw [h1] at hq; exact absurd hq.1 (Nat.not_succ_le_self 1)
      | inr hqp' => rw [hqp']; exact hbp
    | inr hqs => exact Nat.le_trans hbp (ih hq hqs)

/-- Every climbing list of primes is a path: from any node the branches are
all the primes at least as large as the last one taken. -/
theorem Climbs.path {b : Nat} {ps : List Nat} (hc : Climbs b ps) : Path (product ps) ps := by
  induction hc with
  | nil => exact .root
  | @cons b p ps hp _ hps ih =>
    refine .branch ⟨hp.1, Nat.dvd_mul_right p _, fun k hk2 hk => ?_⟩ ih
    obtain ⟨q, hq⟩ := least_exists hk2
    have hqk : q ≤ k := hq.2.2 k hk2 (dvd_refl k)
    cases euclid hq.prime (dvd_trans hq.2.1 hk) with
    | inl hqp =>
      cases hp.2 q hqp with
      | inl h1 => rw [h1] at hq; exact absurd hq.1 (Nat.not_succ_le_self 1)
      | inr hqp' => rw [← hqp']; exact hqk
    | inr hqs => exact Nat.le_trans (hps.bound hq.prime hqs) hqk

/-- Unique factorization: two climbing lists of primes with the same product
are the same list. -/
theorem climbs_unique {b c : Nat} {ps qs : List Nat} (hp : Climbs b ps) (hq : Climbs c qs)
    (h : product ps = product qs) : ps = qs := by
  have hq' := hq.path
  rw [← h] at hq'
  exact hp.path.unique hq'

/-- The tree: every natural from 1 up has exactly one path, the paths are
exactly the climbing lists of primes, and each multiplies out to where it ends. -/
theorem tree :
    (∀ n, 1 ≤ n → ∃ ps, Path n ps) ∧
    (∀ n ps qs, Path n ps → Path n qs → ps = qs) ∧
    (∀ n ps, Path n ps → Climbs 2 ps ∧ product ps = n) ∧
    (∀ ps, Climbs 2 ps → Path (product ps) ps) :=
  ⟨path_exists, fun _ _ _ hp hq => hp.unique hq, fun _ _ h => ⟨h.climbs, h.ends⟩,
    fun _ h => h.path⟩

/-- Whether every entry of a list is at most `p`. -/
def AllLe (p : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => q ≤ p ∧ AllLe p qs

theorem Climbs.append {b p : Nat} {ps : List Nat} (hc : Climbs b ps) (hp : Prime p)
    (hbp : b ≤ p) (hle : AllLe p ps) : Climbs b (ps ++ [p]) := by
  induction hc with
  | nil => exact .cons hp hbp .nil
  | @cons b q qs hq hbq _ ih => exact .cons hq hbq (ih hle.1 hle.2)

theorem product_append (p : Nat) : ∀ ps : List Nat, product (ps ++ [p]) = product ps * p
  | [] => by show p * 1 = 1 * p; rw [Nat.mul_one, Nat.one_mul]
  | q :: qs => by
    show q * product (qs ++ [p]) = q * product qs * p
    rw [product_append p qs, mul_assoc]

/-- The branch rule: a node grows a branch for every prime at least as large
as each branch on its path. -/
theorem Path.grow {m p : Nat} {ps : List Nat} (h : Path m ps) (hp : Prime p)
    (hle : AllLe p ps) : Path (m * p) (ps ++ [p]) := by
  have hg := (h.climbs.append hp hp.1 hle).path
  rw [product_append, h.ends] at hg
  exact hg

theorem climbs_prefix {p : Nat} : ∀ {b} (ps : List Nat), Climbs b (ps ++ [p]) → Climbs b ps
  | _, [], _ => .nil
  | _, q :: qs, h => by
    change Climbs _ (q :: (qs ++ [p])) at h
    cases h with
    | cons hq hbq hc => exact .cons hq hbq (climbs_prefix qs hc)

/-- Every node except the root hangs from a parent: drop its last branch. -/
theorem Path.parent {n p : Nat} {ps : List Nat} (h : Path n (ps ++ [p])) :
    ∃ m, n = m * p ∧ Path m ps := by
  refine ⟨product ps, ?_, (climbs_prefix ps h.climbs).path⟩
  rw [← h.ends, product_append]

theorem Path.least {n d : Nat} {ps : List Nat} (h : Path n (d :: ps)) : Least d n := by
  cases h.inv with
  | inl h => cases h.2
  | inr h =>
    obtain ⟨d', _, _, _, hps, hd, _⟩ := h
    rw [(List.cons.inj hps).1]; exact hd

theorem Path.nil {n : Nat} (h : Path n []) : n = 1 := by
  cases h.inv with
  | inl h => exact h.1
  | inr h => obtain ⟨_, _, _, _, hps, _, _⟩ := h; cases hps

/-- The branches from the root are exactly the primes; every deeper node is
a composite. -/
theorem prime_iff_branch {n : Nat} {ps : List Nat} (h : Path n ps) (hn : 2 ≤ n) :
    Prime n ↔ ps = [n] := by
  constructor
  · intro hp
    cases h.inv with
    | inl h => rw [h.1] at hn; exact absurd hn (Nat.not_succ_le_self 1)
    | inr h =>
      obtain ⟨d, m, rs, hnm, hps, hd, hm⟩ := h
      have hdn : d = n := by
        cases hp.2 d hd.2.1 with
        | inl h1 => rw [h1] at hd; exact absurd hd.1 (Nat.not_succ_le_self 1)
        | inr h => exact h
      have hm1 : d * m = d * 1 := by rw [Nat.mul_one, ← hnm, hdn]
      have hm1 := Nat.eq_of_mul_eq_mul_left (Nat.le_of_succ_le hd.1) hm1
      rw [hm1] at hm
      rw [hps, hm.unique .root, hdn]
  · intro hps
    rw [hps] at h
    exact h.least.prime

/-- The square bound: a composite's first branch `d` from the root has
`d * d` at most the composite, since what is left after `d` is made of
branches no smaller than `d`. -/
theorem Path.square {n d e : Nat} {es : List Nat} (h : Path n (d :: e :: es)) : d * d ≤ n := by
  cases h.inv with
  | inl h => cases h.2
  | inr h =>
    obtain ⟨d', m, rs, hnm, hps, hd, hm⟩ := h
    have hdd := (List.cons.inj hps).1
    rw [← (List.cons.inj hps).2] at hm
    have hm2 : 2 ≤ m := by
      obtain ⟨e', m', _, hmm, _, he', hm''⟩ := hm.inv.resolve_left fun h => by cases h.2
      rw [hmm]
      exact Nat.mul_le_mul he'.1 hm''.pos
    rw [hdd]
    have hdm : d' ≤ m := hd.2.2 m hm2 (by rw [hnm]; exact Nat.dvd_mul_left m d')
    rw [hnm]
    exact Nat.mul_le_mul_left d' hdm

/-- So a natural from 2 up is prime exactly when nothing from 2 up whose
square is at most it divides it. -/
theorem prime_iff_sqrt {n : Nat} (hn : 2 ≤ n) :
    Prime n ↔ ∀ d, 2 ≤ d → d * d ≤ n → ¬ d ∣ n := by
  constructor
  · intro hp d hd2 hdd hdn
    cases hp.2 d hdn with
    | inl h1 => rw [h1] at hd2; exact Nat.not_succ_le_self 1 hd2
    | inr h =>
      rw [h] at hdd
      exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le (lt_mul (Nat.le_of_succ_le hn) hn) hdd)
  · intro hno
    obtain ⟨ps, h⟩ := path_exists n (Nat.le_of_succ_le hn)
    cases ps with
    | nil => rw [h.nil] at hn; exact absurd hn (Nat.not_succ_le_self 1)
    | cons d ps =>
      cases ps with
      | nil =>
        have hd := h.least
        have hdn : d * 1 = n := h.ends
        rw [Nat.mul_one] at hdn
        rw [← hdn]; exact hd.prime
      | cons e es =>
        have hd := h.least
        exact absurd hd.2.1 (hno d hd.1 h.square)

/-! ## The theorem on the naturals -/

/-- What the rule `1` derives from the axioms `A`: each axiom, and the
composite of any two things already derived. -/
inductive Derives (A : Nat → Prop) : Nat → Prop
  | given {n} : A n → Derives A n
  | rule {a b} : Derives A a → Derives A b → Derives A (a * b)

/-- Some axiom divides everything derived. -/
theorem Derives.axiom_divides {A : Nat → Prop} {n : Nat} (h : Derives A n) :
    ∃ a, A a ∧ a ∣ n := by
  induction h with
  | given ha => exact ⟨_, ha, dvd_refl _⟩
  | rule _ _ iha _ =>
    obtain ⟨a, ha, hd⟩ := iha
    exact ⟨a, ha, dvd_trans hd (Nat.dvd_mul_right _ _)⟩

/-- A derivation only uses axioms that divide what it derives. -/
theorem Derives.restrict {A P : Nat → Prop} {n : Nat} (h : Derives A n)
    (hP : ∀ a, A a → a ∣ n → P a) : Derives (fun x => A x ∧ P x) n := by
  induction h with
  | given ha => exact .given ⟨ha, hP _ ha (dvd_refl _)⟩
  | @rule a b _ _ iha ihb =>
    exact .rule (iha fun x hx hd => hP x hx (dvd_trans hd (Nat.dvd_mul_right a b)))
      (ihb fun x hx hd => hP x hx (dvd_trans hd (Nat.dvd_mul_left b a)))

/-- Any set of axioms that derives every natural from 2 up, where no axiom
follows from the others, is exactly the primes. -/
theorem axioms_are_primes (A : Nat → Prop)
    (h2 : ∀ a, A a → 2 ≤ a)
    (derives : ∀ n, 2 ≤ n → Derives A n)
    (independent : ∀ a, A a → ¬ Derives (fun x => A x ∧ x ≠ a) a) :
    ∀ n, A n ↔ Prime n := by
  intro n
  constructor
  · intro hn
    have hn2 := h2 n hn
    refine ⟨hn2, fun d hd => ?_⟩
    obtain ⟨e, he⟩ := hd
    if hd1 : d = 1 then exact Or.inl hd1 else
    if hdn : d = n then exact Or.inr hdn else
    exfalso
    have hd0 : d ≠ 0 := fun h => by
      rw [h, Nat.zero_mul] at he; exact ne_zero_of_two_le hn2 he
    have he0 : e ≠ 0 := fun h => by
      rw [h, Nat.mul_zero] at he; exact ne_zero_of_two_le hn2 he
    have he1 : e ≠ 1 := fun h => by rw [h, Nat.mul_one] at he; exact hdn he.symm
    have hd2 : 2 ≤ d := two_le hd0 hd1
    have he2 : 2 ≤ e := two_le he0 he1
    have hdlt : d < n := by rw [he]; exact lt_mul (Nat.le_of_succ_le hd2) he2
    have helt : e < n := by rw [he, Nat.mul_comm]; exact lt_mul (Nat.le_of_succ_le he2) hd2
    have small : ∀ m, m < n → 2 ≤ m → Derives (fun x => A x ∧ x ≠ n) m :=
      fun m hm hm2 => (derives m hm2).restrict fun a _ hdvd =>
        Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_of_dvd (Nat.le_of_succ_le hm2) hdvd) hm)
    have whole := Derives.rule (small d hdlt hd2) (small e helt he2)
    rw [← he] at whole
    exact independent n hn whole
  · intro hp
    obtain ⟨a, ha, hdvd⟩ := (derives n hp.1).axiom_divides
    cases hp.2 a hdvd with
    | inl h1 => exfalso; have := h2 a ha; rw [h1] at this; exact Nat.not_succ_le_self 1 this
    | inr han => exact han ▸ ha

/-- A path is a derivation: each branch is a prime axiom, and each step down
the tree is the rule. -/
theorem Path.derives {n : Nat} {ps : List Nat} (h : Path n ps) : n = 1 ∨ Derives Prime n := by
  induction h with
  | root => exact Or.inl rfl
  | @branch d m _ hd _ ih =>
    cases ih with
    | inl hm => rw [hm, Nat.mul_one]; exact Or.inr (.given hd.prime)
    | inr hm => exact Or.inr (.rule (.given hd.prime) hm)

/-- The primes derive every natural from 2 up, along its path in the tree. -/
theorem primes_derive (n : Nat) (hn : 2 ≤ n) : Derives Prime n := by
  obtain ⟨ps, h⟩ := path_exists n (Nat.le_of_succ_le hn)
  cases h.derives with
  | inl h1 => rw [h1] at hn; exact absurd hn (Nat.not_succ_le_self 1)
  | inr hd => exact hd

/-- No prime follows from the other primes. -/
theorem primes_independent (p : Nat) (hp : Prime p) :
    ¬ Derives (fun x => Prime x ∧ x ≠ p) p := by
  intro h
  obtain ⟨a, ⟨ha, hap⟩, hdvd⟩ := h.axiom_divides
  cases hp.2 a hdvd with
  | inl h1 => have := ha.1; rw [h1] at this; exact Nat.not_succ_le_self 1 this
  | inr h => exact hap h

/-- So the primes are the one and only such set of axioms. -/
theorem fundamental_theorem :
    (∀ n, 2 ≤ n → Derives Prime n) ∧
    (∀ p, Prime p → ¬ Derives (fun x => Prime x ∧ x ≠ p) p) ∧
    (∀ A : Nat → Prop, (∀ a, A a → 2 ≤ a) → (∀ n, 2 ≤ n → Derives A n) →
      (∀ a, A a → ¬ Derives (fun x => A x ∧ x ≠ a) a) → ∀ n, A n ↔ Prime n) :=
  ⟨primes_derive, primes_independent, axioms_are_primes⟩

def factorial : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factorial k

theorem factorial_pos (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_factorial {d k : Nat} (hd : 1 ≤ d) (hdk : d ≤ k) : d ∣ factorial k := by
  induction k with
  | zero => exact absurd (Nat.le_trans hd hdk) (Nat.not_succ_le_zero 0)
  | succ k ih =>
    if h : d = k + 1 then
      rw [h]; exact Nat.dvd_mul_right _ _
    else
      exact dvd_trans (ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hdk h))) (Nat.dvd_mul_left _ _)

/-- There are infinitely many prime axioms: past any n there is another. -/
theorem primes_infinite (n : Nat) : ∃ p, Prime p ∧ n < p := by
  have hm : 2 ≤ factorial n + 1 := Nat.succ_le_succ (factorial_pos n)
  obtain ⟨p, hp, hdvd⟩ := (primes_derive _ hm).axiom_divides
  cases Nat.lt_or_ge n p with
  | inl hlt => exact ⟨p, hp, hlt⟩
  | inr hle =>
    exact absurd hdvd (not_dvd_succ hp.1 (dvd_factorial (Nat.le_of_succ_le hp.1) hle))


/-! ## From the one rule alone

The sections above used Lean's naturals as the objects. Here we start from the
inference rule `1`: with no input it mints a mark, and given a mark it mints
the next. A symbol is just how many marks it is, and decimal numerals are only
used to read that count. Composition is not a second rule: it is the same marks
laid out as a block. We show the marks are the naturals from 1 up, so the names
do not matter, and carry the theorem across. -/

/-- The one inference rule. -/
inductive Mark : Type
  | one : Option Mark → Mark

namespace Mark

/-- The single mark, `1` with no input. -/
abbrev first : Mark := one none

/-- How many marks a symbol is, read as a decimal numeral. -/
def count : Mark → Nat
  | one none => 1
  | one (some m) => count m + 1

/-- The symbol with `n + 1` marks. -/
def ofCount : Nat → Mark
  | 0 => one none
  | n + 1 => one (some (ofCount n))

theorem count_pos : ∀ m : Mark, 1 ≤ count m
  | one none => Nat.le_refl 1
  | one (some m) => Nat.succ_le_succ (Nat.zero_le (count m))

theorem count_ne_zero (m : Mark) : count m ≠ 0 := Nat.ne_zero_of_lt (count_pos m)

theorem count_ofCount : ∀ n, count (ofCount n) = n + 1
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (count_ofCount n)

/-- The symbol with `n` marks, for `n` from 1 up. -/
theorem count_ofCount_sub {n : Nat} (h : n ≠ 0) : count (ofCount (n - 1)) = n := by
  rw [count_ofCount, Nat.sub_one_add_one h]

theorem ofCount_count : ∀ m : Mark, ofCount (count m - 1) = m
  | one none => rfl
  | one (some m) => by
    show ofCount (count m) = one (some m)
    rw [← Nat.sub_one_add_one (count_ne_zero m)]
    show one (some (ofCount (count m - 1))) = one (some m)
    rw [ofCount_count m]

/-- Two symbols are the same exactly when they have the same marks. -/
theorem count_inj {a b : Mark} (h : count a = count b) : a = b := by
  rw [← ofCount_count a, ← ofCount_count b, h]

/-- Laying the marks of `b` after those of `a`. -/
def join (a : Mark) : Mark → Mark
  | one none => one (some a)
  | one (some b) => one (some (join a b))

theorem count_join (a : Mark) : ∀ b, count (join a b) = count a + count b
  | one none => rfl
  | one (some b) => by
    show count (join a b) + 1 = count a + (count b + 1)
    rw [count_join a b, Nat.add_assoc]

/-- `a` laid out `b` times: a block of marks. This is composition. -/
def block (a : Mark) : Mark → Mark
  | one none => a
  | one (some b) => join (block a b) a

theorem count_block (a : Mark) : ∀ b, count (block a b) = count a * count b
  | one none => (Nat.mul_one _).symm
  | one (some b) => by
    show count (join (block a b) a) = count a * (count b + 1)
    rw [count_join, count_block a b, Nat.mul_succ]

/-- A prime symbol: more than one mark, and it cannot be laid out as a block
of at least two rows of at least two marks. -/
def IsPrime (m : Mark) : Prop := m ≠ first ∧ ∀ a b, block a b = m → a = first ∨ b = first

theorem eq_first_iff (m : Mark) : m = first ↔ count m = 1 :=
  ⟨fun h => h ▸ rfl, fun h => count_inj h⟩

theorem two_le_count {m : Mark} (hm : m ≠ first) : 2 ≤ count m :=
  two_le (count_ne_zero m) fun h => hm ((eq_first_iff m).2 h)

theorem isPrime_iff (m : Mark) : IsPrime m ↔ _root_.PrimeFoundation.Prime (count m) := by
  constructor
  · intro ⟨hne, hblock⟩
    refine ⟨two_le_count hne, fun d hd => ?_⟩
    obtain ⟨e, he⟩ := hd
    have hd0 : d ≠ 0 := fun h => by
      rw [h, Nat.zero_mul] at he; exact count_ne_zero m he
    have he0 : e ≠ 0 := fun h => by
      rw [h, Nat.mul_zero] at he; exact count_ne_zero m he
    have hb : block (ofCount (d - 1)) (ofCount (e - 1)) = m := by
      apply count_inj
      rw [count_block, count_ofCount_sub hd0, count_ofCount_sub he0, he]
    cases hblock _ _ hb with
    | inl ha =>
      have := (eq_first_iff _).1 ha
      rw [count_ofCount_sub hd0] at this
      exact Or.inl this
    | inr hbf =>
      have := (eq_first_iff _).1 hbf
      rw [count_ofCount_sub he0] at this
      rw [this, Nat.mul_one] at he
      exact Or.inr he.symm
  · intro ⟨h2, hdiv⟩
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · rw [(eq_first_iff m).1 h] at h2; exact Nat.not_succ_le_self 1 h2
    have hc : count a * count b = count m := by rw [← count_block, hab]
    cases hdiv (count a) ⟨count b, hc.symm⟩ with
    | inl h => exact Or.inl ((eq_first_iff a).2 h)
    | inr h =>
      refine Or.inr ((eq_first_iff b).2 ?_)
      rw [h] at hc
      have : count m * count b = count m * 1 := by rw [Nat.mul_one]; exact hc
      exact Nat.eq_of_mul_eq_mul_left (count_pos m) this

/-- What the rule derives from the axioms `A`: each axiom, and any two derived
symbols laid out as a block. -/
inductive Derives (A : Mark → Prop) : Mark → Prop
  | given {m} : A m → Derives A m
  | rule {a b} : Derives A a → Derives A b → Derives A (block a b)

/-- The axioms, read as counts. -/
def counts (A : Mark → Prop) (n : Nat) : Prop := ∃ m, count m = n ∧ A m

theorem derives_count {A : Mark → Prop} {m : Mark} (h : Derives A m) :
    _root_.PrimeFoundation.Derives (counts A) (count m) := by
  induction h with
  | given ha => exact .given ⟨_, rfl, ha⟩
  | @rule a b _ _ iha ihb => rw [count_block]; exact .rule iha ihb

theorem Derives.pos {A : Mark → Prop} {n : Nat} (h : _root_.PrimeFoundation.Derives (counts A) n) : 1 ≤ n := by
  induction h with
  | given ha => obtain ⟨m, rfl, _⟩ := ha; exact count_pos m
  | rule _ _ iha ihb => exact Nat.mul_le_mul iha ihb

theorem derives_of_count {A : Mark → Prop} {n : Nat} (h : _root_.PrimeFoundation.Derives (counts A) n) :
    ∀ m, count m = n → Derives A m := by
  induction h with
  | given ha =>
    intro m hm
    obtain ⟨m', hm', ha'⟩ := ha
    rw [count_inj (hm.trans hm'.symm)]
    exact .given ha'
  | @rule x y hx hy ihx ihy =>
    intro m hm
    have px := Nat.ne_zero_of_lt (Derives.pos hx)
    have py := Nat.ne_zero_of_lt (Derives.pos hy)
    have hb : block (ofCount (x - 1)) (ofCount (y - 1)) = m := by
      apply count_inj
      rw [count_block, count_ofCount_sub px, count_ofCount_sub py, hm]
    rw [← hb]
    exact .rule (ihx _ (count_ofCount_sub px)) (ihy _ (count_ofCount_sub py))

theorem _root_.PrimeFoundation.Derives.mono {A B : Nat → Prop} (hAB : ∀ n, A n → B n) {n : Nat}
    (h : _root_.PrimeFoundation.Derives A n) : _root_.PrimeFoundation.Derives B n := by
  induction h with
  | given ha => exact .given (hAB _ ha)
  | rule _ _ iha ihb => exact .rule iha ihb

/-- From the one rule alone: any set of axioms that derives every symbol
of more than one mark, where no axiom follows from the others, is exactly
the prime symbols. -/
theorem axioms_are_primes (A : Mark → Prop)
    (hA : ∀ m, A m → m ≠ first)
    (derives : ∀ m, m ≠ first → Derives A m)
    (independent : ∀ a, A a → ¬ Derives (fun x => A x ∧ x ≠ a) a) :
    ∀ m, A m ↔ IsPrime m := by
  have key := _root_.PrimeFoundation.axioms_are_primes (counts A)
    (fun n ⟨m, hm, ha⟩ => hm ▸ two_le_count (hA m ha))
    (fun n hn => by
      have hm := count_ofCount_sub (ne_zero_of_two_le hn)
      have hne : ofCount (n - 1) ≠ first := fun h => by
        rw [(eq_first_iff _).1 h] at hm; rw [← hm] at hn; exact Nat.not_succ_le_self 1 hn
      exact hm ▸ derives_count (derives _ hne))
    (fun n ⟨m, hm, ha⟩ hd => by
      apply independent m ha
      apply derives_of_count (A := fun x => A x ∧ x ≠ m) _ m rfl
      apply Derives.mono _ (hm ▸ hd)
      intro k ⟨⟨m', hm', ha'⟩, hk⟩
      exact ⟨m', hm', ha', fun h => hk (by rw [← hm', h, hm])⟩)
  intro m
  constructor
  · intro h
    exact (isPrime_iff m).2 ((key _).1 ⟨m, rfl, h⟩)
  · intro h
    obtain ⟨m', hm', ha'⟩ := (key _).2 ((isPrime_iff m).1 h)
    exact count_inj hm' ▸ ha'

/-- The prime symbols derive every symbol of more than one mark. -/
theorem primes_derive (m : Mark) (hm : m ≠ first) : Derives IsPrime m := by
  apply derives_of_count _ m rfl
  apply Derives.mono _ (_root_.PrimeFoundation.primes_derive _ (two_le_count hm))
  intro n hn
  have hc := count_ofCount_sub (ne_zero_of_two_le hn.1)
  exact ⟨_, hc, (isPrime_iff _).2 (by rw [hc]; exact hn)⟩

/-- No prime symbol follows from the others. -/
theorem primes_independent (p : Mark) (hp : IsPrime p) :
    ¬ Derives (fun x => IsPrime x ∧ x ≠ p) p := by
  intro h
  apply _root_.PrimeFoundation.primes_independent (count p) ((isPrime_iff p).1 hp)
  apply Derives.mono _ (derives_count h)
  intro n ⟨m, hm, hpm, hne⟩
  exact ⟨hm ▸ (isPrime_iff m).1 hpm, fun h => hne (count_inj (hm.trans h))⟩

/-- There is no last prime symbol. -/
theorem primes_infinite (m : Mark) : ∃ p, IsPrime p ∧ count m < count p := by
  obtain ⟨n, hn, hlt⟩ := _root_.PrimeFoundation.primes_infinite (count m)
  have hc := count_ofCount_sub (ne_zero_of_two_le hn.1)
  exact ⟨_, (isPrime_iff _).2 (by rw [hc]; exact hn), by rw [hc]; exact hlt⟩

end Mark

/-! ## The points are the naturals

The naturals are the bridge back. Read the `k`-th axis as the `k`-th prime:
axis 0 is 2, and each next axis is the next prime. Then a point's steps read
off a climbing list of primes, which is a path in the tree, so every point
multiplies out to one natural from 1 up. Every natural from 1 up comes from
exactly one point, and composing points multiplies their naturals. -/

/-- Whether `p` is prime, decided by its least divisor from 2 up. -/
theorem prime_or_not (p : Nat) : Prime p ∨ ¬ Prime p := by
  if hp : 2 ≤ p then
    obtain ⟨d, hd⟩ := least_exists hp
    if hdp : d = p then exact Or.inl (hdp ▸ hd.prime) else
    refine Or.inr fun h => ?_
    cases h.2 d hd.2.1 with
    | inl h1 => rw [h1] at hd; exact Nat.not_succ_le_self 1 hd.1
    | inr h => exact hdp h
  else exact Or.inr fun h => hp h.1

theorem prime_two : Prime 2 := by
  obtain ⟨d, hd⟩ := least_exists (Nat.le_refl 2)
  have h : d = 2 := Nat.le_antisymm (le_of_dvd (Nat.succ_pos 1) hd.2.1) hd.1
  rw [h] at hd
  exact hd.prime

/-- `q` is the least prime past `p`. -/
def NextPrime (p q : Nat) : Prop := Prime q ∧ p < q ∧ ∀ r, Prime r → p < r → q ≤ r

theorem nextPrime_exists (p : Nat) : ∃ q, NextPrime p q := by
  have dec : ∀ k, (Prime k ∧ p < k) ∨ ¬ (Prime k ∧ p < k) := fun k =>
    (prime_or_not k).elim
      (fun hk => if hpk : p < k then .inl ⟨hk, hpk⟩ else .inr fun h => hpk h.2)
      (fun hk => .inr fun h => hk h.1)
  obtain ⟨n, hn, hlt⟩ := primes_infinite p
  obtain ⟨q, ⟨hq, hpq⟩, hmin⟩ := least_of dec ⟨hn, hlt⟩
  refine ⟨q, hq, hpq, fun r hr hpr => ?_⟩
  cases Nat.lt_or_ge r q with
  | inl h => exact absurd ⟨hr, hpr⟩ (hmin r h)
  | inr h => exact h

theorem NextPrime.unique {p q r : Nat} (hq : NextPrime p q) (hr : NextPrime p r) : q = r :=
  Nat.le_antisymm (hq.2.2 r hr.1 hr.2.1) (hr.2.2 q hq.1 hq.2.1)

/-- `NthPrime k p`: axis `k` reads as the prime `p`. -/
inductive NthPrime : Nat → Nat → Prop
  | first : NthPrime 0 2
  | next {k p q} : NthPrime k p → NextPrime p q → NthPrime (k + 1) q

theorem NthPrime.exists : ∀ k, ∃ p, NthPrime k p
  | 0 => ⟨2, .first⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := NthPrime.exists k
    obtain ⟨q, hq⟩ := nextPrime_exists p
    exact ⟨q, .next hp hq⟩

theorem NthPrime.inv {k q : Nat} (h : NthPrime k q) :
    (k = 0 ∧ q = 2) ∨ ∃ j p, k = j + 1 ∧ NthPrime j p ∧ NextPrime p q := by
  cases h with
  | first => exact Or.inl ⟨rfl, rfl⟩
  | next hp hn => exact Or.inr ⟨_, _, rfl, hp, hn⟩

theorem NthPrime.unique {k p q : Nat} (hp : NthPrime k p) (hq : NthPrime k q) : p = q := by
  induction hp generalizing q with
  | first =>
    cases hq.inv with
    | inl h => exact h.2.symm
    | inr h => obtain ⟨j, _, h0, _, _⟩ := h; exact nomatch h0
  | @next k p' q' _ hn ih =>
    cases hq.inv with
    | inl h => exact nomatch h.1
    | inr h =>
      obtain ⟨j, p, hkj, hj, hn'⟩ := h
      rw [← Nat.succ.inj hkj] at hj
      rw [ih hj] at hn
      exact hn.unique hn'

theorem NthPrime.prime {k p : Nat} (h : NthPrime k p) : Prime p := by
  cases h with
  | first => exact prime_two
  | next _ hn => exact hn.1

/-- Later axes read as larger primes. -/
theorem NthPrime.lt {k q : Nat} (hq : NthPrime k q) :
    ∀ {j p}, j < k → NthPrime j p → p < q := by
  induction hq with
  | first => intro j _ hj; exact absurd hj (Nat.not_lt_zero j)
  | @next k p' q hk hn ih =>
    intro j p hj hp
    if hjk : j = k then
      rw [hjk] at hp
      rw [hp.unique hk]
      exact hn.2.1
    else
      exact Nat.lt_trans (ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk) hp) hn.2.1

theorem NthPrime.le {j k p q : Nat} (hp : NthPrime j p) (hq : NthPrime k q) (h : j ≤ k) : p ≤ q := by
  cases Nat.lt_or_ge j k with
  | inl hlt => exact Nat.le_of_lt (hq.lt hlt hp)
  | inr hge => rw [Nat.le_antisymm h hge] at hp; rw [hp.unique hq]; exact Nat.le_refl q

theorem NthPrime.le_of_le {j k p q : Nat} (hp : NthPrime j p) (hq : NthPrime k q) (h : p ≤ q) :
    j ≤ k := by
  cases Nat.lt_or_ge k j with
  | inl hlt => exact absurd (Nat.lt_of_lt_of_le (hp.lt hlt hq) h) (Nat.lt_irrefl q)
  | inr hge => exact hge

/-- No prime is read on two axes. -/
theorem NthPrime.inj {j k p : Nat} (hj : NthPrime j p) (hk : NthPrime k p) : j = k :=
  Nat.le_antisymm (hj.le_of_le hk (Nat.le_refl p)) (hk.le_of_le hj (Nat.le_refl p))

theorem NthPrime.ge {k p : Nat} (h : NthPrime k p) : k ≤ p := by
  induction h with
  | first => exact Nat.zero_le 2
  | next _ hn ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hn.2.1)

theorem NthPrime.covers {k p : Nat} (hp : NthPrime k p) :
    ∀ q, Prime q → q ≤ p → ∃ j, NthPrime j q := by
  induction hp with
  | first =>
    intro q hq hle
    rw [Nat.le_antisymm hle hq.1]
    exact ⟨0, .first⟩
  | @next k p' q' hk hn ih =>
    intro q hq hle
    cases Nat.lt_or_ge p' q with
    | inl hlt =>
      rw [Nat.le_antisymm hle (hn.2.2 q hq hlt)]
      exact ⟨k + 1, .next hk hn⟩
    | inr hge => exact ih q hq hge

/-- Every prime is read on some axis. -/
theorem prime_on_axis {q : Nat} (hq : Prime q) : ∃ k, NthPrime k q := by
  obtain ⟨p, hp⟩ := NthPrime.exists q
  exact hp.covers q hq hp.ge

/-- `Reads ks ps`: the primes `ps` are read off the axes `ks`, one by one. -/
inductive Reads : List Nat → List Nat → Prop
  | nil : Reads [] []
  | cons {k p ks ps} : NthPrime k p → Reads ks ps → Reads (k :: ks) (p :: ps)

theorem Reads.exists : ∀ ks : List Nat, ∃ ps, Reads ks ps
  | [] => ⟨[], .nil⟩
  | k :: ks => by
    obtain ⟨p, hp⟩ := NthPrime.exists k
    obtain ⟨ps, hps⟩ := Reads.exists ks
    exact ⟨p :: ps, .cons hp hps⟩

theorem Reads.unique {ks ps : List Nat} (hp : Reads ks ps) : ∀ {qs}, Reads ks qs → ps = qs := by
  induction hp with
  | nil => intro qs hq; cases hq; rfl
  | cons hk _ ih =>
    intro qs hq
    cases hq with
    | cons hk' hr' => rw [hk.unique hk', ih hr']

theorem Reads.inj {ks ps : List Nat} (hk : Reads ks ps) : ∀ {js}, Reads js ps → ks = js := by
  induction hk with
  | nil => intro js hj; cases hj; rfl
  | cons hk _ ih =>
    intro js hj
    cases hj with
    | cons hk' hr' => rw [hk.inj hk', ih hr']

/-- Steps that never go down read off primes that never get smaller. -/
theorem Reads.climbs {ks ps : List Nat} (hr : Reads ks ps) :
    ∀ {b c}, Rises b ks → NthPrime b c → Climbs c ps := by
  induction hr with
  | nil => intro _ _ _ _; exact .nil
  | cons hk _ ih =>
    intro b c hb hc
    cases hb with
    | cons hbk hks => exact .cons hk.prime (hc.le hk hbk) (ih hks hk)

/-- And every climbing list of primes is read off steps that never go down. -/
theorem Climbs.axes {c : Nat} {ps : List Nat} (hc : Climbs c ps) :
    ∀ {b}, NthPrime b c → ∃ ks, Rises b ks ∧ Reads ks ps := by
  induction hc with
  | nil => intro _ _; exact ⟨[], .nil, .nil⟩
  | @cons c p ps hp hcp _ ih =>
    intro b hb
    obtain ⟨k, hk⟩ := prime_on_axis hp
    obtain ⟨ks, hks, hr⟩ := ih hk
    exact ⟨k :: ks, .cons (hb.le_of_le hk hcp) hks, .cons hk hr⟩

/-- Placing a step multiplies by its prime. -/
theorem reads_place {k p : Nat} (hk : NthPrime k p) {js qs : List Nat} (hr : Reads js qs) :
    ∀ {rs}, Reads (place k js) rs → product rs = p * product qs := by
  induction hr with
  | nil =>
    intro rs hrs
    change Reads [k] rs at hrs
    cases hrs with
    | cons hk' hn => cases hn; rw [hk.unique hk']; rfl
  | @cons j q js qs hj hr ih =>
    intro rs hrs
    change Reads (bif Nat.ble k j then k :: j :: js else j :: place k js) rs at hrs
    cases h : Nat.ble k j with
    | true =>
      rw [h] at hrs
      change Reads (k :: j :: js) rs at hrs
      cases hrs with
      | cons hk' hr' =>
        show _ * product _ = p * (q * product qs)
        rw [← hk.unique hk', ← (Reads.cons hj hr).unique hr']
        rfl
    | false =>
      rw [h] at hrs
      change Reads (j :: place k js) rs at hrs
      cases hrs with
      | cons hj' hr' =>
        show _ * product _ = p * (q * product qs)
        rw [← hj.unique hj', ih hr', ← mul_assoc, Nat.mul_comm q p, mul_assoc]

/-- Composing points multiplies the primes they read. -/
theorem reads_merge {js qs : List Nat} (hj : Reads js qs) {ks ps : List Nat} (hk : Reads ks ps) :
    ∀ {rs}, Reads (merge ks js) rs → product rs = product ps * product qs := by
  induction hk with
  | nil => intro rs hrs; rw [hj.unique hrs]; exact (Nat.one_mul _).symm
  | @cons k p ks ps hk _ ih =>
    intro rs hrs
    obtain ⟨ts, hts⟩ := Reads.exists (merge ks js)
    rw [reads_place hk hts hrs, ih hts]
    exact (mul_assoc p _ _).symm

/-- Reading the `k`-th axis as the `k`-th prime: every point multiplies out
to one natural along its path, every natural from 1 up comes from a point,
no two points give the same natural, and composing points multiplies their
naturals. -/
theorem points_are_naturals :
    (∀ k, ∃ p, NthPrime k p ∧ Prime p) ∧
    (∀ q, Prime q → ∃ k, NthPrime k q) ∧
    (∀ j k p, NthPrime j p → NthPrime k p → j = k) ∧
    (∀ x : Point, ∃ n ps, Reads x.steps ps ∧ Path n ps) ∧
    (∀ n, 1 ≤ n → ∃ x : Point, ∃ ps, Reads x.steps ps ∧ Path n ps) ∧
    (∀ (x y : Point) n ps qs, Reads x.steps ps → Path n ps → Reads y.steps qs → Path n qs →
      x = y) ∧
    (∀ (x y : Point) m n ps qs, Reads x.steps ps → Path m ps → Reads y.steps qs → Path n qs →
      ∃ rs, Reads (Point.compose x y).steps rs ∧ Path (m * n) rs) := by
  refine ⟨fun k => ?_, fun _ hq => prime_on_axis hq, fun _ _ _ hj hk => hj.inj hk,
    fun x => ?_, fun n hn => ?_, fun x y n ps qs hx hp hy hq => ?_,
    fun x y m n ps qs hx hm hy hn => ?_⟩
  · obtain ⟨p, hp⟩ := NthPrime.exists k
    exact ⟨p, hp, hp.prime⟩
  · obtain ⟨ps, hr⟩ := Reads.exists x.steps
    exact ⟨_, ps, hr, (hr.climbs x.rises .first).path⟩
  · obtain ⟨ps, h⟩ := path_exists n hn
    obtain ⟨ks, hks, hr⟩ := h.climbs.axes .first
    exact ⟨⟨ks, hks⟩, ps, hr, h⟩
  · rw [← hp.unique hq] at hy
    exact Point.ext (hx.inj hy)
  · obtain ⟨rs, hr⟩ := Reads.exists (Point.compose x y).steps
    have hpath := (hr.climbs (Point.compose x y).rises .first).path
    have hprod : product rs = m * n := by rw [reads_merge hy hx hr, hm.ends, hn.ends]
    rw [hprod] at hpath
    exact ⟨rs, hr, hpath⟩

/-! ## The dials

Each prime `p` is a dial with `p` notches. Every time the rule `1` mints the
next mark, every dial clicks one notch forward, and after `p` clicks a dial is
back home. A natural `n` sits on the `p`-dial at the notch `n` clicks leave it
on: `n / p` of a turn, with the whole turns dropped. Turns compose by adding
these fractions and dropping whole turns again. A point is home on the
`p`-dial exactly when it takes a step along `p`'s axis. The dial facts hold
for any `p` from 1 up. -/

/-- One click of the `p`-dial: the next notch, and home after the last one. -/
def click (p k : Nat) : Nat := bif Nat.beq (k + 1) p then 0 else k + 1

/-- The notch of the `p`-dial after `n` clicks from home. -/
def notch (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => click p (notch p n)

/-- The rule `1` clicks every dial: the next mark sits one notch on. -/
theorem Mark.one_clicks (p : Nat) (m : Mark) :
    notch p (Mark.count (Mark.one (some m))) = click p (notch p (Mark.count m)) := rfl

theorem click_lt {p k : Nat} (hp : 0 < p) (hk : k < p) : click p k < p := by
  show (bif Nat.beq (k + 1) p then 0 else k + 1) < p
  cases h : Nat.beq (k + 1) p with
  | true => exact hp
  | false => exact Nat.lt_of_le_of_ne hk (Nat.ne_of_beq_eq_false h)

/-- The dial always shows a notch below `p`. -/
theorem notch_lt {p : Nat} (hp : 0 < p) : ∀ n, notch p n < p
  | 0 => hp
  | n + 1 => click_lt hp (notch_lt hp n)

/-- `n` clicks are some whole turns and then the notch. -/
theorem notch_turns (p : Nat) : ∀ n, ∃ q, n = p * q + notch p n
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := notch_turns p n
    have hn : n + 1 = p * q + (notch p n + 1) := congrArg (· + 1) hq
    show ∃ q, n + 1 = p * q + (bif Nat.beq (notch p n + 1) p then 0 else notch p n + 1)
    cases h : Nat.beq (notch p n + 1) p with
    | true =>
      refine ⟨q + 1, ?_⟩
      rw [Nat.eq_of_beq_eq_true h, ← Nat.mul_succ] at hn
      exact hn
    | false => exact ⟨q, hn⟩

/-- Whole turns and a notch below `p` are fixed by the number of clicks. -/
theorem turns_unique {p q r q' r' : Nat} (hr : r < p) (hr' : r' < p)
    (h : p * q + r = p * q' + r') : r = r' := by
  have fewer : ∀ {q r q' r'}, r < p → p * q + r = p * q' + r' → ¬ q < q' := by
    intro q r q' r' hr h hlt
    have h1 : p * (q + 1) ≤ p * q' := Nat.mul_le_mul_left p hlt
    rw [Nat.mul_succ] at h1
    have h2 : p * q + r < p * q' + r' :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.le_trans h1 (Nat.le_add_right _ _))
    rw [h] at h2
    exact Nat.lt_irrefl _ h2
  cases Nat.lt_or_ge q q' with
  | inl hlt => exact absurd hlt (fewer hr h)
  | inr hge =>
    cases Nat.lt_or_ge q' q with
    | inl hlt => exact absurd hlt (fewer hr' h.symm)
    | inr hle =>
      rw [Nat.le_antisymm hle hge] at h
      exact add_right_cancel (p * q') (by rw [Nat.add_comm r, Nat.add_comm r']; exact h)

/-- So whole turns and a notch below `p` give the notch. -/
theorem notch_eq {p n q r : Nat} (hp : 0 < p) (hr : r < p) (h : n = p * q + r) :
    notch p n = r := by
  obtain ⟨q', hq'⟩ := notch_turns p n
  exact turns_unique (notch_lt hp n) hr (hq'.symm.trans h)

/-- `n` is home on the `p`-dial exactly when `p` divides `n`. -/
theorem home_iff_dvd {p : Nat} (hp : 0 < p) (n : Nat) : notch p n = 0 ↔ p ∣ n := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := notch_turns p n
    rw [h] at hq
    exact ⟨q, hq⟩
  · intro ⟨q, hq⟩
    exact notch_eq hp hp hq

/-- Clicks add: the notch of `a + b` is the two notches added, with a whole
turn dropped. -/
theorem notch_add {p : Nat} (hp : 0 < p) (a b : Nat) :
    notch p (a + b) = notch p (notch p a + notch p b) := by
  obtain ⟨qa, ha⟩ := notch_turns p a
  obtain ⟨qb, hb⟩ := notch_turns p b
  obtain ⟨qc, hc⟩ := notch_turns p (notch p a + notch p b)
  apply notch_eq hp (notch_lt hp _) (q := qa + qb + qc)
  calc a + b = p * qa + notch p a + (p * qb + notch p b) := by rw [← ha, ← hb]
    _ = p * qa + p * qb + (notch p a + notch p b) := Nat.add_add_add_comm _ _ _ _
    _ = p * qa + p * qb + (p * qc + notch p (notch p a + notch p b)) :=
      congrArg (p * qa + p * qb + ·) hc
    _ = p * (qa + qb + qc) + notch p (notch p a + notch p b) := by
      rw [← Nat.add_assoc (p * qa + p * qb), Nat.left_distrib p (qa + qb), Nat.left_distrib p qa]

/-- `p` clicks are a whole turn. -/
theorem notch_turn {p : Nat} (hp : 0 < p) (n : Nat) : notch p (n + p) = notch p n := by
  obtain ⟨q, hq⟩ := notch_turns p n
  apply notch_eq hp (notch_lt hp n) (q := q + 1)
  calc n + p = p * q + notch p n + p := congrArg (· + p) hq
    _ = p * (q + 1) + notch p n := by rw [Nat.add_right_comm, Nat.mul_succ]

/-- The dials: a notch is always below `p`, home means `p` divides, clicks add
with whole turns dropped, and `p` clicks are a whole turn. -/
theorem dials {p : Nat} (hp : 0 < p) :
    (∀ n, notch p n < p) ∧
    (∀ n, notch p n = 0 ↔ p ∣ n) ∧
    (∀ a b, notch p (a + b) = notch p (notch p a + notch p b)) ∧
    (∀ n, notch p (n + p) = notch p n) :=
  ⟨notch_lt hp, home_iff_dvd hp, notch_add hp, notch_turn hp⟩

theorem Reads.dvd_of_step {ks ps : List Nat} (hr : Reads ks ps) {k p : Nat} (hk : NthPrime k p) :
    1 ≤ along k ks → p ∣ product ps := by
  induction hr with
  | nil => intro h; exact absurd h (Nat.not_succ_le_zero 0)
  | @cons j q js qs hj _ ih =>
    show 1 ≤ (bif Nat.beq j k then along k js + 1 else along k js) → p ∣ q * product qs
    cases hb : Nat.beq j k with
    | true =>
      intro _
      rw [Nat.eq_of_beq_eq_true hb] at hj
      rw [hj.unique hk]
      exact Nat.dvd_mul_right p _
    | false => intro h; exact dvd_trans (ih h) (Nat.dvd_mul_left _ q)

theorem Reads.step_of_dvd {ks ps : List Nat} (hr : Reads ks ps) {k p : Nat} (hk : NthPrime k p) :
    p ∣ product ps → 1 ≤ along k ks := by
  induction hr with
  | nil =>
    intro h
    exact absurd (Nat.le_trans hk.prime.1 (le_of_dvd Nat.one_pos h)) (Nat.not_succ_le_self 1)
  | @cons j q js qs hj _ ih =>
    intro h
    show 1 ≤ (bif Nat.beq j k then along k js + 1 else along k js)
    cases euclid hk.prime (h : p ∣ q * product qs) with
    | inl hpq =>
      cases hj.prime.2 p hpq with
      | inl h1 =>
        have h2 := hk.prime.1
        rw [h1] at h2
        exact absurd h2 (Nat.not_succ_le_self 1)
      | inr hpq' =>
        rw [← hpq'] at hj
        rw [hj.inj hk, beq_self]
        exact Nat.succ_le_succ (Nat.zero_le _)
    | inr hps =>
      have h1 := ih hps
      cases Nat.beq j k with
      | true => exact Nat.le_trans h1 (Nat.le_succ _)
      | false => exact h1

/-- A point is home on the `p`-dial exactly when it takes a step along `p`'s
axis. -/
theorem point_home {x : Point} {ps : List Nat} {n k p : Nat}
    (hx : Reads x.steps ps) (hn : Path n ps) (hk : NthPrime k p) :
    notch p n = 0 ↔ 1 ≤ along k x.steps := by
  have home := home_iff_dvd (Nat.le_of_succ_le hk.prime.1) n
  have ends := congrArg (p ∣ ·) hn.ends
  exact ⟨fun h => hx.step_of_dvd hk (ends.mpr (home.1 h)),
    fun h => home.2 (ends.mp (hx.dvd_of_step hk h))⟩

#print axioms Point.fundamental_theorem
#print axioms Point.axes_derive
#print axioms Point.axes_independent
#print axioms Point.axioms_are_axes
#print axioms Point.axes_infinite
#print axioms Point.along_compose
#print axioms Point.compose_comm
#print axioms Point.compose_assoc
#print axioms axioms_are_primes
#print axioms primes_derive
#print axioms primes_independent
#print axioms fundamental_theorem
#print axioms primes_infinite
#print axioms Mark.axioms_are_primes
#print axioms Mark.primes_derive
#print axioms Mark.primes_independent
#print axioms Mark.primes_infinite
#print axioms euclid
#print axioms tree
#print axioms climbs_unique
#print axioms Path.grow
#print axioms Path.parent
#print axioms prime_iff_branch
#print axioms Path.square
#print axioms prime_iff_sqrt
#print axioms points_are_naturals
#print axioms Point.one_rule
#print axioms Point.derives_iff_by
#print axioms Point.two_axioms_compose
#print axioms Point.needs_theorem
#print axioms Point.split_axiom
#print axioms Point.axiom_first_derives
#print axioms dials
#print axioms notch_lt
#print axioms home_iff_dvd
#print axioms notch_add
#print axioms notch_turn
#print axioms Mark.one_clicks
#print axioms point_home

end PrimeFoundation
