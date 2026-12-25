module
prelude
public import Init

/-! Finite states and executable checks for N. A phase is a position in
a cycle. Distinct positions may display the same symbol. -/

namespace N

/-- Two distinguishable states, represented by a bit. -/
public abbrev Binary := Bool

/-- The initial binary state. -/
@[expose] public def start : Binary := true

/-- Exchange the two binary states. -/
@[expose] public def flip (s : Binary) : Binary := !s

/-- The three values of a balanced axis. -/
public inductive Ternary where
  | positive | neutral | negative
  deriving DecidableEq, Repr

export Ternary (positive neutral negative)

/-- Exchange positive and negative while fixing the middle value. -/
@[expose] public def Counter : Ternary → Ternary
  | positive => negative
  | neutral => neutral
  | negative => positive

/-- Saturating addition, with opposite endpoints cancelling. -/
@[expose] public def combine : Ternary → Ternary → Ternary
  | neutral, b => b
  | a, neutral => a
  | positive, negative | negative, positive => neutral
  | a, _ => a

/-- Position in the four-tick oscillator, including both neutral crossings. -/
public abbrev Phase := Fin 4

/-- The first phase of the oscillator. -/
@[expose] public def origin : Phase := ⟨0, by decide⟩

/-- Advance one phase, wrapping from three to zero. -/
@[expose] public def quarterTurn (s : Phase) : Phase := s + ⟨1, by decide⟩

/-- Advance to the opposite phase. -/
@[expose] public def halfTurn (s : Phase) : Phase := quarterTurn (quarterTurn s)

/-- Test whether two positions differ, even if they display the same polarity. -/
@[expose] public def phaseApart (x y : Phase) : Binary := x != y

/-- Select the first phase with the given polarity. -/
@[expose] public def initialPhase : Ternary → Phase
  | positive => origin
  | neutral => quarterTurn origin
  | negative => halfTurn origin

/-- Project a phase onto the balanced axis. Phases one and three are neutral. -/
@[expose] public def polarity (s : Phase) : Ternary :=
  match s.val with
  | 0 => positive
  | 2 => negative
  | _ => neutral

/-- Read the polarity half a cycle later. -/
@[expose] public def returnStroke (s : Phase) : Ternary := polarity (halfTurn s)

/-- Advance, hold or reverse the oscillator according to its evolution. -/
@[expose] public def tick (e : Ternary) (s : Phase) : Phase :=
  match e with
  | positive => quarterTurn s
  | neutral => s
  | negative => s - ⟨1, by decide⟩

/-- Check all four projections and the return to the starting projection. -/
@[expose] public def checkCycle (s : Phase) (samples : List Ternary) : Bool :=
  samples == [polarity s, polarity (quarterTurn s), returnStroke s,
              returnStroke (quarterTurn s), polarity s]

/-- Two half-turns restore the original phase. -/
public theorem cycle : ∀ s : Phase, halfTurn (halfTurn s) = s := by decide

/-- A computable predicate on values of type `K`. -/
public abbrev Product (K : Type) := K → Bool

/-- Two carrier values in declaration order. -/
public abbrev Pair (A B : Type) := A × B

/-- Pair the values of two carriers. -/
@[expose] public def pair (A B : Type) (a : A) (b : B) : Pair A B := (a, b)

/-- Test the first component of a pair. -/
@[expose] public def first (A B : Type) (p : Pair A B) (f : Product A) := f p.1

/-- Test the second component of a pair. -/
@[expose] public def second (A B : Type) (p : Pair A B) (f : Product B) := f p.2

/-- Equality with the carrier given explicitly. -/
public abbrev Equal (A : Type) (x y : A) := x = y

/-- Witness equality of identical endpoints. -/
public theorem refl (A : Type) (x : A) : Equal A x x := rfl

/-- Build a trace predicate from endpoints proven equal. -/
@[expose] public def closed (A : Type) (x y : A) (_ : Equal A x y)
    (K : Type) (build : A → A → Product K) : Product K := build x y

/-- Accept a trace whose evolution has reached the neutral state. -/
@[expose] public def halted (e : Ternary) (_ : Equal Ternary e neutral)
    (K : Type) (trace : Product K) : Product K := trace

-- The default generated injectivity equality depends on propositional extensionality.
set_option genInjectivity false in
/-- One verified closed orbit of arbitrary positive period (`steps + 1`). -/
public structure CyclicTensor.Orbit (α : Type) where
  /-- Period minus one, ensuring every orbit has positive period `steps + 1`. -/
  steps : Nat
  /-- State table in tick order. -/
  table : Fin (steps + 1) → α

set_option genInjectivity false in
/-- The rank and finite data of a carrier. Each orbit carries its own period. -/
public structure CyclicTensor (α : Type) where
  /-- Number of covariant slots. -/
  q : Nat
  /-- Number of contravariant slots. -/
  p : Nat
  /-- The neutral value of the carrier. -/
  rest : α
  /-- Independent closed orbits, each with its own verified positive period. -/
  orbits : List (CyclicTensor.Orbit α)

namespace CyclicTensor

variable {α β : Type}

/-- Total number of ticks in one orbit. -/
public abbrev Orbit.period (o : Orbit α) : Nat :=
  o.steps + 1

/-- Construct an orbit of arbitrary positive length from a non-empty list of states. -/
@[expose] public def Orbit.fromList (head : α) (tail : List α) : Orbit α where
  steps := tail.length
  table i := (head :: tail).get i

/-- Advance one tick around an orbit of arbitrary period. -/
@[expose] public def Orbit.next (o : Orbit α) (k : Fin o.period) : Fin o.period :=
  if h : k.val + 1 < o.period then
    ⟨k.val + 1, h⟩
  else
    ⟨0, Nat.succ_pos o.steps⟩

/-- Advance `m` ticks around an orbit of arbitrary period. -/
@[expose] public def Orbit.advance (o : Orbit α) (m : Nat) (k : Fin o.period) : Fin o.period :=
  Nat.repeat o.next m k

/-- Adding two advances composes them. -/
public theorem Orbit.advance_add (o : Orbit α) :
    ∀ (a b : Nat) (k : Fin o.period), o.advance b (o.advance a k) = o.advance (a + b) k
  | a, 0, k => by
    change o.advance a k = o.advance (a + 0) k
    rw [Nat.add_zero]
  | a, b + 1, k => by
    change o.next (o.advance b (o.advance a k)) = o.next (o.advance (a + b) k)
    rw [Orbit.advance_add o a b k]

theorem Orbit.advance_lt (o : Orbit α) :
    ∀ (m : Nat) (k : Fin o.period) (h : k.val + m < o.period),
      o.advance m k = ⟨k.val + m, h⟩
  | 0, k, _ => by
    apply Fin.ext
    exact (Nat.add_zero k.val).symm
  | m + 1, k, h => by
    have hm : k.val + m < o.period :=
      Nat.lt_trans (Nat.lt_succ_self (k.val + m)) h
    change o.next (o.advance m k) = ⟨k.val + (m + 1), h⟩
    rw [Orbit.advance_lt o m k hm]
    unfold Orbit.next
    split
    · rfl
    · contradiction

theorem Orbit.next_last (o : Orbit α) :
    o.next ⟨o.steps, Nat.lt_succ_self o.steps⟩ = ⟨0, Nat.succ_pos o.steps⟩ := by
  unfold Orbit.next
  split
  · exact False.elim (Nat.lt_irrefl o.period (by assumption))
  · rfl

theorem addGap : ∀ (a b : Nat), a ≤ b → ∃ d : Nat, a + d = b
  | 0, b, _ => ⟨b, Nat.zero_add b⟩
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h =>
    let ⟨d, hd⟩ := addGap a b (Nat.le_of_succ_le_succ h)
    ⟨d, by rw [Nat.succ_add, hd]⟩

/-- Advancing by the full period closes any orbit. -/
public theorem Orbit.advance_period (o : Orbit α) (k : Fin o.period) :
    o.advance o.period k = k := by
  obtain ⟨d, hd⟩ := addGap k.val o.steps (Nat.le_of_lt_succ k.isLt)
  have h1 : k.val + d < o.period := by
    rw [hd]
    exact Nat.lt_succ_self o.steps
  have hstep1 : o.advance d k = ⟨o.steps, Nat.lt_succ_self o.steps⟩ := by
    rw [Orbit.advance_lt o d k h1]
    exact Fin.ext hd
  have h2 : 0 + k.val < o.period := by
    rw [Nat.zero_add]
    exact k.isLt
  have hstep3 : o.advance k.val ⟨0, Nat.succ_pos o.steps⟩ = k := by
    rw [Orbit.advance_lt o k.val ⟨0, Nat.succ_pos o.steps⟩ h2]
    exact Fin.ext (Nat.zero_add k.val)
  have hsum : d + 1 + k.val = o.period := by
    rw [Nat.add_right_comm, Nat.add_comm d k.val, hd]
  have hgoal : o.advance (d + 1 + k.val) k = k := by
    rw [← Orbit.advance_add, ← Orbit.advance_add, hstep1]
    change o.advance k.val (o.next ⟨o.steps, Nat.lt_succ_self o.steps⟩) = k
    rw [Orbit.next_last, hstep3]
  exact congrArg (fun n => o.advance n k) hsum.symm |>.trans hgoal

/-- Non-trivial orbits (`period > 1`) move on every tick. -/
public theorem Orbit.next_ne (o : Orbit α) (k : Fin o.period) (h : 1 < o.period) :
    o.next k ≠ k := by
  intro heq
  have hv : (o.next k).val = k.val := congrArg Fin.val heq
  unfold Orbit.next at hv
  split at hv
  · exact Nat.succ_ne_self k.val hv
  · rename_i hnot
    have hle : o.period ≤ k.val + 1 := Nat.le_of_not_lt hnot
    have hk : 0 < k.val := Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le h hle)
    exact Nat.ne_of_gt hk hv.symm

/-- Least common multiple of two positive periods. -/
@[expose] public def lcmPos (a b : Nat) : Nat :=
  (a * b) / Nat.gcd a b

/-- Product of two orbits of arbitrary periods, closing at `lcm(p₁, p₂)`. -/
@[expose] public def Orbit.product (o1 : Orbit α) (o2 : Orbit β) : Orbit (α × β) where
  steps := lcmPos o1.period o2.period - 1
  table i :=
    (o1.table ⟨i.val % o1.period, Nat.mod_lt _ (Nat.succ_pos o1.steps)⟩,
     o2.table ⟨i.val % o2.period, Nat.mod_lt _ (Nat.succ_pos o2.steps)⟩)

/-- Covariant and contravariant counts in subscript, superscript order. -/
@[expose] public def rank (t : CyclicTensor α) : Nat × Nat := (t.q, t.p)

/-- A finite state index: equilibrium, or an orbit index paired with a phase in that orbit's period. -/
public abbrev State (t : CyclicTensor α) :=
  Option (Sigma fun i : Fin t.orbits.length => Fin (t.orbits.get i).period)

/-- The unique stationary index. -/
@[expose] public def equilibrium (t : CyclicTensor α) : t.State := none

/-- Each moving index is an orbit number and a phase within that orbit's period. -/
@[expose] public def atPhase (t : CyclicTensor α) (i : Fin t.orbits.length)
    (k : Fin (t.orbits.get i).period) : t.State :=
  some ⟨i, k⟩

/-- Period of the orbit containing `s` (1 for stationary equilibrium). -/
@[expose] public def orbitPeriod (t : CyclicTensor α) : t.State → Nat
  | none => 1
  | some ⟨i, _⟩ => (t.orbits.get i).period

/-- Read the actual carrier value at an index. -/
@[expose] public def value (t : CyclicTensor α) : t.State → α
  | none => t.rest
  | some ⟨i, k⟩ => (t.orbits.get i).table k

/-- Equilibrium followed by each complete orbit in declaration order. -/
@[expose] public def states (t : CyclicTensor α) : List t.State :=
  t.equilibrium :: (List.finRange t.orbits.length).flatMap fun i =>
    (List.finRange (t.orbits.get i).period).map fun k => t.atPhase i k

/-- One tick advances the phase within its orbit's period and preserves equilibrium. -/
@[expose] public def step (t : CyclicTensor α) : t.State → t.State
  | none => none
  | some ⟨i, k⟩ => some ⟨i, (t.orbits.get i).next k⟩

/-- Advance `m` ticks. -/
@[expose] public def stepN (t : CyclicTensor α) (m : Nat) (s : t.State) : t.State :=
  Nat.repeat t.step m s

/-- Half-turn along the current orbit (`⌊period / 2⌋` ticks). -/
@[expose] public def counter (t : CyclicTensor α) : t.State → t.State
  | none => none
  | some ⟨i, k⟩ => some ⟨i, (t.orbits.get i).advance ((t.orbits.get i).period / 2) k⟩

/-- Tensor product of any two cyclic tensors, adding ranks and coupling orbits at `lcm` period. -/
@[expose] public def tensor (t : CyclicTensor α) (u : CyclicTensor β) : CyclicTensor (α × β) where
  q := t.q + u.q
  p := t.p + u.p
  rest := (t.rest, u.rest)
  orbits := t.orbits.flatMap fun o1 => u.orbits.map fun o2 => Orbit.product o1 o2

theorem stepN_some (t : CyclicTensor α) (i : Fin t.orbits.length) :
    ∀ (m : Nat) (k : Fin (t.orbits.get i).period),
      t.stepN m (some ⟨i, k⟩) = some ⟨i, (t.orbits.get i).advance m k⟩
  | 0, _ => rfl
  | m + 1, k => by
    change t.step (t.stepN m (some ⟨i, k⟩)) = some ⟨i, (t.orbits.get i).next ((t.orbits.get i).advance m k)⟩
    rw [stepN_some t i m k]
    rfl

/-- The equilibrium is fixed. -/
public theorem step_equilibrium (t : CyclicTensor α) :
    t.step t.equilibrium = t.equilibrium := rfl

/-- All states on non-trivial orbits (`period > 1`) move on every tick. -/
public theorem step_ne (t : CyclicTensor α) (s : t.State) (h : 1 < t.orbitPeriod s) :
    t.step s ≠ s := by
  cases s with
  | none => exact False.elim (Nat.lt_irrefl 1 h)
  | some z =>
    obtain ⟨i, k⟩ := z
    intro heq
    have hsig := Option.some.inj heq
    have hval : ((t.orbits.get i).next k).val = k.val :=
      congrArg (fun x : Sigma fun j : Fin t.orbits.length => Fin (t.orbits.get j).period => x.2.val) hsig
    exact Orbit.next_ne (t.orbits.get i) k h (Fin.ext hval)

/-- Every state closes after its orbit's period. -/
public theorem step_closed (t : CyclicTensor α) (s : t.State) :
    t.stepN (t.orbitPeriod s) s = s := by
  cases s with
  | none => rfl
  | some z =>
    obtain ⟨i, k⟩ := z
    change t.stepN (t.orbits.get i).period (some ⟨i, k⟩) = some ⟨i, k⟩
    rw [stepN_some, Orbit.advance_period]

/-- The half-turn is an involution on every even-period orbit (and on equilibrium). -/
public theorem counter_involutive (t : CyclicTensor α) (s : t.State)
    (heven : s = t.equilibrium ∨ t.orbitPeriod s / 2 + t.orbitPeriod s / 2 = t.orbitPeriod s) :
    t.counter (t.counter s) = s := by
  cases s with
  | none => rfl
  | some z =>
    obtain ⟨i, k⟩ := z
    cases heven with
    | inl hnone => cases hnone
    | inr hhalf =>
      change (t.orbits.get i).period / 2 + (t.orbits.get i).period / 2 =
          (t.orbits.get i).period at hhalf
      have hphase : (t.orbits.get i).advance ((t.orbits.get i).period / 2)
          ((t.orbits.get i).advance ((t.orbits.get i).period / 2) k) = k := by
        rw [Orbit.advance_add, hhalf, Orbit.advance_period]
      exact congrArg (fun ph => (some ⟨i, ph⟩ : t.State)) hphase

end CyclicTensor

/-- Field values and phase aliases are names supplied by the program. -/
public abbrev Row := String × String

/-- A named N declaration and the initial values of its fields. -/
public structure Definition where
  /-- Full name of the declaration. -/
  name : String
  /-- Short alias after `as`. -/
  symbol : String
  /-- Field names and values in source order. -/
  fields : List Row
  deriving Repr

/-- Look up a declared field by name. -/
@[expose] public def Definition.field (d : Definition) (name : String) : Option String :=
  d.fields.lookup name

/-- Each field has exactly one initial value. -/
@[expose] public def validFields (fields : List Row) : Bool :=
  let names := fields.map Prod.fst
  !fields.isEmpty && names.eraseDups.length == names.length

/-- Repeated phases are allowed, but their names and aliases must stay paired. -/
@[expose] public def validPhases (phases : List Row) : Bool :=
  !phases.isEmpty && phases.all fun a =>
    phases.all fun b => (a.1 == b.1) == (a.2 == b.2)

/-- Check that a dynamics header repeats the declaration's name and alias. -/
@[expose] public def Definition.matches (d : Definition) (name symbol : String) : Bool :=
  d.name == name && d.symbol == symbol

/-- An ordered, nonempty phase table. Repeated rows retain distinct indices. -/
public abbrev Dynamics := CyclicTensor.Orbit Row

/-- Keep the declared subject and its alias together across both commands. -/
@[expose] public def Definition.dynamize (d : Definition) (name symbol : String)
    (_ : d.matches name symbol = true) (first : Row) (rest : List Row) : Dynamics :=
  CyclicTensor.Orbit.fromList first rest

/-- Read the phase at a zero-based tick, wrapping at the orbit's period. -/
@[expose] public def CyclicTensor.Orbit.atTick {α : Type} (o : CyclicTensor.Orbit α)
    (n : Nat) : α :=
  o.table ⟨n % o.period, Nat.mod_lt _ (Nat.succ_pos o.steps)⟩

end N
