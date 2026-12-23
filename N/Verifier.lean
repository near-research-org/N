module
prelude
public import Init

/-! Oscillators, continuation products and closure in the bare Lean kernel.
The channels are propositions. A state selects a channel without inspecting it.
Sugar checks the closing `and` before emitting selectors. For a balanced axis,
`Counter` exchanges the two endpoints and preserves the static middle.
Both vertical and inline traces supply evidence to `closed` or `halted`. -/

namespace N

/-- A two-state oscillator selects one of two channels. -/
@[expose] public def Binary : Sort 1 :=
  ∀ (_ : Sort 0), ∀ (_ : Sort 0), Sort 0

/-- Select the first channel. -/
@[expose] public def start : Binary :=
  fun (a : Sort 0) => fun (_ : Sort 0) => a

/-- Invert a binary state by exchanging the channels. -/
@[expose] public def flip : ∀ (_ : Binary), Binary :=
  fun (s : Binary) => fun (a : Sort 0) => fun (b : Sort 0) => s b a

/-- Balanced ternary selects the positive, neutral or negative channel. -/
@[expose] public def Ternary : Sort 1 :=
  ∀ (_ : Sort 0), Binary

/-- The positive endpoint. -/
@[expose] public def positive : Ternary :=
  fun (p : Sort 0) => fun (_ : Sort 0) => fun (_ : Sort 0) => p

/-- The middle channel is fixed under inversion. -/
@[expose] public def neutral : Ternary :=
  fun (_ : Sort 0) => fun (z : Sort 0) => fun (_ : Sort 0) => z

/-- Reverse the endpoints. Applying this twice eta-reduces to the original selector. -/
@[expose] public def Counter : ∀ (_ : Ternary), Ternary :=
  fun (s : Ternary) => fun (p : Sort 0) => fun (z : Sort 0) => fun (n : Sort 0) => s n z p

/-- Saturating addition on a balanced axis. Opposite endpoints select the middle. -/
@[expose] public def combine : ∀ (_ : Ternary), ∀ (_ : Ternary), Ternary :=
  fun (a : Ternary) => fun (b : Ternary) =>
    fun (p : Sort 0) => fun (z : Sort 0) => fun (n : Sort 0) =>
      a (b p p z) (b p z n) (b z n n)

/-- Four phases in cyclic order. -/
@[expose] public def Phase : Sort 1 :=
  ∀ (_ : Sort 0), ∀ (_ : Sort 0), Binary

/-- The reference phase. -/
@[expose] public def origin : Phase :=
  fun (a : Sort 0) => fun (_ : Sort 0) => fun (_ : Sort 0) => fun (_ : Sort 0) => a

/-- Advance a selector by a quarter turn. -/
@[expose] public def quarterTurn : ∀ (_ : Phase), Phase :=
  fun (s : Phase) => fun (a : Sort 0) => fun (b : Sort 0) =>
    fun (c : Sort 0) => fun (d : Sort 0) => s b c d a

/-- The opposite phase is two quarter turns away. -/
@[expose] public def halfTurn : ∀ (_ : Phase), Phase :=
  fun (s : Phase) => quarterTurn (quarterTurn s)

/-- Start a balanced selector at the first matching phase. -/
@[expose] public def initialPhase : ∀ (_ : Ternary), Phase :=
  fun (s : Ternary) => fun (a : Sort 0) => fun (b : Sort 0) =>
    fun (c : Sort 0) => fun (_ : Sort 0) => s a b c

/-- Two different phases select the first channel. Equal phases select the second. -/
@[expose] public def phaseApart : ∀ (_ : Phase), ∀ (_ : Phase), Binary :=
  fun (x : Phase) => fun (y : Phase) => fun (apart : Sort 0) => fun (same : Sort 0) =>
    x (y same apart apart apart) (y apart same apart apart)
      (y apart apart same apart) (y apart apart apart same)

/-- The two neutral crossings have different successors. -/
@[expose] public def polarity : ∀ (_ : Phase), Ternary :=
  fun (s : Phase) => fun (p : Sort 0) => fun (z : Sort 0) => fun (n : Sort 0) => s p z n z

/-- The other crossing is two ticks from the outward stroke. Project only
after turning, since the two crossings can have the same visible value. -/
@[expose] public def returnStroke : ∀ (_ : Phase), Ternary :=
  fun (s : Phase) => polarity (halfTurn s)

/-- Evolution selects a forward, stationary or backward tick. -/
@[expose] public def tick : ∀ (_ : Ternary), ∀ (_ : Phase), Phase :=
  fun (e : Ternary) => fun (s : Phase) => fun (a : Sort 0) => fun (b : Sort 0) =>
    fun (c : Sort 0) => fun (d : Sort 0) => e (s b c d a) (s a b c d) (s d a b c)

/-- A tuple supplies its fields to a continuation of type K. -/
@[expose] public def Product : ∀ (_ : Sort 1), Sort 1 :=
  fun (K : Sort 1) => ∀ (_ : K), Sort 0

/-- A binary continuation product. -/
@[expose] public def Pair : ∀ (_ : Sort 1), ∀ (_ : Sort 1), Sort 1 :=
  fun (A : Sort 1) => fun (B : Sort 1) => Product (∀ (_ : A), ∀ (_ : B), Sort 0)

/-- Supply both fields in order. -/
@[expose] public def pair :
    ∀ (A : Sort 1), ∀ (B : Sort 1), ∀ (_ : A), ∀ (_ : B), Pair A B :=
  fun (A : Sort 1) => fun (B : Sort 1) => fun (a : A) => fun (b : B) =>
    fun (k : ∀ (_ : A), ∀ (_ : B), Sort 0) => k a b

/-- Observe the first field through a predicate. -/
@[expose] public def first :
    ∀ (A : Sort 1), ∀ (B : Sort 1), ∀ (_ : Pair A B), Product (Product A) :=
  fun (A : Sort 1) => fun (B : Sort 1) => fun (p : Pair A B) =>
    fun (f : Product A) => p (fun (a : A) => fun (_ : B) => f a)

/-- Observe the second field through a predicate. -/
@[expose] public def second :
    ∀ (A : Sort 1), ∀ (B : Sort 1), ∀ (_ : Pair A B), Product (Product B) :=
  fun (A : Sort 1) => fun (B : Sort 1) => fun (p : Pair A B) =>
    fun (f : Product B) => p (fun (_ : A) => fun (b : B) => f b)

/-- Leibniz equality transports any predicate from x to y. -/
@[expose] public def Equal : ∀ (A : Sort 1), ∀ (_ : A), ∀ (_ : A), Sort 0 :=
  fun (A : Sort 1) => fun (x : A) => fun (y : A) =>
    ∀ (p : Product A), ∀ (_ : p x), p y

/-- The identity transport witnesses equal endpoints by reduction. -/
@[expose] public def refl : ∀ (A : Sort 1), ∀ (x : A), Equal A x x :=
  fun (A : Sort 1) => fun (x : A) => fun (p : Product A) => fun (h : p x) => h

/-- Supply both endpoints to a trace builder after checking their equality. -/
@[expose] public def closed :
    ∀ (A : Sort 1), ∀ (x : A), ∀ (y : A), ∀ (_ : Equal A x y),
    ∀ (K : Sort 1), ∀ (_ : ∀ (_ : A), ∀ (_ : A), Product K), Product K :=
  fun (A : Sort 1) => fun (x : A) => fun (y : A) => fun (_ : Equal A x y) =>
    fun (K : Sort 1) => fun (build : ∀ (_ : A), ∀ (_ : A), Product K) => build x y

/-- Accept a trace whose terminal evolution reduces to the static selector. -/
@[expose] public def halted :
    ∀ (e : Ternary), ∀ (_ : Equal Ternary e neutral),
    ∀ (K : Sort 1), ∀ (_ : Product K), Product K :=
  fun (e : Ternary) => fun (_ : Equal Ternary e neutral) =>
    fun (K : Sort 1) => fun (trace : Product K) => trace

/-- Both pairs of opposite ticks are half-turns. After the two return
strokes the full phase, and hence its projection, must close. -/
@[expose] public def cycle :
    ∀ (start : Phase),
    ∀ (s0 : Ternary), ∀ (_ : Equal Ternary (polarity start) s0),
    ∀ (s1 : Ternary), ∀ (_ : Equal Ternary (polarity (quarterTurn start)) s1),
    ∀ (s2 : Ternary), ∀ (_ : Equal Ternary (returnStroke start) s2),
    ∀ (s3 : Ternary), ∀ (_ : Equal Ternary (returnStroke (quarterTurn start)) s3),
    ∀ (s4 : Ternary), ∀ (_ : Equal Ternary (polarity (quarterTurn (quarterTurn (quarterTurn (quarterTurn start))))) s4),
    ∀ (_ : Equal Ternary s4 s0),
    Equal Phase (quarterTurn (quarterTurn (quarterTurn (quarterTurn start)))) start :=
  fun (start : Phase) =>
  fun (s0 : Ternary) => fun (_ : Equal Ternary (polarity start) s0) =>
  fun (s1 : Ternary) => fun (_ : Equal Ternary (polarity (quarterTurn start)) s1) =>
  fun (s2 : Ternary) => fun (_ : Equal Ternary (returnStroke start) s2) =>
  fun (s3 : Ternary) => fun (_ : Equal Ternary (returnStroke (quarterTurn start)) s3) =>
  fun (s4 : Ternary) => fun (_ : Equal Ternary (polarity (quarterTurn (quarterTurn (quarterTurn (quarterTurn start))))) s4) =>
  fun (_ : Equal Ternary s4 s0) => refl Phase start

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
    exact dif_pos h

theorem Orbit.next_last (o : Orbit α) :
    o.next ⟨o.steps, Nat.lt_succ_self o.steps⟩ = ⟨0, Nat.succ_pos o.steps⟩ :=
  dif_neg (Nat.lt_irrefl o.period)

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
  cases Nat.decLt (k.val + 1) o.period with
  | isTrue hlt =>
    rw [dif_pos hlt] at hv
    exact Nat.succ_ne_self k.val hv
  | isFalse hnot =>
    rw [dif_neg hnot] at hv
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

end N
