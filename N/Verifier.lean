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
/-- The rank and finite data of a carrier. Each row function is in tick order. -/
public structure CyclicTensor (α : Type) where
  /-- Number of covariant slots. -/
  q : Nat
  /-- Number of contravariant slots. -/
  p : Nat
  /-- The neutral value of the carrier. -/
  rest : α
  /-- One row table per independent orbit, starting at its declared opening. -/
  orbits : List (Fin 4 → α)

namespace CyclicTensor

variable {α : Type}

/-- Tabulate a verified four-tick orbit. -/
@[expose] public def cycle (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Covariant and contravariant counts in subscript, superscript order. -/
@[expose] public def rank (t : CyclicTensor α) : Nat × Nat := (t.q, t.p)

/-- A finite state index, with the static point outside the moving orbits. -/
public abbrev State (t : CyclicTensor α) := Option (Fin t.orbits.length × Fin 4)

/-- The unique stationary index. -/
@[expose] public def equilibrium (t : CyclicTensor α) : t.State := none

/-- Each moving index is a cycle number and a phase. -/
@[expose] public def atPhase (t : CyclicTensor α) (i : Fin t.orbits.length) (k : Fin 4) :
    t.State := some (i, k)

/-- Read the actual carrier value at an index. -/
@[expose] public def value (t : CyclicTensor α) : t.State → α
  | none => t.rest
  | some (i, k) => t.orbits.get i k

/-- Phase 0 of a traversal. -/
public abbrev phase0 : Fin 4 := ⟨0, Nat.le.refl.step.step.step⟩
/-- Phase 1 of a traversal. -/
public abbrev phase1 : Fin 4 := ⟨1, Nat.le.refl.step.step⟩
/-- Phase 2 of a traversal. -/
public abbrev phase2 : Fin 4 := ⟨2, Nat.le.refl.step⟩
/-- Phase 3 of a traversal. -/
public abbrev phase3 : Fin 4 := ⟨3, Nat.le.refl⟩

/-- Equilibrium followed by each complete orbit in declaration order. -/
@[expose] public def states (t : CyclicTensor α) : List t.State :=
  t.equilibrium :: (List.finRange t.orbits.length).flatMap fun i =>
    [t.atPhase i phase0, t.atPhase i phase1, t.atPhase i phase2, t.atPhase i phase3]

/-- One tick advances the phase and preserves the orbit. -/
@[expose] public def step (t : CyclicTensor α) : t.State → t.State
  | none => none
  | some (i, k) => some (i, cycle phase1 phase2 phase3 phase0 k)

/-- The opposite point is two ticks away. -/
@[expose] public def counter (t : CyclicTensor α) (s : t.State) : t.State :=
  t.step (t.step s)

/-- A phase predicate holds if it holds at all four indices. -/
theorem allPhases (P : Fin 4 → Prop) (a : P phase0) (b : P phase1) (c : P phase2) (d : P phase3) :
    ∀ k, P k
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨n + 4, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 n) h)

/-- The equilibrium is fixed. -/
public theorem step_equilibrium (t : CyclicTensor α) :
    t.step t.equilibrium = t.equilibrium := rfl

/-- All other states move on every tick. -/
public theorem step_ne (t : CyclicTensor α) (s : t.State) (h : s ≠ t.equilibrium) :
    t.step s ≠ s := by
  cases s with
  | none => exact False.elim (h rfl)
  | some z =>
    obtain ⟨i, k⟩ := z
    have move : ∀ j : Fin 4, cycle phase1 phase2 phase3 phase0 j ≠ j :=
      allPhases _ (by decide) (by decide) (by decide) (by decide)
    exact fun e => move k (congrArg Prod.snd (Option.some.inj e))

/-- Four successive ticks close every orbit. -/
public theorem period_four (t : CyclicTensor α) (s : t.State) :
    t.step (t.step (t.step (t.step s))) = s := by
  cases s with
  | none => rfl
  | some z =>
    obtain ⟨i, k⟩ := z
    revert k
    exact allPhases _ rfl rfl rfl rfl

/-- The half-turn is an involution. -/
public theorem counter_involutive (t : CyclicTensor α) (s : t.State) :
    t.counter (t.counter s) = s := t.period_four s

/-- Moving states cannot have period two. Together with `step_ne` and
`period_four` this gives exact period four away from equilibrium. -/
public theorem counter_ne (t : CyclicTensor α) (s : t.State) (h : s ≠ t.equilibrium) :
    t.counter s ≠ s := by
  cases s with
  | none => exact False.elim (h rfl)
  | some z =>
    obtain ⟨i, k⟩ := z
    let tick := cycle phase1 phase2 phase3 phase0
    have move : ∀ j : Fin 4, tick (tick j) ≠ j :=
      allPhases _ (by decide) (by decide) (by decide) (by decide)
    exact fun e => move k (congrArg Prod.snd (Option.some.inj e))

end CyclicTensor

end N
