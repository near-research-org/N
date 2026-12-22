module
prelude
public import Init

/-! A finite presentation of a verified carrier. Distinguish a phase from
its projection: two different crossings can project to the same value.
The index type has one static point and four positions per orbit.

Import the defining module and use `Carrier.exportCyclicTensor`. For example,
`N.Primes.Prime.exportCyclicTensor` has type `N.CyclicTensor N.Primes.Prime`. The `State`
index supports Mathlib's standard finite instances for options, products
and finite ordinals. The function `value` projects it to the carrier. -/

namespace N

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
