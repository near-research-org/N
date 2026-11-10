import CommutativeMonoids

/-! A native carry spin hides one phase bit in a single observation, but two successive
observations recover it. No scalar encoding of states is used. -/
namespace NativeCarryDelay
open FTM FTM.CommutativeMonoids
open scoped FTM.Notation

universe u

/-- The actual native two-notch ring drives an arbitrary reversible high dial. -/
def carry {β : Type} (b : Spin β) : Spin (Two × β) :=
  @Spin.together Two β p.decideEq p.spin b Two.a

def observe {β : Type} (x : Two × β) : β := x.2

def delay {β : Type} (b : Spin β) (x : Two × β) : β × β :=
  (observe x, observe ((carry b).forward x))

/-- Two native low ticks advance the high dial exactly once, at either starting phase. -/
theorem high_after_two {β : Type} (b : Spin β) (x : Two × β) :
    observe ((carry b).forward ((carry b).forward x)) = b.forward (observe x) := by
  rcases x with ⟨x, y⟩
  cases x <;> rfl

/-- The delayed observation evolves by a reversible second-order update. -/
theorem delay_step {β : Type} (b : Spin β) (x : Two × β) :
    delay b ((carry b).forward x) = ((delay b x).2, b.forward (delay b x).1) := by
  rcases x with ⟨x, y⟩
  cases x <;> rfl

/-- The same reversible observation law works for an arbitrary high-state space. -/
def observedPairSpin {β : Type} (b : Spin β) : Spin (β × β) where
  forward := fun (y, z) => (z, b.forward y)
  backward := fun (y, z) => (b.backward z, y)
  backward_forward := by intro ⟨y, z⟩; change (b.backward (b.forward y), z) = (y, z)
                         rw [b.backward_forward]
  forward_backward := by intro ⟨y, z⟩; change (y, b.forward (b.backward z)) = (y, z)
                         rw [b.forward_backward]

/-- Histories evolve autonomously even when the delay map is not injective. -/
theorem delay_preserves_spin {β : Type} (b : Spin β) (x : Two × β) :
    delay b ((carry b).forward x) = (observedPairSpin b).forward (delay b x) :=
  delay_step b x

/-- The realizable histories are also closed under the reverse observation law. -/
theorem delay_preserves_backward {β : Type} (b : Spin β) (x : Two × β) :
    delay b ((carry b).backward x) = (observedPairSpin b).backward (delay b x) := by
  rcases x with ⟨l, y⟩
  cases l
  · change (b.backward y, b.forward (b.backward y)) = (b.backward y, y)
    rw [b.forward_backward]
  · change (y, y) = (b.backward (b.forward y), y)
    rw [b.backward_forward]

def advance {α : Type} (s : Spin α) : Nat → α → α
  | 0, x => x
  | n + 1, x => s.forward (advance s n x)

/-- Equality of two observations persists forever, including at fixed high states. -/
theorem delay_advance_eq_of_delay_eq {β : Type} (b : Spin β) (x y : Two × β)
    (h : delay b x = delay b y) (n : Nat) :
    delay b (advance (carry b) n x) = delay b (advance (carry b) n y) := by
  induction n with
  | zero => exact h
  | succ n hn =>
    change delay b ((carry b).forward (advance (carry b) n x)) =
      delay b ((carry b).forward (advance (carry b) n y))
    rw [delay_preserves_spin, delay_preserves_spin, hn]

/-- Two samples contain exactly all information available in the entire future trace. -/
theorem future_observations_eq_iff {β : Type} (b : Spin β) (x y : Two × β) :
    (∀ n, observe (advance (carry b) n x) = observe (advance (carry b) n y)) ↔
      delay b x = delay b y := by
  constructor
  · intro h
    exact Prod.ext (h 0) (h 1)
  · intro h n
    exact congrArg Prod.fst (delay_advance_eq_of_delay_eq b x y h n)

/-- One observed state always loses the low phase. -/
theorem one_sample_ambiguous {β : Type} (y : β) :
    (Two.a, y) ≠ (Two.b, y) ∧ observe (Two.a, y) = observe (Two.b, y) := by
  constructor
  · intro h
    have h' := congrArg Prod.fst h
    cases h'
  · rfl

/-- If the high dial moves, its single observed coordinate admits no deterministic update. -/
theorem no_autonomous_observed_update {β : Type} (b : Spin β) (y : β)
    (moves : b.forward y ≠ y) :
    ¬ ∃ update : β → β, ∀ x : Two × β,
      observe ((carry b).forward x) = update (observe x) := by
  rintro ⟨update, h⟩
  have h0 := h (Two.a, y)
  have h1 := h (Two.b, y)
  change y = update y at h0
  change b.forward y = update y at h1
  exact moves (h1.trans h0.symm)

/-- Two consecutive high observations recover the full native state exactly. -/
theorem delay_injective {β : Type} (b : Spin β) (moves : ∀ y, b.forward y ≠ y) :
    Function.Injective (delay b) := by
  intro ⟨l, y⟩ ⟨r, z⟩ h
  have hy : y = z := congrArg Prod.fst h
  cases hy
  cases l <;> cases r
  · rfl
  · exact False.elim (moves y (congrArg Prod.snd h).symm)
  · exact False.elim (moves y (congrArg Prod.snd h))
  · rfl

/-- A fixed high state is an exact negative control: temporal samples do not recover phase. -/
theorem fixed_high_delay_collision {β : Type} (b : Spin β) (y : β)
    (fixed : b.forward y = y) : delay b (Two.a, y) = delay b (Two.b, y) := by
  change (y, y) = (y, b.forward y)
  rw [fixed]

/-- Waiting arbitrarily long cannot recover a low phase above a fixed high state. -/
theorem fixed_high_future_collision {β : Type} (b : Spin β) (y : β)
    (fixed : b.forward y = y) (n : Nat) :
    observe (advance (carry b) n (Two.a, y)) =
      observe (advance (carry b) n (Two.b, y)) :=
  (future_observations_eq_iff b (Two.a, y) (Two.b, y)).mpr
    (fixed_high_delay_collision b y fixed) n

/-- Sharp criterion: the high-only observation is autonomous exactly when the high spin is trivial. -/
theorem autonomous_observed_update_iff {β : Type} (b : Spin β) :
    (∃ update : β → β, ∀ x : Two × β,
      observe ((carry b).forward x) = update (observe x)) ↔
      ∀ y, b.forward y = y := by
  constructor
  · rintro ⟨update, h⟩ y
    have h0 := h (Two.a, y)
    have h1 := h (Two.b, y)
    change y = update y at h0
    change b.forward y = update y at h1
    exact h1.trans h0.symm
  · intro h
    refine ⟨fun y => y, ?_⟩
    intro ⟨l,y⟩
    cases l
    · rfl
    · exact h y

/-- Sharp criterion: two samples recover every microstate exactly when no high state is fixed. -/
theorem delay_injective_iff {β : Type} (b : Spin β) :
    Function.Injective (delay b) ↔ ∀ y, b.forward y ≠ y := by
  constructor
  · intro h y hy
    have impossible := congrArg Prod.fst (h (fixed_high_delay_collision b y hy))
    cases impossible
  · exact delay_injective b

/-- The two-sample image is exactly the diagonal together with the graph of one high step. -/
theorem delay_image {β : Type} (b : Spin β) (y z : β) :
    (∃ x, delay b x = (y, z)) ↔ z = y ∨ z = b.forward y := by
  constructor
  · rintro ⟨⟨l, x⟩, h⟩
    have hx : x = y := congrArg Prod.fst h
    cases hx
    cases l
    · exact Or.inl (congrArg Prod.snd h).symm
    · exact Or.inr (congrArg Prod.snd h).symm
  · intro h
    cases h with
    | inl h => exact ⟨(Two.a, y), by cases h; rfl⟩
    | inr h => exact ⟨(Two.b, y), by cases h; rfl⟩

/-- Native two-notch flip, without numerical names. -/
def flip (x : Two) : Two := p.spin.forward x

def quarterTurn : Spin (Two × Two) where
  forward := fun (y, z) => (z, flip y)
  backward := fun (y, z) => (flip z, y)
  backward_forward := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl
  forward_backward := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl

/-- Consecutive high samples are a full native spin isomorphism for the two-by-two tower. -/
def delayIsomorphism : (p.together p).spin ≅ quarterTurn where
  forward := delay p.spin
  backward := fun
    | (Two.a, Two.a) => (Two.a, Two.a)
    | (Two.a, Two.b) => (Two.b, Two.a)
    | (Two.b, Two.a) => (Two.b, Two.b)
    | (Two.b, Two.b) => (Two.a, Two.b)
  backward_forward := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl
  forward_backward := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl
  preserves_spin := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl

/-- The delayed presentation is generated by the unchanged native axiom/spin/isomorphism rules. -/
theorem quarterTurn_generated : FTM.Theorems quarterTurn :=
  .isomorphism delayIsomorphism (p.together p).generated

/-- The second-order law is not a pair of independent simultaneous flips. -/
theorem quarterTurn_not_two_periodic (x : Two × Two) :
    quarterTurn.forward (quarterTurn.forward x) ≠ x := by
  rcases x with ⟨y,z⟩
  cases y <;> cases z <;> intro h <;> cases h

def independentFlips : Spin (Two × Two) where
  forward := fun (y,z) => (flip y, flip z)
  backward := fun (y,z) => (flip y, flip z)
  backward_forward := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl
  forward_backward := by intro ⟨y,z⟩; cases y <;> cases z <;> rfl

theorem independentFlips_two_periodic (x : Two × Two) :
    independentFlips.forward (independentFlips.forward x) = x := by
  rcases x with ⟨y,z⟩
  cases y <;> cases z <;> rfl

/-- Equal state counts do not identify these dynamics: period separates carry from diagonal flips. -/
theorem no_isomorphism_to_independentFlips : ¬ Nonempty (quarterTurn ≅ independentFlips) := by
  rintro ⟨e⟩
  let x : Two × Two := (Two.a, Two.a)
  have h : e.forward (quarterTurn.forward (quarterTurn.forward x)) = e.forward x := by
    rw [e.preserves_spin, e.preserves_spin, independentFlips_two_periodic]
  have h' := congrArg e.backward h
  rw [e.backward_forward, e.backward_forward] at h'
  exact quarterTurn_not_two_periodic x h'

#print axioms carry
#print axioms observe
#print axioms delay
#print axioms high_after_two
#print axioms delay_step
#print axioms observedPairSpin
#print axioms delay_preserves_spin
#print axioms delay_preserves_backward
#print axioms advance
#print axioms delay_advance_eq_of_delay_eq
#print axioms future_observations_eq_iff
#print axioms one_sample_ambiguous
#print axioms no_autonomous_observed_update
#print axioms delay_injective
#print axioms fixed_high_delay_collision
#print axioms fixed_high_future_collision
#print axioms autonomous_observed_update_iff
#print axioms delay_injective_iff
#print axioms delay_image
#print axioms flip
#print axioms quarterTurn
#print axioms delayIsomorphism
#print axioms quarterTurn_generated
#print axioms quarterTurn_not_two_periodic
#print axioms independentFlips
#print axioms independentFlips_two_periodic
#print axioms no_isomorphism_to_independentFlips
end NativeCarryDelay
