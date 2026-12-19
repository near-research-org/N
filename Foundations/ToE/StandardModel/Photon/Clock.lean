module

public import N
public import ToE.Constants

/-!
# What follows from the Planck turns

Keep the two phase readings, their order and the untouched memory.
There is no polarization, field representation or occupation algebra here.
-/

@[expose] public section

namespace ToE.StandardModel.Photon

open N Constants

/-- The three alignment readings from N. -/
abbrev Modifier := Memory.Alignment

namespace Modifier

export Memory.Alignment (θ π τ)

end Modifier

deriving instance DecidableEq for Memory.Alignment

open Modifier

/-- A half turn swaps agreement with disagreement and fixes neutrality. -/
def opposite : Modifier → Modifier
  | .θ => .τ
  | .π => .π
  | .τ => .θ

/-- A second half turn restores the original reading. -/
theorem opposite_twice (s : Modifier) : opposite (opposite s) = s := by
  cases s <;> rfl

/-- Two consecutive alignment readings in the clockwise convention. -/
structure Phase where
  /-- The current alignment. -/
  w : Modifier
  /-- The alignment one clockwise step ahead. -/
  y : Modifier
  deriving DecidableEq

/-- One clockwise quarter-turn. -/
def clockwise (p : Phase) : Phase := ⟨p.y, opposite p.w⟩

/-- One counterclockwise quarter-turn. -/
def counterclockwise (p : Phase) : Phase := ⟨opposite p.y, p.w⟩

/-- Either handedness of the local clock in N. -/
abbrev Direction := Time.Direction

namespace Direction

export Time.Direction (forward backward)

/-- Handedness rotates the alignment pair as absolute time advances,
agreeing with `N.Category.turn`. -/
def turn : Direction → Phase → Phase
  | .forward => clockwise
  | .backward => counterclockwise

end Direction

/-- The two orientations undo each other. -/
theorem turn_roundTrip : ∀ p : Phase, counterclockwise (clockwise p) = p :=
  fun ⟨w, y⟩ => by cases w <;> rfl

/-- Going counterclockwise first also returns to the original phase. -/
theorem reverse_roundTrip : ∀ p : Phase, clockwise (counterclockwise p) = p :=
  fun ⟨w, y⟩ => by cases y <;> rfl

/-- Start in agreement with neutral next. -/
def start : Phase := ⟨θ, π⟩

/-- Four quarter-turns recover the phase in either direction. -/
theorem full_turn (direction : Direction) (p : Phase) :
    direction.turn^[4] p = p := by
  obtain ⟨w, y⟩ := p
  cases direction <;> cases w <;> cases y <;> rfl

/-- Attach the clock to any memory and turn it without changing the memory. -/
def turnMemory.{𝒩} {memory : Sort 𝒩} (direction : Direction)
    (state : PProd memory Phase) : PProd memory Phase :=
  ⟨state.1, direction.turn state.2⟩

/-- The signed reading as a coordinate. -/
def coordinate : Modifier → ℤ
  | θ => 1
  | π => 0
  | τ => -1

/-- Travel n steps from the agreed starting phase in either direction. -/
def atTick (direction : Direction) (n : ℕ) : Phase :=
  direction.turn^[n] start

/-- Reverse both readings, keeping the traversal direction. -/
def antipode (p : Phase) : Phase := ⟨opposite p.w, opposite p.y⟩

/-- The sign reversal occurs exactly halfway around the clock. -/
theorem half_turn (d : Direction) (p : Phase) : d.turn (d.turn p) = antipode p := by
  obtain ⟨w, y⟩ := p
  cases d <;> cases w <;> cases y <;> rfl

/-- The entire reversed-sign history is the original history shifted by two ticks. -/
theorem antipode_history (d : Direction) (n : ℕ) :
    antipode (atTick d n) = atTick d (n + 2) := by
  rw [atTick, atTick, Nat.add_comm, Function.iterate_add_apply, ← half_turn d]
  rfl

/-- Both signed components cancel over a full turn, from any starting state. -/
theorem sign_balance (d : Direction) (p : Phase) :
    let reading := fun q : Phase => (coordinate q.w, coordinate q.y)
    reading p + reading (d.turn p) + reading (d.turn^[2] p) + reading (d.turn^[3] p) = 0 := by
  obtain ⟨w, y⟩ := p
  cases d <;> cases w <;> cases y <;> rfl

/-- Any scalar independent of the starting phase and odd under sign reversal vanishes. -/
theorem neutral (d : Direction) (read : Phase → ℝ)
    (invariant : ∀ p, read (d.turn p) = read p)
    (odd : ∀ p, read (antipode p) = -read p) (p : Phase) : read p = 0 := by
  have h := odd p
  rw [← half_turn d, invariant, invariant] at h
  linarith

/-- Signed area of the two consecutive readings. -/
def handedness (p q : Phase) : ℤ :=
  coordinate p.w * coordinate q.y - coordinate p.y * coordinate q.w

/-- Every phase returns after four ticks, so `atTick` depends only on `n % 4`. -/
theorem atTick_mod_four (d : Direction) (n : ℕ) :
    atTick d n = atTick d (n % 4) := by
  have h : Function.Periodic (atTick d) 4 := fun k => by
    unfold atTick
    rw [Nat.add_comm, Function.iterate_add_apply, full_turn]
  have step := h.nat_mul (n / 4) (n % 4)
  rw [Nat.cast_id, Nat.mul_comm, Nat.mod_add_div] at step
  exact step

/-- The direction is recoverable from any adjacent pair, including neutral visits. -/
theorem handedness_at (d : Direction) (n : ℕ) :
    handedness (atTick d n) (atTick d (n + 1)) =
      match d with | .forward => -1 | .backward => 1 := by
  have next : atTick d (n + 1) = d.turn (atTick d n) :=
    Function.iterate_succ_apply' d.turn n start
  rw [next, atTick_mod_four d n]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h] <;> cases d <;> rfl

/-- The sum of two adjacent readings has squared norm two in the clock plane. -/
theorem adjacent_norm (d : Direction) (n : ℕ) :
    let p := atTick d n
    let q := atTick d (n + 1)
    (coordinate p.w + coordinate q.w) ^ 2 + (coordinate p.y + coordinate q.y) ^ 2 = 2 := by
  dsimp only
  have next : atTick d (n + 1) = d.turn (atTick d n) :=
    Function.iterate_succ_apply' d.turn n start
  rw [next, atTick_mod_four d n]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h] <;> cases d <;> rfl

/-! ## Conservation and sign reversal -/

section

variable {M : Sort*}

/-- Allow reversal to act on memory too. The tick still uses `turnMemory`. -/
def SignedConserved (d : Direction) (reverse : M → M) (read : PProd M Phase → ℝ) : Prop :=
  (∀ s, read (turnMemory d s) = read s) ∧
    ∀ m p, read ⟨reverse m, antipode p⟩ = -read ⟨m, p⟩

/-- At a fixed memory the two-tick shift supplies the entire sign reversal. -/
theorem SignedConserved.zero {d : Direction} {reverse : M → M}
    {read : PProd M Phase → ℝ} (law : SignedConserved d reverse read)
    {m : M} (fixed : reverse m = m) (p : Phase) : read ⟨m, p⟩ = 0 := by
  apply neutral d (fun phase => read ⟨m, phase⟩) (fun phase => law.1 ⟨m, phase⟩) _ p
  intro phase
  simpa only [fixed] using law.2 m phase

/-- If the memory itself changes under reversal, it can store opposite readings
of one Planck charge without changing either tick rule. -/
theorem memory_witness (d : Direction) (u : Units) (reverse : M → M)
    (twice : Function.Involutive reverse) {m : M} (moved : reverse m ≠ m) :
    ∃ read, SignedConserved d reverse read ∧ ∀ p, read ⟨m, p⟩ = u.charge := by
  classical
  let weight (x : M) := if x = m then u.charge else 0
  let read (s : PProd M Phase) := weight s.1 - weight (reverse s.1)
  refine ⟨read, ⟨fun _ => rfl, fun x _ => ?_⟩, fun _ => ?_⟩
  · simp [read, twice x]
  · simp [read, weight, moved]

/-- The turns force all conserved signed readings to vanish exactly at memories
fixed by reversal. -/
theorem forced_zero_iff (d : Direction) (reverse : M → M)
    (twice : Function.Involutive reverse) (m : M) (p : Phase) :
    (∀ read, SignedConserved d reverse read → read ⟨m, p⟩ = 0) ↔ reverse m = m := by
  refine ⟨fun all => ?_, fun fixed _ law => law.zero fixed p⟩
  by_contra moved
  obtain ⟨read, law, value⟩ := memory_witness d .standard reverse twice moved
  have bad := all read law
  rw [value, Units.standard_charge] at bad
  exact one_ne_zero bad

/-- Reversing just the Planck signs leaves no nonzero conserved signed reading.
The memory can include any energy, handedness or prime label. -/
theorem signed_conserved_iff (d : Direction) (read : PProd M Phase → ℝ) :
    SignedConserved d id read ↔ ∀ s, read s = 0 := by
  refine ⟨fun law ⟨m, p⟩ => law.zero (m := m) rfl p, fun zero => ?_⟩
  exact ⟨fun s => (zero _).trans (zero s).symm, fun m p => by rw [zero, zero, neg_zero]⟩

end

/-! ## Composing turns on one memory -/

/-- The complete final state is independent of the order of two Planck turns. -/
theorem turns_commute {M : Sort*} (a b : Direction) (s : PProd M Phase) :
    turnMemory a (turnMemory b s) = turnMemory b (turnMemory a s) := by
  obtain ⟨m, ⟨w, y⟩⟩ := s
  cases a <;> cases b <;> cases w <;> cases y <;> rfl

/-- Even an arbitrary complex readout of the final state has exchange weight +1
whenever it gives a nonzero signal. -/
theorem composed_weight {M : Sort*} (a b : Direction) (s : PProd M Phase)
    (read : PProd M Phase → ℂ) (signal : read (turnMemory a (turnMemory b s)) ≠ 0)
    (z : ℂ) :
    read (turnMemory b (turnMemory a s)) = z * read (turnMemory a (turnMemory b s)) ↔
      z = 1 := by
  rw [turns_commute b a]
  exact ⟨fun h => mul_right_cancel₀ signal (h.symm.trans (one_mul _).symm),
    fun h => by rw [h, one_mul]⟩

/-- Repeating the same turn gives a visible signal on the original signed axis. -/
theorem repeated_turn {M : Sort*} (m : M) (a : Direction) :
    coordinate (turnMemory a (turnMemory a ⟨m, start⟩)).2.w = -1 := by
  cases a <;> rfl

/-- A single exchange weight for the signed output of all ordered turns is forced
to be +1. Repetition supplies a nonzero case, even if other readings vanish. -/
theorem turn_exchange_iff {M : Sort*} (m : M) (z : ℂ) :
    let output := fun a b => (coordinate (turnMemory a (turnMemory b ⟨m, start⟩)).2.w : ℂ)
    (∀ a b, output b a = z * output a b) ↔ z = 1 := by
  intro output
  constructor
  · intro swap
    have h := swap .forward .forward
    simpa [output, repeated_turn] using h.symm
  · rintro rfl a b
    dsimp [output]
    rw [one_mul, turns_commute b a]

/-! ## Exchanging two directed clocks

A sample retains two successive signs. The two slots stay ordered and their
starting ticks can be shifted independently. No symmetry is imposed on a readout.
-/

/-- One observed step of the Planck clock. -/
def sample (d : Direction) (n : ℕ) : Phase × Phase := (atTick d n, atTick d (n + 1))

/-- A two-clock readout with independent choices of starting tick. -/
def StablePair (f : (Phase × Phase) → (Phase × Phase) → ℂ) : Prop :=
  ∀ a b i j, f (sample a i) (sample b j) = f (sample a 0) (sample b 0)

/-- A candidate scalar gained on swapping two clocks, only on reachable samples. -/
def SwapWeight (f : (Phase × Phase) → (Phase × Phase) → ℂ) (z : ℂ) : Prop :=
  ∀ a b i j, f (sample b j) (sample a i) = z * f (sample a i) (sample b j)

/-- A nonzero response to two identical steps rules out every exchange weight except +1. -/
theorem SwapWeight.same {f : (Phase × Phase) → (Phase × Phase) → ℂ} {z : ℂ}
    (swap : SwapWeight f z) {a : Direction} {i : ℕ}
    (signal : f (sample a i) (sample a i) ≠ 0) : z = 1 :=
  mul_right_cancel₀ signal ((swap a a i i).symm.trans (one_mul _).symm)

/-- The sign of a turn can be read directly from a sample. -/
noncomputable def orientation (s : Phase × Phase) : ℂ := handedness s.1 s.2

private theorem orientation_stable (a : Direction) (i : ℕ) :
    orientation (sample a i) = orientation (sample a 0) := by
  simp only [orientation, sample, handedness_at]

/-- The product of the two observed handednesses can be recovered, with opposite
sign, from the final reading of one memory. This holds at any two starting ticks. -/
theorem pair_as_turns {M : Sort*} (m : M) (a b : Direction) (i j : ℕ) :
    orientation (sample a i) * orientation (sample b j) =
      -(coordinate (turnMemory a (turnMemory b ⟨m, start⟩)).2.w : ℂ) := by
  rw [orientation_stable a i, orientation_stable b j]
  cases a <;> cases b <;> norm_num [orientation, sample, handedness_at,
    turnMemory, Direction.turn, clockwise, counterclockwise, start, opposite, coordinate]

/-- Any signal that can be recovered from the composed turns is symmetric.
No choice of multiplication on the readouts is needed. -/
theorem exchange_of_turns {M : Sort*} (s : PProd M Phase)
    (read : PProd M Phase → ℂ) (f : (Phase × Phase) → (Phase × Phase) → ℂ)
    (recover : ∀ a b i j, f (sample a i) (sample b j) =
      read (turnMemory a (turnMemory b s))) : SwapWeight f 1 := by
  intro a b i j
  rw [recover, recover, turns_commute a b, one_mul]

/-- Both exchange signs occur even for readouts independent of both starting ticks.
The product of the two turns is symmetric and their difference is antisymmetric. -/
theorem exchange_weights (z : ℂ) :
    (∃ f, StablePair f ∧ SwapWeight f z ∧
      f (sample .forward 0) (sample .backward 0) ≠ 0) ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨f, _, swap, signal⟩
    apply sq_eq_one_iff.mp
    apply mul_right_cancel₀ signal
    rw [sq, mul_assoc, ← swap, ← swap, one_mul]
  · rintro (rfl | rfl)
    · refine ⟨fun x y => orientation x * orientation y, ?_, ?_, ?_⟩
      · intro a b i j
        dsimp only
        rw [orientation_stable a i, orientation_stable b j]
      · exact exchange_of_turns ⟨(), start⟩ (fun s => -(coordinate s.2.w : ℂ))
          _ (pair_as_turns ())
      · norm_num [orientation, sample, handedness_at]
    · refine ⟨fun x y => orientation x - orientation y, ?_, ?_, ?_⟩
      · intro a b i j
        dsimp only
        rw [orientation_stable a i, orientation_stable b j]
      · intro a b i j
        dsimp only
        rw [neg_one_mul, neg_sub]
      · norm_num [orientation, sample, handedness_at]

end ToE.StandardModel.Photon
