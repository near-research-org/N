import FTN

/-!
Exact port of the three fermion slots in `physics/ToE/src/suite/charges.py`.
The finite operators below use precisely the lower-occupied-slot parity sign
of that script. No Pauli rule, number of slots, charge assignment or physical
particle identification is inferred merely by importing FTN.
-/
namespace Physics.ParticleAlgebraSlots
open Finset

abbrev State := Fin 8
abbrev Slot := Fin 3

def occupied (s : State) (i : Slot) : Bool := s.val.testBit i.val

def occupation (s : State) : ℕ :=
  ((univ : Finset Slot).filter (fun i => occupied s i)).card

def paritySign (s : State) (i : Slot) : ℤ :=
  if (((univ : Finset Slot).filter
      (fun j => j.val < i.val ∧ occupied s j)).card % 2 = 0) then 1 else -1

/-- Matrix row is the output state and column the input state. -/
def create (i : Slot) : Matrix State State ℤ := fun out inp =>
  if !occupied inp i ∧ out.val = inp.val + 2^i.val then paritySign inp i else 0

def annihilate (i : Slot) : Matrix State State ℤ := fun out inp =>
  if occupied inp i ∧ out.val = inp.val - 2^i.val then paritySign inp i else 0

def number : Matrix State State ℤ := Matrix.diagonal (fun s => (occupation s : ℤ))

def sectorSize (k : ℕ) : ℕ :=
  ((univ : Finset State).filter (fun s => occupation s = k)).card

def charge (s : State) : ℚ := (occupation s : ℚ)/3

set_option maxRecDepth 8192 in
/-- Exact sector counts replace the old bit-pattern enumeration. -/
theorem sectors : sectorSize 0 = 1 ∧ sectorSize 1 = 3 ∧
    sectorSize 2 = 3 ∧ sectorSize 3 = 1 := by decide

set_option maxRecDepth 8192 in
/-- The signed finite matrices satisfy the canonical anticommutation relation. -/
theorem canonical_anticommutator (i j : Slot) :
    annihilate i * create j + create j * annihilate i = if i=j then 1 else 0 := by
  revert i j
  decide

set_option maxRecDepth 8192 in
theorem creation_anticommutator (i j : Slot) :
    create i * create j + create j * create i = 0 := by
  revert i j
  decide

set_option maxRecDepth 8192 in
theorem annihilation_anticommutator (i j : Slot) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  revert i j
  decide

set_option maxRecDepth 8192 in
theorem number_is_sum : number = ∑ i : Slot, create i * annihilate i := by decide

set_option maxRecDepth 8192 in
/-- A creation/annihilation pair has no matrix entries between different
occupation sectors. This is checked for the actual signed operators. -/
theorem transition_preserves_occupation (i j : Slot) (out inp : State) :
    occupation out ≠ occupation inp → (create i * annihilate j) out inp = 0 := by
  revert i j out inp
  decide

/-- The exact second-quantization formula from charges.py, now with arbitrary
complex coefficients rather than sampled numerical generators. -/
def second (M : Matrix Slot Slot ℂ) : Matrix State State ℂ := fun out inp =>
  ∑ i : Slot, ∑ j : Slot, M i j * (((create i * annihilate j) out inp : ℤ) : ℂ)

def chargeMatrix : Matrix State State ℂ := Matrix.diagonal (fun s => (charge s : ℂ))

theorem second_no_sector_mixing (M : Matrix Slot Slot ℂ) (out inp : State)
    (h : occupation out ≠ occupation inp) : second M out inp = 0 := by
  simp [second, transition_preserves_occupation _ _ out inp h]

/-- Charge commutes with every such second-quantized matrix. This proves the
sector preservation in the old colour calculation, but cannot by itself
select su(3): the theorem holds for arbitrary 3x3 coefficient matrices. -/
theorem charge_commutes_second (M : Matrix Slot Slot ℂ) :
    chargeMatrix * second M = second M * chargeMatrix := by
  ext out inp
  simp only [chargeMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : occupation out = occupation inp
  · have hq : charge out = charge inp := by simp [charge,h]
    rw [hq]
    ring
  · rw [second_no_sector_mixing M out inp h]
    ring

/-- Three slots and the script's division by three give exactly these charges. -/
theorem charge_of_occupation (s : State) (k : ℕ) (h : occupation s = k) :
    charge s = (k : ℚ)/3 := by simp [charge,h]

/-- General finite slot construction; phase composition itself does not select
three slots. All arities have the same FTN phase-composition property below. -/
abbrev States (n : ℕ) := Finset (Fin n)

theorem states_card (n : ℕ) : Fintype.card (States n) = 2^n := by
  simp [States]

noncomputable def slotPhase (n : ℕ) (s : States n) (t : ℝ) : ℂ :=
  N.ball n t ^ s.card

theorem slotPhase_add (n : ℕ) (s : States n) (t u : ℝ) :
    slotPhase n s (t+u) = slotPhase n s t * slotPhase n s u := by
  simp [slotPhase, N.ball_add, mul_pow]

theorem slotPhase_unit (n : ℕ) (s : States n) (t : ℝ) :
    ‖slotPhase n s t‖ = 1 := by
  simp [slotPhase, norm_pow, N.norm_ball]

def normalizedCharge (n : ℕ) (s : States n) : ℚ := (s.card : ℚ)/n

theorem filled_charge_one (n : ℕ) (hn : 0 < n) :
    normalizedCharge n univ = 1 := by
  simp [normalizedCharge, Nat.ne_of_gt hn]

theorem singleton_charge (n : ℕ) (i : Fin n) :
    normalizedCharge n {i} = 1/(n : ℚ) := by simp [normalizedCharge]

/-- Both alternative slot counts fit the same clock phase composition rules;
the normalized one-slot charge differs. No physical choice is made here. -/
theorem two_and_three_slot_charges :
    normalizedCharge 2 {(0 : Fin 2)} = 1/2 ∧
    normalizedCharge 3 {(0 : Fin 3)} = 1/3 := by
  norm_num [normalizedCharge]

def replay : List (ℕ × ℚ) :=
  [(sectorSize 0, 0), (sectorSize 1, 1/3), (sectorSize 2, 2/3), (sectorSize 3, 1)]

end Physics.ParticleAlgebraSlots
#print axioms Physics.ParticleAlgebraSlots.sectors
#print axioms Physics.ParticleAlgebraSlots.canonical_anticommutator
#print axioms Physics.ParticleAlgebraSlots.creation_anticommutator
#print axioms Physics.ParticleAlgebraSlots.annihilation_anticommutator
#print axioms Physics.ParticleAlgebraSlots.number_is_sum
#print axioms Physics.ParticleAlgebraSlots.transition_preserves_occupation
#print axioms Physics.ParticleAlgebraSlots.charge_commutes_second
#print axioms Physics.ParticleAlgebraSlots.slotPhase_add
#print axioms Physics.ParticleAlgebraSlots.slotPhase_unit
#print axioms Physics.ParticleAlgebraSlots.states_card
#print axioms Physics.ParticleAlgebraSlots.filled_charge_one
#print axioms Physics.ParticleAlgebraSlots.two_and_three_slot_charges
#eval Physics.ParticleAlgebraSlots.replay
