module

public import ToE.StandardModel.Photon.Isolated

/-!
# Polarization under sign reversal

The underlying results on conserved readings and exchange are in Photon.Clock.
This module extends the signs to a complex plane.
ChargeOnTicks asks which phase weights the signed states support. The last
section illustrates one particular action on the complex plane.
-/

@[expose] public section

namespace ToE.StandardModel.Photon

open Constants
open Complex (I)

noncomputable section

/-- Two histories represent the same ray when one phase relates all their ticks. -/
def SameRay (a b : ℕ → Polarization) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ n, a n = z • b n

namespace Mode

variable (m : Mode)

/-- Reverse each signed reading of the mode. -/
def conjugateAmplitude (n : ℕ) : Polarization :=
  vector (antipode (atTick m.direction n)) +
    I • vector (antipode (atTick m.direction (n + 1)))

/-- The reversed readings give the same minus sign at every tick. -/
theorem conjugate_eq (n : ℕ) :
    m.conjugateAmplitude n = (-1 : ℂ) • m.amplitude n := by
  rw [conjugateAmplitude, antipode_history, antipode_history]
  exact m.half_cycle n

/-- A half turn preserves the polarization ray. This readout is independent of energy. -/
theorem self_conjugate : SameRay m.conjugateAmplitude m.amplitude :=
  ⟨-1, by simp, m.conjugate_eq⟩

/-- The same global sign survives a superposition with arbitrary complex weights. -/
theorem superposition_conjugate (other : Mode) (a b : ℂ) :
    SameRay (fun n => a • m.conjugateAmplitude n + b • other.conjugateAmplitude n)
      (fun n => a • m.amplitude n + b • other.amplitude n) := by
  refine ⟨-1, by simp, fun n => ?_⟩
  simp [conjugate_eq]

end Mode

/-- The step on the transverse plane, in the direction of the Planck clock. -/
def step (d : Direction) (v : Polarization) : Polarization :=
  match d with
  | .forward => -quarter v
  | .backward => quarter v

/-- The step extends the discrete clock on both signed components. -/
theorem step_vector (d : Direction) (p : Phase) :
    step d (vector p) = vector (d.turn p) := by
  cases d
  · have h : clockwise p = antipode (counterclockwise p) := by
      simp [clockwise, counterclockwise, antipode, opposite_twice]
    simp [step, Direction.turn, h, antipode_vector, quarter_reading]
  · exact quarter_reading p

private theorem step_smul (d : Direction) (z : ℂ) (v : Polarization) :
    step d (z • v) = z • step d v := by
  cases d <;> simp [step, quarter]

/-- Apply an ordered list of clock steps directly to a polarization. -/
def clockSteps (modes : List Mode) (v : Polarization) : Polarization :=
  modes.foldr (fun m => step m.direction) v

/-- Forward and backward steps on the same plane commute, even when the list
retains the order in which the modes were supplied. -/
theorem clock_exchange {xs ys : List Mode} (perm : xs.Perm ys) (v : Polarization) :
    clockSteps xs v = clockSteps ys v := by
  induction perm with
  | nil => rfl
  | cons m _ ih => exact congrArg (step m.direction) ih
  | swap a b tail =>
    change step b.direction (step a.direction (clockSteps tail v)) =
      step a.direction (step b.direction (clockSteps tail v))
    cases a.direction <;> cases b.direction <;> simp [step, quarter]
  | trans _ _ first second => exact first.trans second

/-- Repetition on the same ray gives the opposite phase and preserves a nonzero signal. -/
theorem double_step (m : Mode) (n : ℕ) :
    clockSteps [m, m] (m.amplitude n) = -m.amplitude n ∧
      clockSteps [m, m] (m.amplitude n) ≠ 0 := by
  have pair : clockSteps [m, m] (m.amplitude n) = -m.amplitude n := by
    change step m.direction (step m.direction (m.amplitude n)) = _
    cases m.direction <;> simp [step, quarter, Prod.ext_iff]
  exact ⟨pair, pair.symm ▸ neg_ne_zero.mpr (m.amplitude_ne_zero n)⟩

namespace Mode

variable (m : Mode)

/-- Acting on the two readings together gives precisely the next amplitude. -/
theorem step_amplitude (n : ℕ) :
    step m.direction (m.amplitude n) = m.amplitude (n + 1) := by
  have add (d : Direction) (v w : Polarization) :
      step d (v + w) = step d v + step d w := by
    cases d <;> simp [step, quarter, add_comm]
  rw [amplitude, amplitude, add, step_smul, step_vector, step_vector]
  simp only [atTick, Function.iterate_succ_apply']

/-! ## Charge on the signed states

A gauge transformation of a charge eigenstate multiplies its amplitude by
a phase. Ask which charges act within the original signed states. The tick
to which a transformation sends each state is left entirely free.
-/

/-- The first component of every signed amplitude is a fourth root of unity. -/
theorem fourth_power (n : ℕ) : (m.amplitude n).1 ^ 4 = 1 := by
  induction n with
  | zero =>
    change (circular m.direction).1 ^ 4 = 1
    cases m.direction <;> simp [circular_values]
  | succ n ih =>
    rw [amplitude_step]
    rw [Prod.smul_fst, smul_eq_mul, mul_pow, ih, neg_pow, Complex.I_pow_four]
    norm_num

/-- The transformation law for charge q, with the angle in Planck charge units. -/
def chargePhase (u : Units) (q angle : ℝ) : ℂ :=
  Complex.exp (((q / u.charge * angle : ℝ) : ℂ) * I)

/-- Every transformed amplitude must still be attainable at some tick of the memory cycle. -/
def ChargeOnTicks (u : Units) (q : ℝ) : Prop :=
  ∀ (angle : ℝ) (n : ℕ), ∃ k, chargePhase u q angle • m.amplitude n = m.amplitude k

private theorem charge_pos (u : Units) : 0 < u.charge := by
  cases u
  · rw [Units.standard_charge]
    exact zero_lt_one
  · rw [Units.quarters_charge]
    positivity

/-- A nonzero charge would have to realize a phase whose fourth power is −1.
Every reachable signed amplitude instead has fourth power 1 on its first axis. -/
theorem tick_charge_iff (u : Units) (q : ℝ) : m.ChargeOnTicks u q ↔ q = 0 := by
  constructor
  · intro action
    by_contra hq
    have w := div_ne_zero hq (charge_pos u).ne'
    obtain ⟨k, hk⟩ := action ((Real.pi / 4) / (q / u.charge)) 0
    have h := m.fourth_power k
    rw [← hk, Prod.smul_fst, smul_eq_mul, mul_pow, fourth_power, mul_one,
      chargePhase, mul_div_cancel₀ _ w] at h
    have phase : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) ^ 4 = -1 := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    rw [phase] at h
    norm_num at h
  · rintro rfl angle n
    exact ⟨n, by simp [chargePhase]⟩

/-- Zero charge acts within the four signed states in either convention. -/
theorem tick_neutral (u : Units) : m.ChargeOnTicks u 0 := (m.tick_charge_iff u 0).mpr rfl

/-! ## Keeping only the ray

Every charge phase preserves handedness and the clock recurrence on complex
amplitudes. The ray alone cannot distinguish these actions.
-/

/-- The phase is unitary and angles compose by addition. -/
theorem charge_action (u : Units) (q a b : ℝ) :
    ‖chargePhase u q a‖ = 1 ∧
      chargePhase u q (a + b) = chargePhase u q a * chargePhase u q b := by
  refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
  simp [chargePhase, mul_add, add_mul, Complex.exp_add]

/-- Charge one in the chosen units gives a genuine periodic U(1) action. -/
theorem unit_periodic (u : Units) :
    Function.Periodic (chargePhase u u.charge) (2 * Real.pi) := by
  intro a
  rw [(charge_action u u.charge a _).2]
  simp only [chargePhase, div_self (charge_pos u).ne', one_mul]
  simp [Complex.exp_two_pi_mul_I]

/-- Any phase weight passes the same ray and time evolution checks. -/
theorem charged_ray (u : Units) (q angle : ℝ) :
    let history := fun n => chargePhase u q angle • m.amplitude n
    SameRay history m.amplitude ∧ ∀ n, step m.direction (history n) = history (n + 1) := by
  refine ⟨⟨_, (charge_action u q angle 0).1, fun _ => rfl⟩, fun n => ?_⟩
  simp only [step_smul, step_amplitude]

/-! ## Example of a phase action

Using the same phase change on the source and target makes this an adjoint action.
Its weight concerns this representation. The tick rules do not specify which
action represents electromagnetism.
-/

/-- Change the phase reference at both ends of the same step. -/
def rephase (angle : ℝ) (n : ℕ) : Polarization :=
  let z := Complex.exp (angle * I)
  z • step m.direction (z⁻¹ • m.amplitude n)

/-- The phase factors cancel for every angle and either clock direction. -/
theorem rephase_eq (angle : ℝ) (n : ℕ) :
    m.rephase angle n = m.amplitude (n + 1) := by
  simp only [rephase, step_smul, smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _),
    one_smul, step_amplitude]

/-- Charge in units of the selected Planck charge is the phase weight of the step. -/
def HasCharge (u : Units) (q : ℝ) : Prop :=
  ∀ (angle : ℝ) (n : ℕ), m.rephase angle n =
    Complex.exp (((q / u.charge * angle : ℝ) : ℂ) * I) • m.amplitude (n + 1)

/-- Only zero charge gives the observed response in either unit convention. -/
theorem charge_iff (u : Units) (q : ℝ) : m.HasCharge u q ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have w := div_ne_zero hq (charge_pos u).ne'
    have half := h (Real.pi / (q / u.charge)) 0
    rw [rephase_eq, mul_div_cancel₀ _ w, Complex.exp_pi_mul_I, neg_one_smul] at half
    exact m.amplitude_ne_zero 1 (neg_eq_self.mp half.symm)
  · rintro rfl angle n
    simp [rephase_eq]

/-- The adjoint action has weight zero at every positive energy and either handedness. -/
theorem neutral (u : Units) : m.HasCharge u 0 := (m.charge_iff u 0).mpr rfl

end Mode

end

end ToE.StandardModel.Photon
