module

public import ToE.StandardModel.Photon.Clock

/-!
# One directed clock

Read the two signs of a Planck phase in order. Reversing both signs,
reversing time and completing a turn are different operations.

A directed mode carries a positive energy in multiples of Planck energy.
Its angular rate uses radians per tick, as in Constants.lean. The local
sign clock and the continuous optical phase are kept separate.
-/

@[expose] public section

namespace ToE.StandardModel.Photon

open Constants Modifier

/-! ## Polarization from two successive readings

Use the current pair as the real part and the next pair as the imaginary part.
The transverse coordinates are ordered so that forward means clockwise.
-/

open Complex (I)

noncomputable section

/-- Two transverse components in the clock's plane. -/
abbrev Polarization := ℂ × ℂ

/-- Embed one signed reading in the coordinate plane. -/
def vector (p : Phase) : Polarization := (coordinate p.w, coordinate p.y)

/-- Sign reversal multiplies both components by the same global phase −1. -/
theorem antipode_vector (p : Phase) : vector (antipode p) = (-1 : ℂ) • vector p := by
  obtain ⟨w, y⟩ := p
  cases w <;> cases y <;> simp [vector, antipode, coordinate, opposite]

/-- Combine the current reading with its immediate successor. -/
def circular (d : Direction) : Polarization := vector start + I • vector (d.turn start)

/-- The positive quarter-turn extended linearly to the plane. -/
def quarter (v : Polarization) : Polarization := (-v.2, v.1)

/-- The linear extension agrees with the signed clock on every state. -/
theorem quarter_reading (p : Phase) : quarter (vector p) = vector (counterclockwise p) := by
  obtain ⟨w, y⟩ := p
  cases w <;> cases y <;> simp [quarter, vector, counterclockwise, coordinate, opposite]

/-- The two clock directions give the two circular vectors. -/
theorem circular_values :
    circular .forward = (1, -I) ∧ circular .backward = (1, I) := by
  simp [circular, vector, Direction.turn, start, clockwise, counterclockwise, opposite, coordinate]

/-- Superpose the two circular vectors with complex amplitudes. -/
def combine (weights : Polarization) : Polarization :=
  weights.1 • circular .forward + weights.2 • circular .backward

/-- Recover both amplitudes from the two transverse coordinates. -/
def resolve (v : Polarization) : Polarization :=
  ((v.1 + I * v.2) / 2, (v.1 - I * v.2) / 2)

/-- Every transverse polarization has exactly one pair of circular amplitudes. -/
theorem polarization_basis : Function.Bijective combine := by
  have left : Function.LeftInverse resolve combine := by
    intro v
    apply Prod.ext <;> apply Complex.ext <;> simp [resolve, combine, circular_values] <;> ring
  have right : Function.RightInverse resolve combine := by
    intro v
    apply Prod.ext <;> apply Complex.ext <;> simp [resolve, combine, circular_values] <;> ring
  exact ⟨left.injective, right.surjective⟩

/-- Dimensionless axial spin operator on the linear extension. -/
def helicity (v : Polarization) : Polarization := I • quarter v

/-- The two directions have opposite unit weights. -/
theorem helicity_values :
    helicity (circular .forward) = -circular .forward ∧
    helicity (circular .backward) = circular .backward := by
  simp [helicity, quarter, circular_values, Complex.I_mul_I]

/-- No nonzero polarization has any other helicity, including zero. -/
theorem helicity_only {v : Polarization} (nonzero : v ≠ 0)
    {weight : ℂ} (eigen : helicity v = weight • v) :
    weight = 1 ∨ weight = -1 := by
  have twice : helicity (helicity v) = v := by
    simp [helicity, quarter, ← mul_assoc, Complex.I_mul_I]
  have linear : helicity (weight • v) = weight • helicity v := by
    apply Prod.ext <;> simp [helicity, quarter] <;> ring
  rw [eigen, linear, eigen, smul_smul, ← sq] at twice
  exact sq_eq_one_iff.mp (smul_left_injective ℂ nonzero (twice.trans (one_smul ℂ v).symm))

/-- Extend a quarter-turn to the usual rotation through any angle in the same plane. -/
def rotate (angle : ℝ) (v : Polarization) : Polarization :=
  Real.cos angle • v + Real.sin angle • quarter v

/-- Recover the discrete turn by evaluating the rotation at a quarter-circle. -/
theorem rotation_step (p : Phase) :
    rotate (Real.pi / 2) (vector p) = vector (counterclockwise p) ∧
    rotate (-(Real.pi / 2)) (vector p) = vector (clockwise p) := by
  have back : counterclockwise p = antipode (clockwise p) := by
    obtain ⟨w, y⟩ := p
    cases w <;> cases y <;> rfl
  simp [rotate, quarter_reading, back, antipode_vector]

/-- A full rotation acts as the identity on every polarization. -/
theorem full_rotation (v : Polarization) : rotate (2 * Real.pi) v = v := by
  simp [rotate]

/-- The circular amplitudes acquire opposite phases with the full angle. -/
theorem spin_one (a : ℝ) :
    rotate a (circular .forward) = Complex.exp (a * I) • circular .forward ∧
    rotate a (circular .backward) = Complex.exp (-(a : ℂ) * I) • circular .backward := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  constructor <;> apply Prod.ext <;>
    simp [rotate, quarter, circular_values, Complex.real_smul, Complex.ext_iff]

end

/-! ## One free mode in Planck units

The energy ratio is a parameter of a photon. One Planck energy sets the
scale of one radian per tick. Both handednesses use the same scale.
-/

/-- A circular mode along a fixed ray. General polarizations use the two
directions at the same energy, as in polarization_basis. -/
structure Mode where
  /-- Local direction of time. -/
  direction : Direction
  /-- Energy as a multiple of Planck energy. -/
  ratio : ℝ
  /-- A photon carries positive energy. -/
  positive : 0 < ratio

namespace Mode

noncomputable section

variable (m : Mode)

/-- Apply the existing Planck energy in the selected convention. -/
def energy (u : Units) : ℝ := m.ratio * u.energy

/-- The angular advance per tick in radians, using the Planck scale. -/
def radiansPerTick : ℝ := m.ratio

/-- Cycles per unit time. -/
def frequency : ℝ := m.radiansPerTick / (2 * Real.pi * Units.time)

/-- Length traversed during a complete optical cycle. -/
def wavelength : ℝ := 2 * Real.pi * Units.length / m.radiansPerTick

/-- Action per wavelength gives the momentum magnitude along the ray. -/
def momentum (u : Units) : ℝ := u.h / m.wavelength

/-- Both directions advance the same distance in one tick. -/
theorem light_speed : m.frequency * m.wavelength = Units.c := by
  have pos := m.positive
  simp only [frequency, wavelength, radiansPerTick, Units.length, Units.time, Units.c]
  field_simp

/-- A positive multiple of Planck energy is positive in either convention. -/
theorem energy_positive (u : Units) : 0 < m.energy u := by
  have pos := m.positive
  cases u <;> unfold energy Units.energy Units.scale <;> positivity

/-- In N's convention, one Planck energy is 2/π. -/
theorem energy_in_quarters : m.energy .quarters = m.ratio * (2 / Real.pi) := by
  rw [energy, Units.quarters_energy]

/-- The conversion from radians to complete turns gives E = h times frequency. -/
theorem energy_frequency (u : Units) : m.energy u = u.h * m.frequency := by
  unfold energy Units.h Units.hbar frequency radiansPerTick Units.time
  field_simp

/-- The same mode satisfies E = pc in either convention. -/
theorem energy_momentum (u : Units) : m.energy u = m.momentum u * Units.c := by
  rw [energy_frequency, momentum, ← light_speed m]
  have nz : m.wavelength ≠ 0 := by
    have pos := m.positive
    unfold wavelength radiansPerTick Units.length
    positivity
  field_simp

/-- The invariant mass squared vanishes for every positive energy. -/
theorem massless (u : Units) :
    m.energy u ^ 2 - (m.momentum u * Units.c) ^ 2 = 0 := by
  rw [energy_momentum, sub_self]

/-- Pair a reading with its successor at the same energy and handedness. -/
def amplitude (n : ℕ) : Polarization :=
  vector (atTick m.direction n) + I • vector (atTick m.direction (n + 1))

/-- Moving the starting tick multiplies the amplitude by a common phase. -/
theorem amplitude_step (n : ℕ) : m.amplitude (n + 1) = -I • m.amplitude n := by
  rw [amplitude, amplitude, ← antipode_history, antipode_vector]
  simp [smul_add, smul_smul, Complex.I_mul_I, add_comm]

/-- A directed mode never loses its polarization. -/
theorem amplitude_ne_zero (n : ℕ) : m.amplitude n ≠ 0 := by
  induction n with
  | zero =>
    change circular m.direction ≠ 0
    cases m.direction <;> simp [circular_values, Prod.ext_iff]
  | succ n ih =>
    rw [amplitude_step]
    exact smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ih

/-- The handedness read from adjacent signs gives the helicity at every tick. -/
theorem helicity_at (n : ℕ) :
    helicity (m.amplitude n) =
      (handedness (atTick m.direction n) (atTick m.direction (n + 1)) : ℂ) • m.amplitude n := by
  rw [handedness_at]
  induction n with
  | zero =>
    change helicity (circular m.direction) = _ • circular m.direction
    cases m.direction <;> simp [helicity_values]
  | succ n ih =>
    have linear (a : ℂ) (v : Polarization) : helicity (a • v) = a • helicity v := by
      apply Prod.ext <;> simp [helicity, quarter] <;> ring
    rw [amplitude_step, linear, ih, smul_comm]

/-- Both signs reverse after two steps. This is a single global minus sign
on the polarization, leaving the direction and energy unchanged. -/
theorem half_cycle (n : ℕ) : m.amplitude (n + 2) = (-1 : ℂ) • m.amplitude n := by
  rw [amplitude, amplitude, show n + 2 + 1 = n + 1 + 2 by omega,
    ← antipode_history, ← antipode_history, antipode_vector, antipode_vector]
  simp

/-- Both circular amplitudes return after four local steps. -/
theorem full_cycle (n : ℕ) : m.amplitude (n + 4) = m.amplitude n := by
  rw [show n + 4 = n + 2 + 2 by rfl, half_cycle, half_cycle]
  simp

end

end Mode

end ToE.StandardModel.Photon
