module

public import ToE.Planck
import Mathlib.Tactic.FieldSimp

/-!
# Planck quantities in two conventions

Keep one Planck time and one Planck length as the clock and ruler.
Choose temperature and charge units so that the Boltzmann and Coulomb
constants stay at one. The energy unit changes between the two columns.

The SI comparisons below hold for every positive value of Newton's constant.
No frequency or energy is assigned to a photon by these unit choices.
-/

@[expose] public section

namespace N.Planck

/-- Two choices for the energy unit with the same clock and ruler. -/
inductive Units where
  /-- Standard Planck units measure angular phase in radians. -/
  | standard
  /-- N measures angular phase in quarter-turns. -/
  | quarters

namespace Units

noncomputable section

/-! ## Shared units -/

/-- One tick is one Planck time. -/
def time : ℝ := 1

/-- Light travels one Planck length in one tick. -/
def length : ℝ := 1

/-- Speed of light in Planck lengths per tick. -/
def c : ℝ := length / time

/-- Choose the temperature unit so that temperature measures energy. -/
def boltzmann : ℝ := 1

/-- Use the charge convention with Coulomb's constant equal to one. -/
def coulomb : ℝ := 1

/-- Planck area. -/
def area : ℝ := length ^ 2

/-- Planck volume. -/
def volume : ℝ := length ^ 3

/-- Planck acceleration. -/
def acceleration : ℝ := c / time

/-- Both conventions agree on the geometric quantities and unit choices. -/
theorem shared_values :
    time = 1 ∧ length = 1 ∧ c = 1 ∧ boltzmann = 1 ∧ coulomb = 1 ∧
    area = 1 ∧ volume = 1 ∧ acceleration = 1 := by
  simp [time, length, c, boltzmann, coulomb, area, volume, acceleration]

/-! ## One change of energy unit -/

/-- Size of the selected energy unit in standard Planck energies. -/
def scale : Units → ℝ
  | .standard => 1
  | .quarters => Real.pi / 2

variable (u : Units)

/-- One physical Planck energy measured in the selected unit. -/
def energy : ℝ := 1 / u.scale

/-- Reduced Planck constant from the action of one Planck energy over one tick. -/
def hbar : ℝ := u.energy * time

/-- Planck constant from the action of a full turn. -/
def h : ℝ := 2 * Real.pi * u.hbar

/-- Newton's constant from the Planck time relation. -/
def gravity : ℝ := time ^ 2 * c ^ 5 / u.hbar

/-- Planck mass. -/
def mass : ℝ := u.energy / c ^ 2

/-- Planck momentum. -/
def momentum : ℝ := u.mass * c

/-- Planck angular momentum. -/
def angularMomentum : ℝ := u.momentum * length

/-- Planck temperature. -/
def temperature : ℝ := u.energy / boltzmann

/-- Planck charge. -/
def charge : ℝ := Real.sqrt (u.hbar * c / coulomb)

/-- Planck force. -/
def force : ℝ := u.mass * acceleration

/-- Planck power. -/
def power : ℝ := u.energy / time

/-- Planck pressure. -/
def pressure : ℝ := u.force / area

/-- Planck energy density. -/
def energyDensity : ℝ := u.energy / volume

/-- Planck mass density. -/
def massDensity : ℝ := u.mass / volume

/-! ## The two columns of the table -/

/-- In each column, these quantities share the numerical value of Planck energy. -/
theorem energy_values :
    u.hbar = u.energy ∧ u.mass = u.energy ∧ u.momentum = u.energy ∧
    u.angularMomentum = u.energy ∧ u.temperature = u.energy ∧
    u.force = u.energy ∧ u.power = u.energy ∧ u.pressure = u.energy ∧
    u.energyDensity = u.energy ∧ u.massDensity = u.energy := by
  simp [hbar, mass, momentum, angularMomentum, temperature, force, power, pressure,
    energyDensity, massDensity, area, volume, acceleration, c, time, length, boltzmann]

/-- Standard Planck values. -/
theorem standard_values :
    standard.h = 2 * Real.pi ∧ standard.hbar = 1 ∧ standard.gravity = 1 ∧
    standard.energy = 1 ∧ standard.charge = 1 := by
  simp [h, hbar, gravity, energy, scale, charge, c, time, length, coulomb]

/-- N's quarter-turn values. -/
theorem quarter_values :
    quarters.h = 4 ∧ quarters.hbar = 2 / Real.pi ∧ quarters.gravity = Real.pi / 2 ∧
    quarters.energy = 2 / Real.pi ∧ quarters.charge = Real.sqrt (2 / Real.pi) := by
  have ratio : quarters.energy = 2 / Real.pi := by
    unfold energy scale
    field_simp
  simp [h, hbar, gravity, charge, c, time, length, coulomb, ratio]
  field_simp
  norm_num

/-- Keeping the Planck time and length fixed makes the values reciprocal. -/
theorem gravity_energy : u.gravity * u.energy = 1 := by
  have pos : 0 < u.scale := by
    cases u <;> simp [scale, Real.pi_pos]
  simp [gravity, hbar, energy, c, time, length, pos.ne']

/-! ## Conversion from SI -/

/-- Size of the chosen energy unit in joules. -/
def joules (G : ℝ) : ℝ := Planck.energy G * u.scale

variable {G : ℝ}

/-- The two energy units agree with the SI definitions in Planck. -/
theorem energy_units (G : ℝ) :
    standard.joules G = Planck.energy G ∧ quarters.joules G = quarterTurnEnergy G := by
  simp [joules, scale, quarterTurnEnergy]

/-- Converting a physical Planck energy uses the reciprocal of the chosen scale. -/
theorem energy_from_si (positive : 0 < G) :
    Planck.energy G / u.joules G = u.energy := by
  have he : 0 < Planck.energy G := by
    unfold Planck.energy Planck.hbar Planck.h Planck.c
    positivity
  rw [joules, energy, ← div_div, div_self he.ne']

/-- Converting the SI Planck constant gives the full-turn value in each column. -/
theorem h_from_si (positive : 0 < G) :
    Planck.h / (u.joules G * Planck.time G) = u.h := by
  cases u
  · rw [(energy_units G).1, normalized_h positive, standard_values.1]
  · rw [(energy_units G).2, normalized_h_quarters positive, quarter_values.1]

/-- Newton's constant has dimensions of length cubed per mass per time squared.
The mass unit in kilograms is the chosen energy unit divided by c². -/
theorem gravity_from_si (positive : 0 < G) :
    G * (u.joules G / Planck.c ^ 2) * Planck.time G ^ 2 / Planck.length G ^ 3 = u.gravity := by
  have hc : 0 < Planck.c := by norm_num [Planck.c]
  have hb : 0 < Planck.hbar := by
    unfold Planck.hbar Planck.h
    positivity
  have ht : 0 < Planck.time G := by
    unfold Planck.time
    positivity
  have ht2 : Planck.time G ^ 2 = Planck.hbar * G / Planck.c ^ 5 :=
    Real.sq_sqrt (by positivity)
  have he : Planck.energy G = Planck.hbar / Planck.time G :=
    (eq_div_iff ht.ne').mpr (action_per_tick positive)
  rw [← light_distance, joules, he]
  simp only [gravity, hbar, energy, time, c, length, div_one, one_pow, mul_one,
    one_div, inv_inv]
  field_simp
  rw [ht2]
  field_simp

end

end Units

end N.Planck
