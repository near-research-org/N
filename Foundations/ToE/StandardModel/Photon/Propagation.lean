module

public import ToE.StandardModel.Photon.Antiparticle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A free photon on a fixed ray

Take a positive-frequency plane wave, with distance in Planck lengths and
time in Planck ticks. The clock records local orientation. Its four samples
per turn need not follow the optical phase at a given energy.
-/

@[expose] public section

namespace ToE.StandardModel.Photon.Mode

open Constants
open Complex (I)

noncomputable section

variable (m : Mode)

/-- The angular rate attached to the energy is positive for either local direction. -/
theorem frequency_positive : 0 < m.frequency := by
  unfold frequency radiansPerTick Units.time
  exact div_pos m.positive (by positivity)

/-- Propagate any transverse polarization at this mode's frequency along the chosen ray.
The sign convention is exp(i(kx − ωt)), with k = ω in normalized units. -/
def propagate (v : Polarization) (x t : ℝ) : Polarization :=
  Complex.exp ((m.radiansPerTick * (x - t) : ℝ) * I) • v

/-- Circular wave matching the local clock at the origin. -/
def wave (x t : ℝ) : Polarization := m.propagate (m.amplitude 0) x t

/-- Both coordinates vary continuously with position and time. -/
theorem continuous_wave : Continuous (fun p : ℝ × ℝ => m.wave p.1 p.2) := by
  unfold wave propagate
  fun_prop

/-- Propagation keeps the polarization ray, including the relative phase of its components. -/
theorem polarization_conserved (v : Polarization) (x t : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ m.propagate v x t = z • v :=
  ⟨_, Complex.norm_exp_ofReal_mul_I (m.radiansPerTick * (x - t)), rfl⟩

/-- No step of propagation takes a circular mode to zero. -/
theorem wave_ne_zero (x t : ℝ) : m.wave x t ≠ 0 :=
  smul_ne_zero (Complex.exp_ne_zero _) (m.amplitude_ne_zero 0)

/-- The spin measured at any clock tick is the helicity everywhere along the ray. -/
theorem wave_helicity (n : ℕ) (x t : ℝ) :
    helicity (m.wave x t) = (m.spin n : ℂ) • m.wave x t := by
  have linear (a : ℂ) (v : Polarization) : helicity (a • v) = a • helicity v := by
    apply Prod.ext <;> simp [helicity, quarter] <;> ring
  have spin_eq : m.spin n = m.spin 0 := by simp only [spin, handedness_at]
  rw [wave, propagate, linear, m.spin_eigen, spin_eq, smul_comm]

/-- A fixed phase travels one Planck length per Planck tick for both helicities. -/
theorem translation (v : Polarization) (x t dt : ℝ) :
    m.propagate v (x + Units.c * dt) (t + dt) = m.propagate v x t := by
  simp [propagate]

/-- The wavelength defined by the energy is a spatial period of the field. -/
theorem spatial_period (v : Polarization) (x t : ℝ) :
    m.propagate v (x + m.wavelength) t = m.propagate v x t := by
  have phase : m.radiansPerTick * (x + m.wavelength - t) =
      m.radiansPerTick * (x - t) + 2 * Real.pi := by
    have pos := m.positive
    unfold wavelength radiansPerTick Units.length
    field_simp
    ring
  unfold propagate
  rw [phase, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp [Complex.exp_two_pi_mul_I]

/-- The corresponding time period is exactly the reciprocal of the frequency
as a chosen full turn. -/
theorem temporal_period (v : Polarization) (x t : ℝ) :
    m.propagate v x (t + 1 / m.frequency) = m.propagate v x t := by
  have dt : Units.c * (1 / m.frequency) = m.wavelength := by
    rw [← m.light_speed]
    have pos := m.frequency_positive
    field_simp
  have along := m.translation v x t (1 / m.frequency)
  rwa [dt, m.spatial_period] at along

/-- A time step at the origin multiplies the wave by its optical phase. -/
theorem wave_step (t : ℝ) :
    m.wave 0 (t + 1) = Complex.exp (-(m.radiansPerTick : ℂ) * I) • m.wave 0 t := by
  unfold wave propagate
  rw [smul_smul, ← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- The discrete quarter-turn agrees at every integer tick exactly when the
angular rate agrees with a quarter-turn modulo full turns. -/
theorem samples_iff :
    (∀ n : ℕ, m.wave 0 n = m.amplitude n) ↔
      ∃ k : ℤ, m.radiansPerTick = Real.pi / 2 + k * (2 * Real.pi) := by
  have init : m.wave 0 0 = m.amplitude 0 := by simp [wave, propagate]
  have aliasing : Complex.exp (-(m.radiansPerTick : ℂ) * I) = -I ↔
      ∃ k : ℤ, m.radiansPerTick = Real.pi / 2 + k * (2 * Real.pi) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I, Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨k, h⟩
      refine ⟨-k, Complex.ofReal_injective ?_⟩
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast
      linear_combination -h
    · rintro ⟨k, h⟩
      refine ⟨-k, ?_⟩
      rw [h]
      push_cast
      ring
  rw [← aliasing]
  constructor
  · intro agrees
    have first := agrees (0 + 1)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, wave_step, init, amplitude_step] at first
    exact smul_left_injective ℂ (m.amplitude_ne_zero 0) first
  · intro step n
    induction n with
    | zero => simpa using init
    | succ n ih => rw [Nat.cast_succ, wave_step, ih, step, amplitude_step]

/-- In N's convention all and only energies 1, 5, 9, … match the clock samples.
Positive energy rules out negative aliases. -/
theorem samples_energy_iff :
    (∀ n : ℕ, m.wave 0 n = m.amplitude n) ↔
      ∃ k : ℕ, m.energy .quarters = 1 + 4 * k := by
  rw [samples_iff, energy_in_quarters]
  have pos := Real.pi_pos
  unfold radiansPerTick
  constructor
  · rintro ⟨k, hk⟩
    have nonneg : 0 ≤ k := by
      by_contra! neg
      have bound : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [m.positive]
    refine ⟨k.toNat, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg, hk]
    field_simp
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp at hk
    push_cast
    linarith

end

end ToE.StandardModel.Photon.Mode
