module

public import ToE.StandardModel.Photon.Isolated
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-!
# Free motion on one spatial axis

Resolve the angular rate into two nonnegative light-cone coordinates.
They are rates along opposite spatial rays. Either ray admits both local
clock directions. This is a decomposition of one mode into coordinates.

Use total rate as energy and net flow as momentum, extending the photon
rule. The geometric mean is distinguished by invariance under reciprocal
rescaling of the two coordinates. Calibrate it by the energy at rest.
-/

@[expose] public section

namespace ToE.StandardModel.Particle

open Constants Photon

/-- Rates in radians per Planck tick. Exclude the zero-energy vacuum. -/
@[ext] structure Flow where
  /-- Along the positive ray. -/
  right : ℝ
  /-- Along the negative ray. -/
  left : ℝ
  /-- Positive-ray rate can vanish. -/
  right_nonneg : 0 ≤ right
  /-- Negative-ray rate can vanish. -/
  left_nonneg : 0 ≤ left
  /-- Some rate must remain. -/
  positive : 0 < right + left

namespace Flow

noncomputable section

variable (f : Flow)

/-- Total angular frequency, also the Planck energy ratio. -/
def rate : ℝ := f.right + f.left

/-- Momentum in units of Planck momentum. -/
def net : ℝ := f.right - f.left

/-- Rest energy in Planck units. -/
def rest : ℝ := 2 * Real.sqrt (f.right * f.left)

/-- Signed displacement in Planck lengths per tick. -/
def velocity : ℝ := f.net / f.rate

/-- A change of frame in light-cone coordinates. -/
def boost (a : ℝ) (ha : 0 < a) : Flow where
  right := a * f.right
  left := f.left / a
  right_nonneg := mul_nonneg ha.le f.right_nonneg
  left_nonneg := div_nonneg f.left_nonneg ha.le
  positive := by
    rcases lt_or_eq_of_le f.right_nonneg with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (div_nonneg f.left_nonneg ha.le)
    · have hl := f.positive
      rw [← h, zero_add] at hl
      rw [← h, mul_zero, zero_add]
      exact div_pos hl ha

/-- A reciprocal change of rates preserves the rest scale. -/
theorem rest_boost (a : ℝ) (ha : 0 < a) : (f.boost a ha).rest = f.rest := by
  simp only [rest, boost]
  rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ ha.ne']

/-- In a rest frame the entire phase rate contributes to mass. -/
theorem at_rest (h : f.net = 0) : f.rest = f.rate := by
  have equal : f.right = f.left := sub_eq_zero.mp h
  rw [rest, rate, equal, ← sq, Real.sqrt_sq f.left_nonneg, two_mul]

/-- The two rates are equalizable precisely when both are present. -/
theorem rest_frame :
    (∃ a : ℝ, ∃ ha : 0 < a, (f.boost a ha).net = 0) ↔ 0 < f.right * f.left := by
  constructor
  · rintro ⟨a, ha, h⟩
    have hr := (f.rest_boost a ha).symm.trans ((f.boost a ha).at_rest h)
    have pos : 0 < f.rest := hr.symm ▸ (show 0 < (f.boost a ha).rate from (f.boost a ha).positive)
    rw [rest] at pos
    exact Real.sqrt_pos.mp (pos_of_mul_pos_right pos (by norm_num))
  · intro h
    have r := pos_of_mul_pos_left h f.left_nonneg
    have l := pos_of_mul_pos_right h f.right_nonneg
    have pos := div_pos l r
    refine ⟨_, Real.sqrt_pos.mpr pos, sub_eq_zero.mpr ?_⟩
    change Real.sqrt (f.left / f.right) * f.right = f.left / Real.sqrt (f.left / f.right)
    rw [eq_div_iff (Real.sqrt_pos.mpr pos).ne', mul_right_comm, ← sq, Real.sq_sqrt pos.le,
      div_mul_cancel₀ _ r.ne']

/-- Boost invariance and calibration at rest force the massive formula. -/
theorem rest_unique (observe : Flow → ℝ)
    (invariant : ∀ x : Flow, ∀ a ha, observe (x.boost a ha) = observe x)
    (calibration : ∀ x : Flow, x.net = 0 → observe x = x.rate)
    (both : 0 < f.right * f.left) : observe f = f.rest := by
  obtain ⟨a, ha, h⟩ := f.rest_frame.mpr both
  rw [← invariant f a ha, calibration _ h, ← f.rest_boost a ha, at_rest _ h]

/-- The relativistic dispersion relation follows by eliminating the two rates. -/
theorem shell : f.rate ^ 2 = f.net ^ 2 + f.rest ^ 2 := by
  rw [rate, net, rest, mul_pow, Real.sq_sqrt (mul_nonneg f.right_nonneg f.left_nonneg)]
  ring

/-- For a given rest scale and momentum there is exactly one positive energy. -/
theorem rate_eq : f.rate = Real.sqrt (f.net ^ 2 + f.rest ^ 2) := by
  rw [← f.shell, Real.sqrt_sq (show 0 ≤ f.rate from f.positive.le)]

/-- Missing either ray is equivalent to zero mass. -/
theorem massless_iff : f.rest = 0 ↔ f.right = 0 ∨ f.left = 0 := by
  have h := mul_nonneg f.right_nonneg f.left_nonneg
  simp [rest, Real.sqrt_eq_zero h]

/-- The energy fractions in translation and rest sum in quadrature. -/
theorem speed : f.velocity ^ 2 + (f.rest / f.rate) ^ 2 = 1 := by
  rw [velocity, div_pow, div_pow, ← add_div, ← f.shell]
  exact div_self (pow_ne_zero 2 (show f.rate ≠ 0 from f.positive.ne'))

/-- Only massless modes move at light speed in either direction. -/
theorem light_iff : |f.velocity| = 1 ↔ f.rest = 0 := by
  have h := f.speed
  have nz : f.rate ≠ 0 := f.positive.ne'
  rw [← sq_eq_sq₀ (abs_nonneg f.velocity) zero_le_one, sq_abs, one_pow]
  constructor
  · intro equal
    rw [equal] at h
    have zero : f.rest / f.rate = 0 := by nlinarith
    exact (div_eq_zero_iff.mp zero).resolve_right nz
  · intro zero
    simpa [zero] using h

/-- The energy-momentum relation holds with either action convention. -/
theorem physical_shell (u : Units) :
    (f.rate * u.energy) ^ 2 = (f.net * u.momentum * Units.c) ^ 2 +
      (f.rest * u.mass * Units.c ^ 2) ^ 2 := by
  rw [u.momentum_eq_energy, u.mass_eq_energy, Units.c_eq_one]
  simp only [one_pow, mul_one, mul_pow, f.shell, add_mul]

/-- The positive branch for an arbitrary rest scale and signed momentum. -/
def energy (mass momentum : ℝ) : ℝ := Real.sqrt (momentum ^ 2 + mass ^ 2)

/-- At fixed rest scale, differentiating the dispersion relation gives exactly
the signed displacement per tick read from the two light-cone rates. -/
theorem group_velocity : HasDerivAt (energy f.rest) f.velocity f.net := by
  have pos : 0 < f.rate := f.positive
  have live : f.net ^ 2 + f.rest ^ 2 ≠ 0 := by rw [← f.shell]; positivity
  have square : HasDerivAt (fun p => p ^ 2 + f.rest ^ 2) (2 * f.net) f.net := by
    simpa using ((hasDerivAt_id' f.net).pow 2).add_const (f.rest ^ 2)
  have slope := square.sqrt live
  simp only [← f.rate_eq] at slope
  rw [show 2 * f.net / (2 * f.rate) = f.velocity by unfold velocity; field_simp] at slope
  exact slope

/-- Every positive rest mass implies strictly subluminal propagation. -/
theorem subluminal (massive : 0 < f.rest) : |f.velocity| < 1 := by
  have extra : 0 < (f.rest / f.rate) ^ 2 := pow_pos (div_pos massive f.positive) _
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [sq_abs]; linarith [f.speed])

/-- All non-vacuum mass and momentum pairs can be resolved into the two rates. -/
def resolve (mass momentum : ℝ) (live : 0 < energy mass momentum) : Flow :=
  have bound : |momentum| ≤ energy mass momentum := by
    rw [energy, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg mass))
  ⟨(energy mass momentum + momentum) / 2, (energy mass momentum - momentum) / 2,
    by linarith [(abs_le.mp bound).1], by linarith [(abs_le.mp bound).2], by linarith⟩

/-- Recombining recovers all the data, including the nonnegative rest scale. -/
theorem recover {m p : ℝ} (hm : 0 ≤ m) (live : 0 < energy m p) :
    (resolve m p live).rate = energy m p ∧
    (resolve m p live).net = p ∧ (resolve m p live).rest = m := by
  have total : (resolve m p live).rate = energy m p := by simp [rate, resolve]; ring
  have flow : (resolve m p live).net = p := by simp [net, resolve]; ring
  refine ⟨total, flow, ?_⟩
  have eq := (resolve m p live).shell
  rw [total, flow, energy, Real.sq_sqrt (by positivity)] at eq
  exact (sq_eq_sq₀ (by unfold rest; positivity) hm).mp (add_left_cancel eq.symm)

/-- Resolving a free mode from its observable data is an exact round trip. -/
theorem roundTrip :
    ∃ live, resolve f.rest f.net live = f := by
  have e : energy f.rest f.net = f.rate := f.rate_eq.symm
  have live : 0 < energy f.rest f.net := by rw [e]; exact f.positive
  refine ⟨live, ?_⟩
  ext <;> simp only [resolve, e] <;> unfold rate net <;> ring

/-- Include a photon travelling along the positive ray. -/
def photon (m : Photon.Mode) : Flow :=
  ⟨m.ratio, 0, m.positive.le, le_rfl, by simpa using m.positive⟩

/-- Recover the existing photon energy, momentum and speed without fitting a rest scale. -/
theorem photon_values (m : Photon.Mode) (u : Units) :
    (photon m).rate * u.energy = m.energy u ∧
    (photon m).net * u.momentum = m.momentum u ∧
    (photon m).velocity = 1 ∧ (photon m).rest = 0 := by
  have e := m.energy_momentum u
  rw [Units.c_eq_one, mul_one, Photon.Mode.energy] at e
  refine ⟨by simp [photon, rate, Photon.Mode.energy], ?_,
    by simp [photon, velocity, net, rate, m.positive.ne'], by simp [photon, rest]⟩
  simpa [photon, net, u.momentum_eq_energy] using e

end

end Flow

end ToE.StandardModel.Particle
