import FTN

/-!
Exact algebraic port of the rotating-string endpoint formulas in
`physics/ToE/src/suite/quarks.py`. These are calculations of the existing
conditional particle model, not derivations of a string tension, quark mass,
angular frequency or physical velocity from FTN.

The numerical guard `max(m, 1e-9)` is retained. Consequently the script's
physical force-balance equation holds for the stated mass only above that
guard; below it the balance uses the effective mass instead.
-/
namespace Physics.Particles.Endpoints

noncomputable def gamma (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)
noncomputable def velocity (x : ℝ) : ℝ := x / gamma x

theorem gamma_pos (x : ℝ) : 0 < gamma x := by
  unfold gamma
  positivity

theorem gamma_sq (x : ℝ) : gamma x ^ 2 = 1 + x ^ 2 := by
  unfold gamma
  exact Real.sq_sqrt (by positivity)

/-- The speed limit follows from the chosen relativistic parameterization. -/
theorem speed_strictly_below_one (x : ℝ) : |velocity x| < 1 := by
  have hg := gamma_pos x
  have hs := gamma_sq x
  have hx : |x| < gamma x := by
    nlinarith [sq_abs x, abs_nonneg x]
  rw [velocity, abs_div, abs_of_pos hg]
  exact (div_lt_one hg).mpr hx

/-- This checks the exact Lorentz-factor identity used by the old script. -/
theorem lorentz_identity (x : ℝ) : gamma x ^ 2 * (1 - velocity x ^ 2) = 1 := by
  have hg : gamma x ≠ 0 := ne_of_gt (gamma_pos x)
  have hs := gamma_sq x
  unfold velocity
  field_simp
  nlinarith

theorem gamma_mul_velocity (x : ℝ) : gamma x * velocity x = x := by
  unfold velocity
  field_simp [ne_of_gt (gamma_pos x)]

noncomputable def massFloor : ℝ := 1 / 1000000000
noncomputable def effectiveMass (m : ℝ) : ℝ := max m massFloor
noncomputable def load (sigma m omega : ℝ) : ℝ := sigma / (effectiveMass m * omega)

theorem effective_mass_pos (m : ℝ) : 0 < effectiveMass m := by
  have h : (0 : ℝ) < massFloor := by norm_num [massFloor]
  exact lt_of_lt_of_le h (le_max_right _ _)

/-- The exact equation implemented by the regulated formula. -/
theorem regulated_force_balance (sigma m omega : ℝ) (ho : omega ≠ 0) :
    m * gamma (load sigma m omega) * velocity (load sigma m omega) * omega =
      sigma * (m / effectiveMass m) := by
  rw [mul_assoc m (gamma _) (velocity _), gamma_mul_velocity]
  unfold load
  field_simp [ho, ne_of_gt (effective_mass_pos m)]

/-- For masses outside the numerical guard, this recovers the equation printed
in the script's documentation: m gamma v omega = sigma. -/
theorem physical_force_balance (sigma m omega : ℝ)
    (hm : massFloor ≤ m) (ho : omega ≠ 0) :
    m * gamma (load sigma m omega) * velocity (load sigma m omega) * omega = sigma := by
  rw [regulated_force_balance sigma m omega ho]
  have he : effectiveMass m = m := max_eq_left hm
  have hp : 0 < m := lt_of_lt_of_le (by norm_num [massFloor]) hm
  rw [he, div_self (ne_of_gt hp), mul_one]

/-- The guard makes the nominal physical balance fail for every strictly
positive tension and nonnegative mass below the floor. This diagnoses that
specific numerical guard, not the FTN inference rule or physical masslessness. -/
theorem below_floor_balance_defect (sigma m omega : ℝ)
    (hs : 0 < sigma) (hm0 : 0 ≤ m) (hm : m < massFloor) (ho : omega ≠ 0) :
    m * gamma (load sigma m omega) * velocity (load sigma m omega) * omega < sigma := by
  rw [regulated_force_balance sigma m omega ho]
  have he : effectiveMass m = massFloor := max_eq_right hm.le
  rw [he]
  have hf : (0 : ℝ) < massFloor := by norm_num [massFloor]
  have hratio : m / massFloor < 1 := (div_lt_one hf).mpr hm
  nlinarith

/-- One endpoint's energy, copied from `EJ` in quarks.py. -/
noncomputable def energy (sigma m omega : ℝ) : ℝ :=
  m * gamma (load sigma m omega) +
    sigma / omega * Real.arcsin (velocity (load sigma m omega))

/-- One endpoint's angular momentum, copied from the same calculation. -/
noncomputable def angularMomentum (sigma m omega : ℝ) : ℝ :=
  m * gamma (load sigma m omega) * velocity (load sigma m omega) ^ 2 / omega +
    sigma / (2 * omega ^ 2) *
      (Real.arcsin (velocity (load sigma m omega)) -
        velocity (load sigma m omega) * Real.sqrt (1 - velocity (load sigma m omega) ^ 2))

/-- Natural-unit scaling preserves the speed parameter, provided the artificial
mass floor is inactive at both scales. -/
theorem load_scaling (sigma m omega scale : ℝ)
    (hm : massFloor ≤ m) (hsm : massFloor ≤ scale * m)
    (ho : omega ≠ 0) (hs : scale ≠ 0) :
    load (scale ^ 2 * sigma) (scale * m) (scale * omega) = load sigma m omega := by
  have hp : 0 < m := lt_of_lt_of_le (by norm_num [massFloor]) hm
  simp only [load, effectiveMass, max_eq_left hm, max_eq_left hsm]
  field_simp
  <;> ring

/-- At unchanged angular momentum the model's energy scale remains selectable
through its supplied masses and tension. This is a model covariance, not an
identification of a measured energy unit from FTN. -/
theorem energy_scaling (sigma m omega scale : ℝ)
    (hm : massFloor ≤ m) (hsm : massFloor ≤ scale * m)
    (ho : omega ≠ 0) (hs : scale ≠ 0) :
    energy (scale ^ 2 * sigma) (scale * m) (scale * omega) =
      scale * energy sigma m omega := by
  unfold energy
  rw [load_scaling sigma m omega scale hm hsm ho hs]
  field_simp
  <;> ring

theorem angular_momentum_scaling (sigma m omega scale : ℝ)
    (hm : massFloor ≤ m) (hsm : massFloor ≤ scale * m)
    (ho : omega ≠ 0) (hs : scale ≠ 0) :
    angularMomentum (scale ^ 2 * sigma) (scale * m) (scale * omega) =
      angularMomentum sigma m omega := by
  unfold angularMomentum
  rw [load_scaling sigma m omega scale hm hsm ho hs]
  field_simp
  <;> ring

end Physics.Particles.Endpoints

#print axioms Physics.Particles.Endpoints.speed_strictly_below_one
#print axioms Physics.Particles.Endpoints.lorentz_identity
#print axioms Physics.Particles.Endpoints.physical_force_balance
#print axioms Physics.Particles.Endpoints.below_floor_balance_defect
#print axioms Physics.Particles.Endpoints.energy_scaling
#print axioms Physics.Particles.Endpoints.angular_momentum_scaling
