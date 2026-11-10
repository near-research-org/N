import FTN
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Exact ports of the closed-form calculations in
`physics/ToE/src/suite/g_factor.py` and `radiation.py`.

These theorems check the calculations performed by the existing physics suite.
They do not assert that FTN generates the circular orbit, power-law potential,
electromagnetic field, energy flux or gravitational coupling used by that suite.
In particular, their explicit model parameters are not inferred constants.
No fitted input or unproved physical premise is installed as a Lean axiom.
-/
namespace Physics.ModelCalculations

/-- In the existing loop model, `p = n * V` is the circular force balance,
`p + V` is the energy, `r / 2` the magnetic moment and `p*r` the spin.
Units are `c = e = 1`, exactly as in g_factor.py. -/
theorem circular_g_from_balance (n p V r : ℝ)
    (hn : n ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0)
    (balance : p = n * V) :
    2 * (p + V) * (r / 2) / (p * r) = (n + 1) / n := by
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * r) balance]

/-- The circular-loop prediction for a potential proportional to radius^n. -/
noncomputable def circularG (n : ℝ) : ℝ := (n + 1) / n

theorem circular_g_table :
    circularG (1 / 2) = 3 ∧ circularG 1 = 2 ∧ circularG 2 = 3 / 2 ∧
    circularG 4 = 5 / 4 ∧ circularG 16 = 17 / 16 := by
  norm_num [circularG]

/-- Selecting g=2 in this family is exactly selecting a linear potential.
The calculation therefore does not independently determine that potential. -/
theorem circular_g_two_iff (n : ℝ) (hn : n ≠ 0) :
    circularG n = 2 ↔ n = 1 := by
  unfold circularG
  rw [div_eq_iff hn]
  constructor <;> intro h <;> linarith

/-- Without a derived exponent, the circular-loop family can reproduce any
g greater than one. Fitting g therefore cannot establish the missing force law. -/
theorem any_g_above_one_has_an_exponent (g : ℝ) (hg : 1 < g) :
    ∃ n : ℝ, 0 < n ∧ circularG n = g := by
  have hpos : 0 < g - 1 := by linarith
  refine ⟨1 / (g - 1), by positivity, ?_⟩
  unfold circularG
  field_simp
  <;> ring

/-- Values quoted by g_factor.py, retained as input data, not proved measurements. -/
def quotedElectronG : ℝ := 2.00231930436
def quotedMuonG : ℝ := 2.00233184

/-- The uncorrected n=1 calculation does not equal either quoted measurement. -/
theorem circular_g_two_misses_quoted_anomalies :
    circularG 1 < quotedElectronG ∧ circularG 1 < quotedMuonG := by
  norm_num [circularG, quotedElectronG, quotedMuonG]

/-- Exact residuals replace a loose "about two" comparison. -/
theorem quoted_anomalies :
    (quotedElectronG - circularG 1) / 2 = 0.00115965218 ∧
    (quotedMuonG - circularG 1) / 2 = 0.00116592 := by
  norm_num [circularG, quotedElectronG, quotedMuonG]

/-- Radiation.py integrates the transverse kink field with sphere area weight.
This is the actual integral used there, with arbitrary charge, acceleration
and propagation speed; the field/flux formulas themselves remain model inputs. -/
noncomputable def kinkPower (q a c : ℝ) : ℝ :=
  c / (4 * Real.pi) *
    ∫ θ in (0 : ℝ)..Real.pi,
      (q * a * Real.sin θ / c ^ 2) ^ 2 * (2 * Real.pi) * Real.sin θ

theorem kink_angular_integral :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3) = 4 / 3 := by
  norm_num [integral_sin_pow_three]

/-- Exact Larmor coefficient, eliminating the numerical quadrature error. -/
theorem kinkPower_eq (q a c : ℝ) (hc : c ≠ 0) :
    kinkPower q a c = (2 / 3) * q ^ 2 * a ^ 2 / c ^ 3 := by
  have hf : (fun θ : ℝ =>
      (q * a * Real.sin θ / c ^ 2) ^ 2 * (2 * Real.pi) * Real.sin θ) =
      (fun θ : ℝ => (q ^ 2 * a ^ 2 * (2 * Real.pi) / c ^ 4) * Real.sin θ ^ 3) := by
    funext θ
    field_simp
    <;> ring
  unfold kinkPower
  rw [hf, intervalIntegral.integral_const_mul, kink_angular_integral]
  field_simp
  <;> ring

theorem normalized_kink_power : kinkPower 1 1 1 = 2 / 3 := by
  rw [kinkPower_eq 1 1 1 (by norm_num)]
  norm_num

/-- The existing gravitational comparison takes the electric-type coefficient
1/180 and squares a stipulated amplitude coupling. -/
noncomputable def quadrupoleCoefficient (amplitudeCoupling : ℝ) : ℝ :=
  amplitudeCoupling ^ 2 / 180

theorem quadrupole_coupling_two : quadrupoleCoefficient 2 = 1 / 45 := by
  norm_num [quadrupoleCoefficient]

theorem quadrupole_coupling_one : quadrupoleCoefficient 1 = 1 / 180 := by
  norm_num [quadrupoleCoefficient]

/-- The factor four in the old script is precisely the square of the assumed
factor two in amplitude, rather than a second independent prediction. -/
theorem quadrupole_amplitude_scaling (k a : ℝ) :
    quadrupoleCoefficient (k * a) = k ^ 2 * quadrupoleCoefficient a := by
  unfold quadrupoleCoefficient
  ring

end Physics.ModelCalculations

#print axioms Physics.ModelCalculations.circular_g_from_balance
#print axioms Physics.ModelCalculations.circular_g_table
#print axioms Physics.ModelCalculations.circular_g_two_iff
#print axioms Physics.ModelCalculations.any_g_above_one_has_an_exponent
#print axioms Physics.ModelCalculations.circular_g_two_misses_quoted_anomalies
#print axioms Physics.ModelCalculations.quoted_anomalies
#print axioms Physics.ModelCalculations.kink_angular_integral
#print axioms Physics.ModelCalculations.kinkPower_eq
#print axioms Physics.ModelCalculations.normalized_kink_power
#print axioms Physics.ModelCalculations.quadrupole_coupling_two
#print axioms Physics.ModelCalculations.quadrupole_coupling_one
#print axioms Physics.ModelCalculations.quadrupole_amplitude_scaling
