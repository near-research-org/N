import FTN

/-!
Exact mathematics of the preserved `strongfield.py` comparison. The exponential
clock/redshift law and optical index remain conditional physical choices.
Positive lapse is proved; no global causal geometry or event-horizon theorem is
asserted. A family with identical weak-field coefficients but different finite
potential values makes the required strong-field selection explicit.
-/
namespace Physics.GravityStrongField

noncomputable def clockRate (r : ℝ) : ℝ := Real.exp (-1/r)
noncomputable def metricTime (r : ℝ) : ℝ := Real.exp (-2/r)
noncomputable def opticalRadius (α r : ℝ) : ℝ := r*Real.exp (α/r)

theorem clock_rate_positive (r : ℝ) : 0 < clockRate r := Real.exp_pos _

/-- The displayed exp(-2u) in the source is the square of its clock rate.
It has second-order coefficient 2; the clock rate itself has coefficient 1/2. -/
theorem metric_time_is_clock_squared (r : ℝ) : metricTime r = clockRate r^2 := by
  unfold metricTime clockRate
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Exact global lower bound for the source's optical capture objective. -/
theorem optical_radius_lower_bound (α r : ℝ) (hr : 0 < r) :
    α*Real.exp 1 ≤ opticalRadius α r := by
  have he := Real.add_one_le_exp (α/r-1)
  have h := mul_le_mul_of_nonneg_left he (le_of_lt (mul_pos hr (Real.exp_pos 1)))
  have hl : (r*Real.exp 1)*(α/r-1+1) = α*Real.exp 1 := by
    field_simp
    ring
  have hu : (r*Real.exp 1)*Real.exp (α/r-1) = opticalRadius α r := by
    unfold opticalRadius
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rwa [hl, hu] at h

theorem optical_radius_attains_minimum (α : ℝ) (hα : 0 < α) :
    opticalRadius α α = α*Real.exp 1 := by
  simp [opticalRadius, hα.ne']

/-- The source's 2e capture scale is a global minimum, not just an optimizer hit. -/
theorem exponential_capture_minimum :
    opticalRadius 2 2 = 2*Real.exp 1 ∧
      ∀ r : ℝ, 0 < r → 2*Real.exp 1 ≤ opticalRadius 2 r := by
  exact ⟨optical_radius_attains_minimum 2 (by norm_num), optical_radius_lower_bound 2⟩

/-- All members have the same first two weak-field coefficients for fixed b. -/
noncomputable def exponentialFamily (b d u : ℝ) : ℝ := Real.exp (b*u+d*u^3)
noncomputable def familySlope (b d u : ℝ) : ℝ :=
  (b+3*d*u^2)*exponentialFamily b d u

theorem family_has_derivative (b d u : ℝ) :
    HasDerivAt (exponentialFamily b d) (familySlope b d u) u := by
  have h := (((hasDerivAt_id u).const_mul b).add
    (((hasDerivAt_id u).pow 3).const_mul d)).exp
  convert h using 1
  · rfl
  · unfold familySlope exponentialFamily
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    ring

theorem family_derivative (b d u : ℝ) :
    deriv (exponentialFamily b d) u = familySlope b d u :=
  (family_has_derivative b d u).deriv

theorem family_value_at_zero (b d : ℝ) : exponentialFamily b d 0 = 1 := by
  simp [exponentialFamily]

theorem family_first_derivative_at_zero (b d : ℝ) :
    deriv (exponentialFamily b d) 0 = b := by
  rw [family_derivative]
  simp [familySlope, exponentialFamily]

theorem family_second_derivative_at_zero (b d : ℝ) :
    deriv (deriv (exponentialFamily b d)) 0 = b^2 := by
  have hd : deriv (exponentialFamily b d) = familySlope b d := by
    funext u
    exact family_derivative b d u
  rw [hd]
  have hp : HasDerivAt (fun u : ℝ => b+3*d*u^2) 0 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3*d)).const_add b using 1 <;> norm_num
  have h := hp.mul (family_has_derivative b d 0)
  have hs : HasDerivAt (familySlope b d) (b^2) 0 := by
    convert h using 1
    · rfl
    · simp [familySlope, exponentialFamily]
      ring
  exact hs.deriv

/-- The squared-rate first and second derivatives reproduce -2 and 4, hence
Taylor coefficients -2 and 2, for every cubic continuation parameter. -/
theorem same_weak_field_coefficients (d : ℝ) :
    exponentialFamily (-2) d 0 = 1 ∧
      deriv (exponentialFamily (-2) d) 0 = -2 ∧
      deriv (deriv (exponentialFamily (-2) d)) 0 = 4 := by
  rw [family_value_at_zero, family_first_derivative_at_zero, family_second_derivative_at_zero]
  norm_num

/-- Matching the weak-field coefficients does not select the exponential law
at finite potential: the cubic continuation remains observable in this family. -/
theorem finite_potential_distinguishes_cubic (b d₁ d₂ : ℝ) :
    exponentialFamily b d₁ 1 = exponentialFamily b d₂ 1 ↔ d₁ = d₂ := by
  simp [exponentialFamily, Real.exp_injective.eq_iff]

/-- A concrete pair agrees at weak-field order two but differs at u=1.
This is an ambiguity of those constraints, not an adopted alternative law. -/
theorem weak_field_does_not_select_continuation :
    exponentialFamily (-2) 0 0 = exponentialFamily (-2) 1 0 ∧
    deriv (exponentialFamily (-2) 0) 0 = deriv (exponentialFamily (-2) 1) 0 ∧
    deriv (deriv (exponentialFamily (-2) 0)) 0 =
      deriv (deriv (exponentialFamily (-2) 1)) 0 ∧
    exponentialFamily (-2) 0 1 ≠ exponentialFamily (-2) 1 1 := by
  refine ⟨by rw [family_value_at_zero, family_value_at_zero],
    by rw [family_first_derivative_at_zero, family_first_derivative_at_zero],
    by rw [family_second_derivative_at_zero, family_second_derivative_at_zero], ?_⟩
  intro h
  have hn := (finite_potential_distinguishes_cubic (-2) 0 1).mp h
  norm_num at hn

end Physics.GravityStrongField
#print axioms Physics.GravityStrongField.clock_rate_positive
#print axioms Physics.GravityStrongField.metric_time_is_clock_squared
#print axioms Physics.GravityStrongField.exponential_capture_minimum
#print axioms Physics.GravityStrongField.same_weak_field_coefficients
#print axioms Physics.GravityStrongField.weak_field_does_not_select_continuation
