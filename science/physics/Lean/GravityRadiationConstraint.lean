import ModelCalculations

/-!
The old radiation comparison carries a static factor-two pull into a radiative
amplitude at finite frequency. This file checks a concrete limitation of that
argument: static normalization alone cannot select a frequency response. The
response family below is only a mathematical counterexample to that implication;
it is not an adopted physical interaction law or an added FTN axiom.
-/
namespace Physics.GravityRadiationConstraint

/-- A normalized complex response with an explicit frequency/time-scale product. -/
noncomputable def response (τ ω : ℝ) : ℂ :=
  2/(1+Complex.I*(τ*ω : ℝ))

noncomputable def radiationCoefficient (τ ω : ℝ) : ℝ :=
  Complex.normSq (response τ ω)/180

/-- Every response in this family agrees with the stipulated static factor two. -/
theorem static_response (τ : ℝ) : response τ 0 = 2 := by
  simp [response]

theorem response_power (τ ω : ℝ) :
    Complex.normSq (response τ ω) = 4/(1+(τ*ω)^2) := by
  simp [response, Complex.normSq_div, Complex.normSq_apply]
  ring

/-- Squared amplitude, not static pull alone, determines the old coefficient. -/
theorem frequency_coefficient (τ ω : ℝ) :
    radiationCoefficient τ ω = 1/(45*(1+(τ*ω)^2)) := by
  unfold radiationCoefficient
  rw [response_power]
  have hp : 0 < 1+(τ*ω)^2 := by positivity
  field_simp
  ring

theorem same_static_coefficient (τ : ℝ) :
    radiationCoefficient τ 0 = Physics.ModelCalculations.quadrupoleCoefficient 2 := by
  rw [frequency_coefficient]
  norm_num [Physics.ModelCalculations.quadrupoleCoefficient]

/-- Two equal static gains give different finite-frequency powers. Thus the
source's static doubling needs a derived radiative-response identification. -/
theorem static_pull_does_not_select_radiated_power :
    response 0 0 = response 1 0 ∧
    radiationCoefficient 0 1 = 1/45 ∧
    radiationCoefficient 1 1 = 1/90 ∧
    radiationCoefficient 0 1 ≠ radiationCoefficient 1 1 := by
  simp only [static_response, frequency_coefficient]
  norm_num

/-- Within the original frequency-independent amplitude model, matching the
full Einstein coefficient determines magnitude two, but not the amplitude sign. -/
theorem einstein_coefficient_iff (κ : ℝ) :
    Physics.ModelCalculations.quadrupoleCoefficient κ = 1/45 ↔ κ = 2 ∨ κ = -2 := by
  unfold Physics.ModelCalculations.quadrupoleCoefficient
  constructor
  · intro h
    have hp : (κ-2)*(κ+2)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with h|h
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num

end Physics.GravityRadiationConstraint
#print axioms Physics.GravityRadiationConstraint.response_power
#print axioms Physics.GravityRadiationConstraint.static_pull_does_not_select_radiated_power
#print axioms Physics.GravityRadiationConstraint.einstein_coefficient_iff
