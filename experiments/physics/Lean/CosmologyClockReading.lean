import CosmologyModel

/-!
A positive construction alongside the literal-clock obstruction. The FTN clock
can be read on logarithmic cosmic time. This yields exactly the age-dependent
frequency in the old coasting model, without changing the FTN transition rule.
Its identification with observed cosmic time and photons remains a physical
interpretation to justify, not an axiom or a uniqueness claim.
-/
namespace Physics.Cosmology

noncomputable def logarithmicTime (t₀ t : ℝ) : ℝ :=
  t₀*(Real.log t-Real.log t₀)

noncomputable def logarithmicPhase (p : ℕ) (t₀ t : ℝ) : ℝ :=
  clockPhase p (logarithmicTime t₀ t)

noncomputable def ageReading (p : ℕ) (t₀ t : ℝ) : ℂ :=
  N.ball p (logarithmicTime t₀ t)

theorem logarithmicTime_reference (t₀ : ℝ) : logarithmicTime t₀ t₀ = 0 := by
  simp [logarithmicTime]

theorem ageReading_unit (p : ℕ) (t₀ t : ℝ) : ‖ageReading p t₀ t‖ = 1 :=
  N.norm_ball p _

theorem ageReading_from_phase (p : ℕ) (t₀ t : ℝ) :
    ageReading p t₀ t = Complex.exp (Complex.I*(logarithmicPhase p t₀ t : ℂ)) := by
  unfold ageReading logarithmicPhase clockPhase N.ball
  congr 1
  push_cast
  ring

/-- Multiplication of positive age ratios composes the existing FTN turns. -/
theorem logarithmicTime_multiplicative (t₀ t s : ℝ)
    (h₀ : 0 < t₀) (ht : 0 < t) (hs : 0 < s) :
    logarithmicTime t₀ (t*s/t₀) = logarithmicTime t₀ t+logarithmicTime t₀ s := by
  unfold logarithmicTime
  rw [Real.log_div (mul_ne_zero ht.ne' hs.ne') h₀.ne', Real.log_mul ht.ne' hs.ne']
  ring

theorem ageReading_multiplicative (p : ℕ) (t₀ t s : ℝ)
    (h₀ : 0 < t₀) (ht : 0 < t) (hs : 0 < s) :
    ageReading p t₀ (t*s/t₀) = ageReading p t₀ t*ageReading p t₀ s := by
  unfold ageReading
  rw [logarithmicTime_multiplicative t₀ t s h₀ ht hs, N.ball_add]

/-- The log-time reading has precisely an inverse-age instantaneous frequency. -/
theorem logarithmic_frequency (p : ℕ) (t₀ t : ℝ) (ht : 0 < t) :
    deriv (logarithmicPhase p t₀) t = (N.τ/(p : ℝ))*(t₀/t) := by
  have h := ((((Real.hasDerivAt_log ht.ne').sub_const (Real.log t₀)).const_mul t₀).const_mul N.τ).div_const (p : ℝ)
  change deriv (fun x : ℝ => N.τ*(t₀*(Real.log x-Real.log t₀))/(p : ℝ)) t = _
  rw [h.deriv]
  ring

/-- The existing clock admits a reading with the exact old age-stretch law.
This shows that the literal-clock counterexample does not exclude every reading. -/
theorem logarithmic_reading_age_stretches (p : ℕ) (t₀ t : ℝ)
    (h₀ : 0 < t₀) (ht : 0 < t) :
    deriv (logarithmicPhase p t₀) t =
      deriv (logarithmicPhase p t₀) t₀*(t₀/t) := by
  rw [logarithmic_frequency p t₀ t ht, logarithmic_frequency p t₀ t₀ h₀]
  rw [div_self h₀.ne', mul_one]

end Physics.Cosmology
#print axioms Physics.Cosmology.ageReading_from_phase
#print axioms Physics.Cosmology.ageReading_unit
#print axioms Physics.Cosmology.ageReading_multiplicative
#print axioms Physics.Cosmology.logarithmic_reading_age_stretches
