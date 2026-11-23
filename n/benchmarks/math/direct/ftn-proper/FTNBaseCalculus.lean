import FTNExpressions

/-!
# Calculus along prime coordinates at the shared FTN time

The coordinate index names a prime base. Every coordinate is evaluated at the
same t. A base rate varies that prime coordinate in its actual tangent direction
while the other coordinates are fixed. This is not the earlier two-time
`integral₂` construction. Smoothness of a functional is an explicit hypothesis;
no smoothness of an origin test or of the RH quantity is assumed.
-/

namespace FTNExpressions

variable {ι : Type*}

noncomputable def primeConfiguration (bases : ι → PrimeBase) (t : ℝ) : ι → ℂ :=
  fun i => ((bases i) ^ (t·τ)).position

noncomputable def primeVelocity (bases : ι → PrimeBase) (t : ℝ) : ι → ℂ :=
  fun i => primeConfiguration bases t i * (Complex.I * N.τ / (bases i).val)

/-- The configuration is a view of ε's prime family. -/
theorem configuration_from_epsilon (bases : ι → PrimeBase) (t : ℝ) :
    primeConfiguration bases t =
      fun i => ((ε ^ (t·τ)).atPrime (bases i)).position := by
  funext i
  rw [epsilon_contains_prime]
  rfl

/-- All prime coordinates follow their unchanged trajectories at the same t. -/
theorem configuration_hasDerivAt (bases : ι → PrimeBase) (t : ℝ) :
    HasDerivAt (primeConfiguration bases) (primeVelocity bases t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact position_derivative (.prime (bases i)) t

/-- Every prime coordinate of ε evolves at the one shared time. -/
theorem all_prime_coordinates_hasDerivAt (t : ℝ) :
    HasDerivAt (primeConfiguration (fun p : PrimeBase => p))
      (primeVelocity (fun p : PrimeBase => p) t) t :=
  configuration_hasDerivAt _ t

/-- The zero-initial primitive of one continuous prime position. -/
noncomputable def primePositionPrimitive (p : PrimeBase) (t : ℝ) : ℂ :=
  (((p ^ (t·τ)).position) - 1) / (Complex.I * N.τ / p.val)

theorem primePositionPrimitive_hasDerivAt (p : PrimeBase) (t : ℝ) :
    HasDerivAt (primePositionPrimitive p) ((p ^ (t·τ)).position) t := by
  have hc : Complex.I * (N.τ : ℂ) / p.val ≠ 0 := by
    have hτ : (N.τ : ℂ) ≠ 0 := by
      exact_mod_cast (show N.τ ≠ 0 by unfold N.τ; positivity)
    have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hτ) hp
  have h := ((position_derivative (.prime p) t).sub_const 1).div_const
    (Complex.I * (N.τ : ℂ) / p.val)
  change HasDerivAt (primePositionPrimitive p)
    (((p ^ (t·τ)).position * (Complex.I * N.τ / p.val)) /
      (Complex.I * N.τ / p.val)) t at h
  rwa [mul_div_cancel_right₀ _ hc] at h

theorem primePositionPrimitive_zero (p : PrimeBase) :
    primePositionPrimitive p 0 = 0 := by
  change (N.ball p.val 0 - 1) / (Complex.I * N.τ / p.val) = 0
  simp [N.ball]

/-- The native prime trajectory has this primitive under continuous integration. -/
theorem integral_prime_position (p : PrimeBase) (t : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..t, (p ^ (x·τ)).position) =
      primePositionPrimitive p t := by
  have hc : Continuous (fun x : ℝ => (p ^ (x·τ)).position) := by
    exact continuous_iff_continuousAt.mpr (fun x =>
      (position_derivative (.prime p) x).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primePositionPrimitive_hasDerivAt p x)
    (hc.intervalIntegrable (0 : ℝ) t)
  simpa only [primePositionPrimitive_zero, sub_zero] using h

/-- The continuous integral of a prime position cancels exactly when that
prime returns to the origin. This includes every complete turn, for every p. -/
theorem integral_prime_position_eq_zero_iff (p : PrimeBase) (t : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..t, (p ^ (x·τ)).position) = 0 ↔
      (p ^ (t·τ)).atOrigin := by
  have hτ : (N.τ : ℂ) ≠ 0 := by
    exact_mod_cast (show N.τ ≠ 0 by unfold N.τ; positivity)
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hc := div_ne_zero (mul_ne_zero Complex.I_ne_zero hτ) hp
  rw [integral_prime_position]
  unfold primePositionPrimitive
  rw [div_eq_zero_iff, or_iff_left hc, sub_eq_zero]
  rfl

/-- The user's origin composition is characterized by the two continuous
integrals cancelling separately, at the same t. -/
theorem composition_iff_integrals_cancel (p q : PrimeBase) (t : ℝ) :
    (FTNExpressions.Composition.mk (p ^ (t·τ)) (q ^ (t·τ))) ↔
      (∫ x : ℝ in (0 : ℝ)..t, (p ^ (x·τ)).position) = 0 ∧
      (∫ x : ℝ in (0 : ℝ)..t, (q ^ (x·τ)).position) = 0 := by
  rw [composition_is_origin_meeting, integral_prime_position_eq_zero_iff,
    integral_prime_position_eq_zero_iff]

/-- One prime's angular distance is already bounded by ε's angular distance.
This is a closed calculation for every prime, not the missing RH estimate. -/
theorem prime_distance_le_epsilon_distance (p : PrimeBase) {t : ℝ}
    (ht : 0 ≤ t) :
    (p ^ (t·τ)).distance.coefficient ≤ (ε ^ (t·τ)).distance.coefficient := by
  rw [prime_distance, epsilon_distance, epsilon_keeps_coefficient,
    epsilon_keeps_coefficient]
  exact div_le_self ht (by exact_mod_cast p.property.one_le)

/-- Coordinatewise integration of ε's whole prime family. -/
noncomputable def configurationPrimitive (bases : ι → PrimeBase) (t : ℝ) : ι → ℂ :=
  fun i => primePositionPrimitive (bases i) t

theorem configurationPrimitive_hasDerivAt (bases : ι → PrimeBase) (t : ℝ) :
    HasDerivAt (configurationPrimitive bases) (primeConfiguration bases t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact primePositionPrimitive_hasDerivAt (bases i) t

variable [Fintype ι] [DecidableEq ι]

/-- The derivative contribution from one prime coordinate, with the others fixed.
This is an implementation-level differential operator, not a claimed RH formula. -/
noncomputable def baseRate (observable : (ι → ℂ) → ℝ)
    (bases : ι → PrimeBase) (i : ι) (t : ℝ) : ℝ :=
  fderiv ℝ observable (primeConfiguration bases t)
    (Pi.single i (primeVelocity bases t i))

/-- The rate along the one physical time is the sum of the prime-coordinate rates. -/
theorem shared_time_chain_rule (observable : (ι → ℂ) → ℝ)
    (bases : ι → PrimeBase) (t : ℝ)
    (h : DifferentiableAt ℝ observable (primeConfiguration bases t)) :
    HasDerivAt (fun t => observable (primeConfiguration bases t))
      (∑ i, baseRate observable bases i t) t := by
  have hsum : (∑ i, Pi.single i (primeVelocity bases t i)) = primeVelocity bases t := by
    ext i
    simp
  have hvalue : (∑ i, baseRate observable bases i t) =
      fderiv ℝ observable (primeConfiguration bases t) (primeVelocity bases t) := by
    unfold baseRate
    rw [← map_sum, hsum]
  rw [hvalue]
  exact h.hasFDerivAt.comp_hasDerivAt t (configuration_hasDerivAt bases t)

omit [Fintype ι] [DecidableEq ι] in
/-- Origin composition is a condition on two prime coordinates of this same state. -/
theorem composition_in_configuration (bases : ι → PrimeBase) (i j : ι) (t : ℝ) :
    (FTNExpressions.Composition.mk ((bases i) ^ (t·τ)) ((bases j) ^ (t·τ))) ↔
      primeConfiguration bases t i = 1 ∧ primeConfiguration bases t j = 1 := by
  rw [composition_is_origin_meeting]
  rfl

end FTNExpressions

#print axioms FTNExpressions.configuration_from_epsilon
#print axioms FTNExpressions.configuration_hasDerivAt
#print axioms FTNExpressions.shared_time_chain_rule
#print axioms FTNExpressions.composition_in_configuration

#print axioms FTNExpressions.all_prime_coordinates_hasDerivAt
#print axioms FTNExpressions.primePositionPrimitive_hasDerivAt
#print axioms FTNExpressions.integral_prime_position
#print axioms FTNExpressions.configurationPrimitive_hasDerivAt

#print axioms FTNExpressions.integral_prime_position_eq_zero_iff
#print axioms FTNExpressions.composition_iff_integrals_cancel
#print axioms FTNExpressions.prime_distance_le_epsilon_distance
