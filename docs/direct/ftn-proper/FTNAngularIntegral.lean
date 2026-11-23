import FTNBaseCalculus

/-!
# Angular-distance integration of native FTN expressions

The integral is computed from angular speed and normalized by the ε turn.
This module keeps an explicit calculation on an individual Expression and provides
coordinateAngularIntegrals for a compound trajectory. FTNBaseIntegral gives
explicit helpers for applying this unary operation coordinate by coordinate.
The user writes distance directly in the coefficient of an epsilon expression.
No custom integral notation or typeclass is installed here. These calculations
are implementation details, not an additional operation in the user's syntax.
-/

namespace FTNExpressions

noncomputable def Expression.angularIntegral (e : Expression) : Expression :=
  ε ^ ((N.integral (fun t =>
    ‖deriv (fun t : ℝ => (e.base ^ (t · τ)).position) t‖) e.coefficient / N.τ) · τ)

/-- The angular-speed integral gives exactly the ε-normalized distance. -/
theorem Expression.angularIntegral_eq_distance (e : Expression)
    (ht : 0 ≤ e.coefficient) : e.angularIntegral = e.distance := by
  unfold Expression.angularIntegral
  rw [distance_is_speed_integral e ht]
  have hτ : N.τ ≠ 0 := by unfold N.τ; positivity
  rw [mul_div_cancel_right₀ _ hτ]
  rfl

/-- Integrating distance on the joint trajectory retains both coordinates. -/
noncomputable def Composition.coordinateAngularIntegrals (c : Composition) : Composition :=
  ⟨c.left.angularIntegral, c.right.angularIntegral⟩

theorem Composition.coordinateAngularIntegrals_eq_distance (c : Composition)
    (hl : 0 ≤ c.left.coefficient) (hr : 0 ≤ c.right.coefficient) :
    c.coordinateAngularIntegrals = c.distance := by
  change Composition.mk c.left.angularIntegral c.right.angularIntegral =
    Composition.mk c.left.distance c.right.distance
  rw [Expression.angularIntegral_eq_distance _ hl,
    Expression.angularIntegral_eq_distance _ hr]

/-- The integrated joint expression retains the same origin-meeting condition. -/
theorem Composition.coordinateAngularIntegrals_origin (c : Composition)
    (hl : 0 ≤ c.left.coefficient) (hr : 0 ≤ c.right.coefficient) :
    c.coordinateAngularIntegrals.atOrigin ↔ c.atOrigin := by
  rw [Composition.coordinateAngularIntegrals_eq_distance c hl hr]
  exact Composition.distance_origin c

/-- The two-base distance integral, computed rather than postulated. -/
theorem coordinateAngularIntegrals_primes (p q : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    ((FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))).coordinateAngularIntegrals =
      (FTNExpressions.Composition.mk (ε ^ ((t / p.val) · τ)) (ε ^ ((t / q.val) · τ))) := by
  rw [Composition.coordinateAngularIntegrals_eq_distance _ ht ht]
  exact composition_distance p q t

/-- The unit/time integral has coefficient t, with base ε. -/
theorem angularIntegral_epsilon {t : ℝ} (ht : 0 ≤ t) :
    (ε ^ (t · τ)).angularIntegral = ε ^ (t · τ) := by
  rw [Expression.angularIntegral_eq_distance _ ht, epsilon_distance]

/-- Selecting a prime from the full ε family and integrating agrees with
normalizing that same coordinate of the integrated ε expression. -/
theorem angularIntegral_epsilon_coordinate (p : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    ((ε ^ (t · τ)).angularIntegral.atPrime p).distance =
      ((ε ^ (t · τ)).atPrime p).angularIntegral := by
  rw [angularIntegral_epsilon ht, epsilon_contains_prime,
    Expression.angularIntegral_eq_distance _ ht]

/-- Legacy calculation name: epsilon distance is already in its coefficient. -/
theorem native_integral_epsilon {t : ℝ} (ht : 0 ≤ t) :
    (ε ^ (t · τ)).angularIntegral = ε ^ (t · τ) := angularIntegral_epsilon ht

end FTNExpressions

#print axioms FTNExpressions.Expression.angularIntegral_eq_distance
#print axioms FTNExpressions.Composition.coordinateAngularIntegrals_eq_distance
#print axioms FTNExpressions.Composition.coordinateAngularIntegrals_origin
#print axioms FTNExpressions.coordinateAngularIntegrals_primes
#print axioms FTNExpressions.angularIntegral_epsilon
#print axioms FTNExpressions.angularIntegral_epsilon_coordinate

#print axioms FTNExpressions.native_integral_epsilon
