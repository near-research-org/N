import MultiCalculus
import PairProjection

/-!
The existing RH left-hand side as a continuous-time integral on one time axis.
`spinAt` is the repository's derived reading function; it is not an individual
continuous prime spin. This module does not identify those distinct objects.
-/
namespace N

/-- The chosen primitive satisfies the integral specification when one exists. -/
theorem isIntegral_integral {f : ℝ → ℝ} (h : ∃ F, IsIntegral F f) :
    IsIntegral (integral f) f := by
  have heq : integral f = Classical.choose h := by
    funext t
    unfold N.integral
    simp only [dite_eq_left h]
  rw [heq]
  exact Classical.choose_spec h

/-- The product rule for two accumulated quantities on the same time axis. -/
theorem IsIntegral.mul_shared {F G f g : ℝ → ℝ}
    (hF : IsIntegral F f) (hG : IsIntegral G g) :
    IsIntegral (fun t => F t * G t) (fun t => f t * G t + F t * g t) := by
  refine ⟨by simp [hF.1], hF.2.1.mul hG.2.1, ?_⟩
  intro t ht
  exact (hF.2.2 t ht).mul (hG.2.2 t ht)

/-- A single-time integral gives the product of the accumulated quantities.
The cumulative factors cannot be dropped from the integrand. -/
theorem integral_shared_product {F G f g : ℝ → ℝ}
    (hF : IsIntegral F f) (hG : IsIntegral G g) {t : ℝ} (ht : 0 ≤ t) :
    integral (fun x => f x * G x + F x * g x) t = F t * G t :=
  integral_eq (hF.mul_shared hG) ht

/-- The existing accumulated FTN reading satisfies its defining integral rule. -/
theorem isIntegral_force : IsIntegral force spinAt :=
  isIntegral_integral ⟨_, isIntegral_spinAt⟩

/-- The existing squared force is exactly a single continuous-time integral. -/
theorem integral_force_product {t : ℝ} (ht : 0 ≤ t) :
    integral (fun x => 2 * force x * spinAt x) t = force t ^ 2 := by
  have h := integral_shared_product isIntegral_force isIntegral_force ht
  have heq : (fun x => spinAt x * force x + force x * spinAt x) =
      (fun x => 2 * force x * spinAt x) := by funext x; ring
  rw [heq] at h
  simpa only [pow_two] using h

/-- Exact equality to the original projection aggregate at its specified arguments. -/
theorem pairProjection_eq_shared_integral (t : ℕ) :
    pairProjection t = integral (fun x => 2 * force x * spinAt x) t := by
  rw [integral_force_product (Nat.cast_nonneg t), pairProjection_eq, force_nat]

/-- The old auxiliary two-time integral and this one-time integral coincide on its diagonal. -/
theorem integral_diagonal_eq_shared {t : ℝ} (ht : 0 ≤ t) :
    integral₂ (fun a b => spinAt a * spinAt b) t t =
      integral (fun x => 2 * force x * spinAt x) t := by
  rw [integral₂_spin ht ht, integral_force_product ht, pow_two]

/-- The same one-time integral written with FTN's derivative operation. -/
theorem integral_force_derivative {t : ℝ} (ht : 0 ≤ t) :
    integral (fun x => 2 * force x * derivative force x) t = force t ^ 2 := by
  apply integral_eq (F := fun x => force x ^ 2) _ ht
  refine ⟨by simp [isIntegral_force.1], isIntegral_force.2.1.pow 2, ?_⟩
  intro x hx
  dsimp only
  rw [derivative_force hx]
  convert (isIntegral_force.2.2 x hx).pow 2 using 1
  ring

theorem pairProjection_eq_derivative_integral (t : ℕ) :
    pairProjection t = integral (fun x => 2 * force x * derivative force x) t := by
  rw [integral_force_derivative (Nat.cast_nonneg t), pairProjection_eq, force_nat]

end N
#print axioms N.integral_shared_product
#print axioms N.pairProjection_eq_shared_integral
#print axioms N.integral_diagonal_eq_shared

#print axioms N.pairProjection_eq_derivative_integral
