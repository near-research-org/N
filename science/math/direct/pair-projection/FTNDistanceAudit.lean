import FTNReturnStructure
import OriginIntegralSemantics

/-!
Scope: scalar accumulated distance, meaning an integral of nonnegative speed.
The existing RH quantity is not such a distance: it equals 1 at the first
epsilon return and 0 at the second. The statements below cover the actual
FTN primitive selector, as well as ordinary integrals of continuous velocities
in any normed space. They do not exclude signed or vector cancellation
integrals, and they do not claim that all FTN formulations are impossible.
-/

namespace N
open Set Filter MeasureTheory

/-- A primitive with nonnegative right derivative is nondecreasing. This uses
the actual `IsIntegral` contract rather than an assumed geometric norm. -/
theorem IsIntegral.monotone_of_nonnegative {F v : ℝ → ℝ} (hF : IsIntegral F v)
    (hv : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x) : MonotoneOn F (Ici 0) := by
  intro a ha b hb hab
  have hbound : -F b ≤ -F a := by
    apply image_le_of_deriv_right_le_deriv_boundary
      (f := fun x => -F x) (f' := fun x => -v x)
      (a := a) (b := b) (B := fun _ => -F a) (B' := fun _ => 0)
      hF.2.1.neg.continuousOn
    case hf' =>
      intro x hx
      exact hasDerivWithinAt_Ioi_iff_Ici.mp
        ((hF.2.2 x (ha.trans hx.1)).neg)
    case ha => exact le_rfl
    case hB => exact continuousOn_const
    case hB' =>
      intro x _
      exact (hasDerivAt_const x (-F a)).hasDerivWithinAt
    case bound =>
      intro x hx
      exact neg_nonpos.mpr (hv x (ha.trans hx.1))
    case a => exact ⟨hab, le_rfl⟩
  linarith

/-- This includes the selector's no-primitive branch, which is identically
zero. No existence or smoothness hypothesis is concealed. -/
theorem integral_monotone_of_nonnegative {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x) :
    MonotoneOn (integral v) (Ici 0) := by
  classical
  by_cases hex : ∃ F, IsIntegral F v
  case pos =>
    obtain ⟨F, hF⟩ := hex
    intro a ha b hb hab
    rw [integral_eq hF ha, integral_eq hF hb]
    exact hF.monotone_of_nonnegative hv ha hb hab
  case neg =>
    intro a _ b _ _
    simp [integral, hex]

/-- Multiplying by a nonnegative unit-normalization constant does not repair
the discrepancy. This includes division by the positive angular unit tau. -/
theorem normalized_nonnegative_integral_mismatch {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x) {c : ℝ} (hc : 0 ≤ c) :
    c * integral v 1 ≠ pairProjection 1 ∨
      c * integral v 2 ≠ pairProjection 2 := by
  apply monotone_quantity_mismatch (D := fun t : ℝ => c * integral v t)
  intro a ha b hb hab
  exact mul_le_mul_of_nonneg_left
    (integral_monotone_of_nonnegative hv ha hb hab) hc

/-- Any continuous velocity in any normed space gives a nondecreasing
accumulated length. Its mismatch is independent of which norm is selected. -/
theorem velocity_length_mismatch {E : Type*} [NormedAddCommGroup E]
    (v : ℝ → E) (hv : Continuous v) {c : ℝ} (hc : 0 ≤ c) :
    c * (∫ x in (0 : ℝ)..1, ‖v x‖) ≠ pairProjection 1 ∨
      c * (∫ x in (0 : ℝ)..2, ‖v x‖) ≠ pairProjection 2 := by
  apply monotone_quantity_mismatch
    (D := fun t : ℝ => c * (∫ x in (0 : ℝ)..t, ‖v x‖))
  intro a ha b hb hab
  apply mul_le_mul_of_nonneg_left _ hc
  exact intervalIntegral.integral_mono_interval (le_refl 0) ha hab
    (Filter.Eventually.of_forall (fun x => norm_nonneg (v x)))
    (hv.norm.intervalIntegrable 0 b)

end N

namespace FTNExpressions

/-- Base epsilon retains the entire prime family after integration. This is
an equality of functions on all prime bases, with no finite cutoff or common
period assumption. There is only the one shared coefficient t. -/
theorem epsilon_integral_contains_full_family {t : ℝ} (ht : 0 ≤ t) :
    (fun p : PrimeBase => ((ε ^ (t · τ)).angularIntegral).atPrime p) =
      (fun p : PrimeBase => p ^ (t · τ)) := by
  rw [native_integral_epsilon ht]
  rfl

/-- Every pair is present in the integrated epsilon family at the original t.
Composition remains origin-meeting, with both operands retained. -/
theorem epsilon_integral_contains_all_pairs {t : ℝ} (ht : 0 ≤ t) :
    (fun p q : PrimeBase =>
      ((FTNExpressions.Composition.mk ((ε ^ (t · τ)).angularIntegral) ((ε ^ (t · τ)).angularIntegral))).atPrimes p q) =
      (fun p q : PrimeBase => (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))) := by
  rw [native_integral_epsilon ht]
  rfl

/-- Retaining the full family does not identify the distance coefficient with
the cancellation quantity. At the second epsilon return they are 2 and 0. -/
theorem epsilon_distance_ne_pairProjection_two :
    ((ε ^ ((2 : ℝ) · τ)).angularIntegral).coefficient ≠ N.pairProjection 2 := by
  rw [native_integral_epsilon (by norm_num), epsilon_keeps_coefficient,
    N.pairProjection_two]
  norm_num

/-- One complete prime turn has angular distance one in epsilon units. -/
theorem complete_prime_turn_distance (p : PrimeBase) :
    (p ^ ((p.val : ℝ) · τ)).angularIntegral = ε ^ ((1 : ℝ) · τ) := by
  rw [native_integral_prime p (Nat.cast_nonneg p.val)]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [div_self hp]

/-- The position integral of that same complete turn cancels. These are
different operations, so this zero must not replace its angular distance. -/
theorem complete_prime_turn_position (p : PrimeBase) :
    (∫ t in (0 : ℝ)..(p.val : ℝ), (p ^ (t · τ)).position) = 0 := by
  apply (integral_prime_position_eq_zero_iff p p.val).mpr
  exact (prime_origin p p.val).mpr (dvd_refl _)

/-- The native angular integral respects epsilon normalization. The retained
coefficient, rather than just the instantaneous position, is normalized. -/
theorem native_integral_normalizes (e : Expression) (he : 0 ≤ e.coefficient) :
    (e).angularIntegral = (e.distance).angularIntegral := by
  change e.angularIntegral = e.distance.angularIntegral
  rw [Expression.angularIntegral_eq_distance e he]
  exact (angularIntegral_epsilon
    (div_nonneg he (Nat.cast_nonneg e.base.period))).symm

/-- Epsilon calibration and normalization determine the unary integral.
This does not select an integral on Composition or assert an RH bridge. -/
theorem normalized_integral_eq_native (I : Expression → Expression)
    (hε : ∀ t : ℝ, 0 ≤ t → I (ε ^ (t · τ)) = ε ^ (t · τ))
    (hn : ∀ e : Expression, 0 ≤ e.coefficient → I e = I e.distance)
    (e : Expression) (he : 0 ≤ e.coefficient) : I e = (e).angularIntegral := by
  change I e = e.angularIntegral
  rw [Expression.angularIntegral_eq_distance e he, hn e he]
  exact hε (e.coefficient / e.base.period)
    (div_nonneg he (Nat.cast_nonneg e.base.period))

/-- One complete turn does not become the zero-distance expression. These
expressions have the same instantaneous position but different coefficients. -/
theorem complete_prime_turn_distance_ne_zero (p : PrimeBase) :
    (p ^ ((p.val : ℝ) · τ)).angularIntegral ≠ ε ^ ((0 : ℝ) · τ) := by
  rw [complete_prime_turn_distance]
  exact Ne.symm epsilon_keeps_full_turn

/-- No epsilon-calibrated, normalization-invariant unary integral can also
erase a complete prime turn. This is the incompatibility between the two
uses of "integral" in the source explanation, not an impossibility claim
about FTN composition or about every possible signed integral. -/
theorem normalized_integral_cannot_cancel_complete_turn
    (I : Expression → Expression)
    (hε : ∀ t : ℝ, 0 ≤ t → I (ε ^ (t · τ)) = ε ^ (t · τ))
    (hn : ∀ e : Expression, 0 ≤ e.coefficient → I e = I e.distance)
    (p : PrimeBase) : I (p ^ ((p.val : ℝ) · τ)) ≠ ε ^ ((0 : ℝ) · τ) := by
  rw [normalized_integral_eq_native I hε hn _ (Nat.cast_nonneg p.val)]
  exact complete_prime_turn_distance_ne_zero p

/-- The result of a position integral alone cannot be converted to the
native angular integral: both zero elapsed time and a complete prime turn
have position integral zero, but their retained angular distances differ. -/
theorem no_native_integral_from_position_integral (p : PrimeBase) :
    ¬ ∃ convert : ℂ → Expression, ∀ t : ℝ, 0 ≤ t →
      convert (∫ x in (0 : ℝ)..t, (p ^ (x · τ)).position) =
        (p ^ (t · τ)).angularIntegral := by
  rintro ⟨convert, h⟩
  have hzero := h 0 (by norm_num)
  have hturn := h p.val (Nat.cast_nonneg p.val)
  rw [intervalIntegral.integral_same, native_integral_prime p (by norm_num),
    zero_div] at hzero
  rw [complete_prime_turn_position, complete_prime_turn_distance] at hturn
  exact epsilon_keeps_full_turn (hzero.symm.trans hturn)

/-- The normalized joint return distance already differs from the RH
quantity at the second epsilon return, for every pair of prime bases. -/
theorem jointCycle_distance_ne_pairProjection_two (p q : PrimeBase) :
    ((jointCycle p q 2).angularIntegral).coefficient ≠ N.pairProjection 2 := by
  rw [jointCycle_native_integral p q (by norm_num), N.pairProjection_two]
  change (2 : ℝ) / Nat.lcm p.val q.val ≠ 0
  exact ne_of_gt (div_pos (by norm_num) (by
    exact_mod_cast Nat.lcm_pos p.property.pos q.property.pos))

end FTNExpressions

#print axioms N.IsIntegral.monotone_of_nonnegative
#print axioms N.integral_monotone_of_nonnegative
#print axioms N.normalized_nonnegative_integral_mismatch
#print axioms N.velocity_length_mismatch
#print axioms FTNExpressions.epsilon_integral_contains_full_family
#print axioms FTNExpressions.epsilon_integral_contains_all_pairs
#print axioms FTNExpressions.epsilon_distance_ne_pairProjection_two
#print axioms FTNExpressions.complete_prime_turn_distance
#print axioms FTNExpressions.complete_prime_turn_position
#print axioms FTNExpressions.native_integral_normalizes
#print axioms FTNExpressions.normalized_integral_eq_native
#print axioms FTNExpressions.complete_prime_turn_distance_ne_zero
#print axioms FTNExpressions.normalized_integral_cannot_cancel_complete_turn
#print axioms FTNExpressions.no_native_integral_from_position_integral
#print axioms FTNExpressions.jointCycle_distance_ne_pairProjection_two
