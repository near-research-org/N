import FTNProjectionCoordinates
import FTNDistanceEquality

/-! Verified first links in the saved chain. The theorem names and Lean
predicates are backend scaffolding, not additional FTN notation. -/
namespace FTNNative
open scoped FTNSurfaceSyntax

/-- No completed turn in the first test gives the rule's positive reading. -/
theorem rule_reading_positive (p : PrimeBase) (n : ℕ)
    (h : ¬ ((ε^((n : ℝ)·τ)).atPrime p).atOrigin) :
    N.arrow p.val n = 1 := by
  rw [rule_arrow_from_components]
  simp [h]

/-- Completed first test, incomplete second test: negative reading. -/
theorem rule_reading_negative (p : PrimeBase) (n : ℕ)
    (h : ((ε^((n : ℝ)·τ)).atPrime p).atOrigin)
    (hsecond : ¬ ((ε^(((n : ℝ) / p.val)·τ)).atPrime p).atOrigin) :
    N.arrow p.val n = -1 := by
  rw [rule_arrow_from_components]
  simp [h, hsecond]

/-- Both specified tests complete: zero reading. -/
theorem rule_reading_zero (p : PrimeBase) (n : ℕ)
    (h : ((ε^((n : ℝ)·τ)).atPrime p).atOrigin)
    (hsecond : ((ε^(((n : ℝ) / p.val)·τ)).atPrime p).atOrigin) :
    N.arrow p.val n = 0 := by
  rw [rule_arrow_from_components]
  simp [h, hsecond]

/-- Concrete values of the original local rule; no surrogate detector. -/
theorem spin_two_readings :
    N.arrow 2 1 = 1 ∧ N.arrow 2 2 = -1 ∧ N.arrow 2 4 = 0 := by
  have h1 := N.arrow_eq_localArrow (by decide : 0 < 2) 1
  have h2 := N.arrow_eq_localArrow (by decide : 0 < 2) 2
  have h4 := N.arrow_eq_localArrow (by decide : 0 < 2) 4
  norm_num [N.localArrow] at h1 h2 h4 ⊢
  exact ⟨h1, h2, h4⟩

/-- These readings are not the positive turn-distance itself. -/
example : (2^τ).atOrigin := prime_full_turn_at_origin _
example : ¬ (2^((1/2)·τ)).atOrigin := FTNSurfaceChecks.literal_half_turn
example : (2^(2·τ)).atOrigin :=
  (origin_iff_whole_turns _).mpr ⟨2, rfl⟩

/-- First two rule contributions cancel in the actual accumulated coefficient. -/
theorem first_two_accumulation :
    DistanceEq (ruleDistance 1) (ε^τ) ∧
    DistanceEq (ruleDistance 2) (ε^(0·τ)) := by
  have hs1 : N.spin 1 = 1 := by rw [N.spin_eq_moebius 1 (by omega)]; simp
  have hs2 : N.spin 2 = -1 := by
    rw [N.spin_eq_moebius 2 (by omega), ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hε : (ε^τ).epsilonAmount = 1 := by
    simp [Expression.epsilonAmount, ε, Base.period, HPow.hPow]
  constructor
  · unfold DistanceEq
    rw [ruleDistance_eq_walk, hε]
    norm_num [N.walk, hs1]
  · unfold DistanceEq
    rw [ruleDistance_eq_walk, epsilon_amount]
    norm_num [N.walk, hset, hs1, hs2]

end FTNNative
#print axioms FTNNative.rule_reading_positive
#print axioms FTNNative.rule_reading_negative
#print axioms FTNNative.rule_reading_zero
#print axioms FTNNative.spin_two_readings
#print axioms FTNNative.first_two_accumulation
#print axioms FTNNative.remainingDistance_eq_native_projections
