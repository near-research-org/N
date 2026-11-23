import FTNRuleDistance
import FTNSurfaceSyntax
import SharedTimeIntegral

/-!
The existing auxiliary accumulation in actual prime turn coordinates.
The conversion uses the confirmed normalization: a turns of p means epsilon
amount p*a. It does not reinterpret a and b as independent physical clocks.

The interval-held extension N.force is explicitly the existing auxiliary
construction. This file does not identify it with a uniquely determined
continuous FTN integral. Its endpoint correspondence with N is proved.
Right derivatives are used because N.force need not be differentiable at
integer epsilon amounts. No new surface derivative symbol is introduced.
-/

namespace FTNNative
open Set
open scoped FTNSurfaceSyntax

noncomputable def ruleTurnPair (p q : PrimeBase) (a b : ℝ) : Expression :=
  ε^((N.force (p^(a·τ)).epsilonAmount * N.force (q^(b·τ)).epsilonAmount)·τ)

theorem ruleTurnPair_amount (p q : PrimeBase) (a b : ℝ) :
    (ruleTurnPair p q a b).epsilonAmount =
      N.force ((p.val : ℝ)*a) * N.force ((q.val : ℝ)*b) := by
  simp only [ruleTurnPair, epsilon_amount, prime_amount]

/-- Exact connection to the old auxiliary double integral; no new source is chosen. -/
theorem ruleTurnPair_eq_existing (p q : PrimeBase) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ruleTurnPair p q a b).epsilonAmount =
      N.integral₂ (fun x y => N.spinAt x * N.spinAt y)
        ((p.val : ℝ)*a) ((q.val : ℝ)*b) := by
  rw [ruleTurnPair_amount, N.integral₂_spin (mul_nonneg (Nat.cast_nonneg _) ha)
    (mul_nonneg (Nat.cast_nonneg _) hb)]

/-- At a shared return the coefficient is exactly the RH quantity, for any p,q. -/
theorem ruleTurnPair_at_return (p q : PrimeBase) (n : ℕ) :
    (ruleTurnPair p q ((n : ℝ)/p) ((n : ℝ)/q)).epsilonAmount = N.pairProjection n := by
  rw [ruleTurnPair_amount]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  rw [mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hq, N.force_nat, N.pairProjection_eq]
  ring

/-- Backend comparison only: the new coordinates leave the RH condition unchanged. -/
theorem ruleTurnPair_bound_iff (p q : PrimeBase) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (ruleTurnPair p q ((n : ℝ)/p) ((n : ℝ)/q)).epsilonAmount ≤
        C * (n : ℝ) ^ (1 + δ)) ↔ N.PairProjectionLaw := by
  simp only [ruleTurnPair_at_return, N.PairProjectionLaw]

/-- Endpoint meaning is fixed by N itself, not by a choice of interpolation. -/
theorem ruleTurnPair_at_isomorphism (p q : PrimeBase) {m : ℕ}
    {χ : DirichletCharacter ℂ m} {history : List RuleEntry}
    (h : N.Isomorphism χ history) :
    (ruleTurnPair p q ((history.length : ℝ)/p)
      ((history.length : ℝ)/q)).epsilonAmount =
      (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1.re ^ 2 := by
  rw [ruleTurnPair_at_return, ← ruleDistance_square_eq_pairProjection,
    ruleDistance_eq_isomorphism h]

private theorem force_in_turns_right (p : PrimeBase) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (fun a : ℝ => N.force ((p.val : ℝ)*a))
      (N.spinAt ((p.val : ℝ)*a) * (p.val : ℝ)) (Ioi a) a := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hlinear : HasDerivWithinAt (fun a : ℝ => (p.val : ℝ)*a) (p.val : ℝ) (Ioi a) a := by
    simpa using ((hasDerivAt_id a).const_mul (p.val : ℝ)).hasDerivWithinAt
  exact (N.hasDeriv_force (mul_nonneg hp.le ha)).comp a hlinear
    (fun _ hx => mul_lt_mul_of_pos_left hx hp)

theorem ruleTurnPair_first_right (p q : PrimeBase) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    N.partial₁ (fun a b => (ruleTurnPair p q a b).epsilonAmount) a b =
      (N.spinAt ((p.val : ℝ)*a) * (p.val : ℝ)) * N.force ((q.val : ℝ)*b) := by
  unfold N.partial₁
  simp only [ruleTurnPair_amount]
  exact N.derivative_eq ((force_in_turns_right p ha).mul_const _)

/-- The actual mixed right-derivative equation, now in prime turn coordinates.
The p*q factor comes from converting those coordinates to epsilon units. -/
theorem ruleTurnPair_mixed_right (p q : PrimeBase) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    N.partial₂ (fun a b =>
      N.partial₁ (fun a b => (ruleTurnPair p q a b).epsilonAmount) a b) a b =
      (p.val : ℝ) * (q.val : ℝ) * N.spinAt ((p.val : ℝ)*a) *
        N.spinAt ((q.val : ℝ)*b) := by
  unfold N.partial₂
  simp only [ruleTurnPair_first_right p q ha]
  have h := N.derivative_eq ((force_in_turns_right q hb).const_mul
    (N.spinAt ((p.val : ℝ)*a) * (p.val : ℝ)))
  rw [h]
  ring

end FTNNative

#print axioms FTNNative.ruleTurnPair_eq_existing
#print axioms FTNNative.ruleTurnPair_at_return
#print axioms FTNNative.ruleTurnPair_bound_iff
#print axioms FTNNative.ruleTurnPair_at_isomorphism
#print axioms FTNNative.ruleTurnPair_first_right
#print axioms FTNNative.ruleTurnPair_mixed_right
