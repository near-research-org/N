import FTNSelectedIntegral

/-! Exact finite-step balance of the existing narrowed integral.
No comparison scope, new dynamics, or RH claim is introduced.
The entering/leaving sets retain ordered-pair multiplicities and the
original return-rule contribution. This is an accounting identity;
a cancellation mechanism remains to be derived.
-/
namespace FTNNative
open scoped FTNSurfaceSyntax

noncomputable def enteringAmount (K t L u : ℕ) : Expression :=
  accumulateReturns ((longOriginPairs L u) \ (longOriginPairs K t)).toList

noncomputable def leavingAmount (K t L u : ℕ) : Expression :=
  enteringAmount L u K t

theorem remainingDistance_next_balance (K t L u : ℕ) :
    DistanceEq
      (ε^(((remainingDistance L u).epsilonAmount -
        (remainingDistance K t).epsilonAmount)·τ))
      (ε^(((enteringAmount K t L u).epsilonAmount -
        (leavingAmount K t L u).epsilonAmount)·τ)) := by
  classical
  unfold DistanceEq
  simp only [epsilon_amount, enteringAmount, leavingAmount,
    remainingDistance, accumulateReturns_amount, Finset.sum_map_toList]
  exact (Finset.sum_sdiff_sub_sum_sdiff
    (s₁ := longOriginPairs K t) (s₂ := longOriginPairs L u)
    (f := fun pair => (N.spin (unmatchedReturnPeriod pair.1 pair.2) : ℝ))).symm

/-- Applies to the exact zero-to-endpoint integral, not a replacement pair model.
Successor endpoints guarantee the positive-endpoint hypotheses internally. -/
theorem remainingAccumulation_next_balance (K t L u : ℕ) :
    DistanceEq
      (ε^(((remainingAccumulation L (u+1)).epsilonAmount -
        (remainingAccumulation K (t+1)).epsilonAmount)·τ))
      (ε^(((enteringAmount K (t+1) L (u+1)).epsilonAmount -
        (leavingAmount K (t+1) L (u+1)).epsilonAmount)·τ)) := by
  have h₀ := remainingAccumulation_exact K (t+1) (by omega)
  have h₁ := remainingAccumulation_exact L (u+1) (by omega)
  unfold DistanceEq at h₀ h₁ ⊢
  simp only [epsilon_amount]
  rw [h₀, h₁]
  simpa only [DistanceEq, epsilon_amount] using
    remainingDistance_next_balance K (t+1) L (u+1)

end FTNNative
#print axioms FTNNative.remainingDistance_next_balance
#print axioms FTNNative.remainingAccumulation_next_balance
