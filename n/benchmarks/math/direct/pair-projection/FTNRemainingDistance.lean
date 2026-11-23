import FTNOriginCoefficient
import FTNDistanceEquality

/-!
Construct the remaining signed epsilon amount by successive additions of
the unchanged N return rule. It is not defined as the difference of counts.
The equality to the already-isolated remainder is proved below.

The optional comparison scope is the user's sole permitted Lean escape
hatch. It is not a new FTN order or an added theory assumption.
-/

namespace FTNLeanComparison
open FTNNative

scoped instance : LE Expression :=
  ⟨fun e f => e.epsilonAmount ≤ f.epsilonAmount⟩

open scoped FTNLeanComparison

theorem le_iff (e f : Expression) :
    e ≤ f ↔ e.epsilonAmount ≤ f.epsilonAmount := Iff.rfl

end FTNLeanComparison

namespace FTNNative
open scoped FTNSurfaceSyntax

/-- Add the existing return-rule contribution to the retained epsilon amount. -/
noncomputable def addReturn (e : Expression) (pair : Σ _ : ℕ, ℕ) : Expression :=
  ε^((e.epsilonAmount + (N.spin (unmatchedReturnPeriod pair.1 pair.2) : ℝ))·τ)

noncomputable def accumulateReturns : List (Σ _ : ℕ, ℕ) → Expression
  | [] => ε^(0·τ)
  | pair :: rest => addReturn (accumulateReturns rest) pair

theorem accumulateReturns_amount (pairs : List (Σ _ : ℕ, ℕ)) :
    (accumulateReturns pairs).epsilonAmount =
      (pairs.map fun pair => (N.spin (unmatchedReturnPeriod pair.1 pair.2) : ℝ)).sum := by
  induction pairs with
  | nil => simp [accumulateReturns, epsilon_amount]
  | cons pair rest ih =>
    simp only [accumulateReturns, addReturn, epsilon_amount, ih, List.map_cons, List.sum_cons]
    ring

/-- Only the return configurations left by the proved reductions are accumulated. -/
noncomputable def remainingDistance (K n : ℕ) : Expression :=
  accumulateReturns (longOriginPairs K n).toList

theorem remainingDistance_amount (K n : ℕ) :
    (remainingDistance K n).epsilonAmount = originCoefficient K n := by
  rw [remainingDistance, accumulateReturns_amount, Finset.sum_map_toList,
    originCoefficient_eq_sum]
  simp only [unmatchedReturnPeriod_eq]

theorem remainingDistance_eq_remainder (K n : ℕ) :
    (remainingDistance K n).epsilonAmount = N.largeCycleRemainder K n := by
  rw [remainingDistance_amount, originCoefficient_eq_remainder]

open scoped FTNDistanceEquality

/-- The coefficient in the final displayed epsilon expression is fixed by N. -/
theorem remainingDistance_written (K n : ℕ) :
    remainingDistance K n = ε^((originCoefficient K n)·τ) := by
  change (remainingDistance K n).epsilonAmount = _
  rw [remainingDistance_amount, epsilon_amount]

end FTNNative

#print axioms FTNNative.accumulateReturns_amount
#print axioms FTNNative.remainingDistance_amount
#print axioms FTNNative.remainingDistance_eq_remainder
#print axioms FTNNative.remainingDistance_written
