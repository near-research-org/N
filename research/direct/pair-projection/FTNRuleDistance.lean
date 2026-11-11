import FTNConfirmedSyntax
import PairProjection

/-!
The unchanged Isomorphism accumulation, expressed with the confirmed epsilon
coefficients. The recursion is the existing rule's update, not a definition
by a pair count or a projection. Correspondence with those quantities is proved.
This does not introduce a native ordering convention or prove the RH bound.
-/

namespace FTNNative

open Classical in
/-- The local origin tests in the rule, using correctly normalized components. -/
theorem rule_arrow_from_components (p : PrimeBase) (n : ℕ) :
    N.arrow p.val n =
      if ((ε ^ ((n : ℝ) * τ)).atPrime p).atOrigin then
        if ((ε ^ (((n : ℝ) / (p.val : ℝ)) * τ)).atPrime p).atOrigin
          then 0 else -1
      else 1 := by
  simp only [Expression.atOrigin, component_position]
  rfl

/-- One existing rule update, retaining its signed amount in epsilon units. -/
noncomputable def ruleStep (e : Expression) (n : ℕ) : Expression :=
  ε ^ ((e.epsilonAmount + (N.spin n : ℝ)) * τ)

/-- Start at zero and perform the actual signed accumulation of the rule. -/
noncomputable def ruleDistance : ℕ → Expression
  | 0 => ε ^ ((0 : ℝ) * τ)
  | n + 1 => ruleStep (ruleDistance n) (n + 1)

theorem ruleStep_amount (e : Expression) (n : ℕ) :
    (ruleStep e n).epsilonAmount = e.epsilonAmount + (N.spin n : ℝ) :=
  epsilon_amount _

private theorem walk_step (n : ℕ) : N.walk (n + 1) = N.walk n + N.spin (n + 1) := by
  unfold N.walk
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem ruleDistance_eq_walk (n : ℕ) :
    (ruleDistance n).epsilonAmount = (N.walk n : ℝ) := by
  induction n with
  | zero => simp [ruleDistance, epsilon_amount, N.walk]
  | succ n ih =>
    rw [ruleDistance, ruleStep_amount, ih, walk_step, Int.cast_add]

abbrev RuleEntry := ℕ × Quaternion ℝ × Quaternion ℝ × ℂ

/-- A direct induction on the original rule, with no conservation assumption. -/
theorem isomorphism_last_force {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List RuleEntry} (h : N.Isomorphism χ history) :
    (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1 =
      ((N.walk history.length : ℤ) : Quaternion ℝ) := by
  induction h with
  | bigbang => simp [N.walk]
  | @next history h ih =>
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getD_append_right _ _ _ _ (le_refl _)]
    simpa [walk_step] using congrArg
      (fun x : Quaternion ℝ => x + ((N.spin (history.length + 1) : ℤ) : Quaternion ℝ)) ih

/-- The coefficient represents the force actually stored by Isomorphism. -/
theorem ruleDistance_eq_isomorphism {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List RuleEntry} (h : N.Isomorphism χ history) :
    (ruleDistance history.length).epsilonAmount =
      (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1.re := by
  rw [isomorphism_last_force h, ruleDistance_eq_walk]
  simp

theorem ruleDistance_square_eq_pairProjection (n : ℕ) :
    (ruleDistance n).epsilonAmount ^ 2 = N.pairProjection n := by
  rw [ruleDistance_eq_walk, N.pairProjection_eq]

/-- Exactly the existing RH condition, read on the rule-generated coefficient. -/
theorem RH_of_ruleDistance_bound
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (ruleDistance n).epsilonAmount ^ 2 ≤ C * (n : ℝ) ^ (1 + δ)) :
    RiemannHypothesis := by
  apply N.RH_of_pairProjectionLaw
  simpa only [N.PairProjectionLaw, ruleDistance_square_eq_pairProjection] using h

end FTNNative

#print axioms FTNNative.rule_arrow_from_components
#print axioms FTNNative.ruleDistance_eq_isomorphism
#print axioms FTNNative.ruleDistance_square_eq_pairProjection
#print axioms FTNNative.RH_of_ruleDistance_bound
