import FTNContinuousRule

/-!
Compatibility of the existing rule's next update with the confirmed base
isomorphisms. The integral construction can be enlarged at each next step;
no completed infinite family is required. These results establish update
compatibility, not the unproved RH constraint or adoption of the auxiliary
phase-averaging construction as a new FTN law.
-/

namespace FTNNative

/-- The existing increment, expressed in the selected base's turn units.
This is an internal implementation name, not an added surface operation. -/
noncomputable def stepInBase (b : Base) (e : Expression) (n : ℕ) : Expression :=
  ⟨b, (e.inBase b).turns + (N.spin n : ℝ) / (b.period : ℝ)⟩

theorem inBase_eq_of_distanceEq {e f : Expression} (h : DistanceEq e f) (b : Base) :
    e.inBase b = f.inBase b := by
  change (⟨b, e.epsilonAmount / (b.period : ℝ)⟩ : Expression) =
    ⟨b, f.epsilonAmount / (b.period : ℝ)⟩
  rw [show e.epsilonAmount = f.epsilonAmount from h]

/-- Update then convert, or convert then apply the same increment: identical. -/
theorem stepInBase_eq (b : Base) (e : Expression) (n : ℕ) :
    stepInBase b e n = (ruleStep e n).inBase b := by
  change (⟨b, e.epsilonAmount / (b.period : ℝ) +
    (N.spin n : ℝ) / (b.period : ℝ)⟩ : Expression) =
    ⟨b, (ruleStep e n).epsilonAmount / (b.period : ℝ)⟩
  rw [ruleStep_amount, add_div]

/-- The next base change also preserves the represented update. -/
theorem stepInBase_next (b c : Base) (e : Expression) (n : ℕ) :
    (stepInBase b e n).inBase c = stepInBase c e n := by
  rw [stepInBase_eq, stepInBase_eq, Expression.inBase_next]

/-- The finite view grows from n to n+1; its endpoint follows the original
rule exactly. This is a next-step statement, not a limit assertion. -/
theorem integrated_next_step (n : ℕ) :
    DistanceEq (integratedPhaseDistance (n + 1) (n + 1))
      (ruleStep (integratedPhaseDistance n n) (n + 1)) := by
  have hnext := integratedPhaseDistance_matches_rule (n + 1) (n + 1) (le_refl _)
  have hprev := integratedPhaseDistance_matches_rule n n (le_refl _)
  change (integratedPhaseDistance (n + 1) (n + 1)).epsilonAmount = _
  rw [show (integratedPhaseDistance (n + 1) (n + 1)).epsilonAmount =
      (ruleDistance (n + 1)).epsilonAmount from by
        simpa only [DistanceEq, Nat.cast_add, Nat.cast_one] using hnext]
  rw [ruleDistance, ruleStep_amount, ruleStep_amount]
  rw [show (integratedPhaseDistance n n).epsilonAmount =
      (ruleDistance n).epsilonAmount from hprev]

/-- The same next-step statement holds in any chosen prime/epsilon base. -/
theorem integrated_next_step_inBase (n : ℕ) (b : Base) :
    (integratedPhaseDistance (n + 1) (n + 1)).inBase b =
      stepInBase b (integratedPhaseDistance n n) (n + 1) := by
  rw [stepInBase_eq]
  exact inBase_eq_of_distanceEq (integrated_next_step n) b

/-- The represented endpoint is the force in an actual Isomorphism history. -/
theorem integrated_history_amount {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List RuleEntry} (h : N.Isomorphism χ history) (b : Base) :
    ((integratedPhaseDistance history.length history.length).inBase b).epsilonAmount =
      (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1.re := by
  have hb := (integratedPhaseDistance history.length history.length).inBase_preserves_distance b
  have hi := integratedPhaseDistance_matches_rule history.length history.length (le_refl _)
  exact hb.symm.trans (hi.trans (ruleDistance_eq_isomorphism h))

end FTNNative

#print axioms FTNNative.stepInBase_eq
#print axioms FTNNative.stepInBase_next
#print axioms FTNNative.integrated_next_step
#print axioms FTNNative.integrated_next_step_inBase
#print axioms FTNNative.integrated_history_amount
