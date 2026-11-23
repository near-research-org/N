import FTNContinuousProjection
import FTNRuleDistance
import FTNSurfaceSyntax
import FTNRemainingDistance

/-!
Coordinate audit of the original SpinProjection theorem. The epsilon expression
below copies a direction on the unit circle. It is NOT distance normalization:
copying a direction need not preserve the amount travelled. No time integral,
new evolution law, or adopted native projection operator is introduced.
-/
namespace FTNNative
open scoped FTNSurfaceSyntax

/-- Copy the direction at a fraction of a cycle into epsilon coordinates.
This is a position equality, deliberately not DistanceEq. -/
theorem epsilon_fraction_position (n : ℕ) (a : ℝ) :
    (ε^((a / (n : ℝ))·τ)).position = N.ball n a := by
  unfold Expression.position
  rw [epsilon_amount]
  change N.ball 1 (a / (n : ℝ)) = N.ball n a
  unfold N.ball
  congr 1
  push_cast
  ring

/-- The original projection theorem in the confirmed coefficient convention.
The finite sum and originProjection are backend operations, not new user syntax. -/
theorem spin_eq_native_projections (n : ℕ) (hn : 1 ≤ n) :
    (N.spin n : ℝ) =
      ∑ a ∈ (Finset.range n).filter (fun a => a.Coprime n),
        (ε^(((a : ℝ) / (n : ℝ))·τ)).originProjection := by
  have h := congrArg Complex.re (N.Projection.spin_eq_sum_ball n hn)
  rw [Complex.re_sum] at h
  simpa only [Expression.originProjection, epsilon_fraction_position,
    Complex.intCast_re] using h

/-- Exact recovery of the rule's accumulated coefficient using the original
sampled projections; no continuous-time interpolation or correction is used. -/
theorem ruleDistance_eq_native_projections (t : ℕ) :
    (ruleDistance t).epsilonAmount =
      ∑ n ∈ Finset.Icc 1 t,
        ∑ a ∈ (Finset.range n).filter (fun a => a.Coprime n),
          (ε^(((a : ℝ) / (n : ℝ))·τ)).originProjection := by
  rw [ruleDistance_eq_walk]
  unfold N.walk
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  exact spin_eq_native_projections n (Finset.mem_Icc.mp hn).1

/-- Same coefficient as the force stored by the unchanged Isomorphism rule. -/
theorem isomorphism_force_eq_native_projections
    {q : ℕ} {χ : DirichletCharacter ℂ q} {history : List RuleEntry}
    (h : N.Isomorphism χ history) :
    (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1.re =
      ∑ n ∈ Finset.Icc 1 history.length,
        ∑ a ∈ (Finset.range n).filter (fun a => a.Coprime n),
          (ε^(((a : ℝ) / (n : ℝ))·τ)).originProjection := by
  rw [← ruleDistance_eq_isomorphism h]
  exact ruleDistance_eq_native_projections history.length

/-- The already-narrowed remainder has the original projection reading too.
The period, its sample selection, and pair multiplicity are preserved exactly.
This is a closed coordinate identity, not an additional open RH target. -/
theorem remainingDistance_eq_native_projections (K t : ℕ) :
    (remainingDistance K t).epsilonAmount =
      ∑ pair ∈ longOriginPairs K t,
        ∑ a ∈ (Finset.range (unmatchedReturnPeriod pair.1 pair.2)).filter
          (fun a => a.Coprime (unmatchedReturnPeriod pair.1 pair.2)),
          (ε^(((a : ℝ) / (unmatchedReturnPeriod pair.1 pair.2 : ℝ))·τ)).originProjection := by
  rw [remainingDistance_amount, originCoefficient_eq_sum]
  apply Finset.sum_congr rfl
  intro pair _
  rw [← unmatchedReturnPeriod_eq]
  apply spin_eq_native_projections
  rw [unmatchedReturnPeriod_eq]
  exact Nat.pos_of_ne_zero (N.exclusivePeriod_squarefree pair.1 pair.2).ne_zero

end FTNNative
#print axioms FTNNative.spin_eq_native_projections
#print axioms FTNNative.ruleDistance_eq_native_projections
#print axioms FTNNative.isomorphism_force_eq_native_projections

#print axioms FTNNative.remainingDistance_eq_native_projections
