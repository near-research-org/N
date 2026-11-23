import FTNContinuousPair

/-! Check the proposed unweighted aggregation before using it in the RH chain.
This file diagnoses that proposal; it does not declare it to be an FTN law. -/
namespace FTNNative
open scoped FTNSurfaceSyntax

theorem continuousPairAmount_symmetric (p q : PrimeBase) (t : ℝ) :
    continuousPairAmount p q t = continuousPairAmount q p t := by
  unfold continuousPairAmount
  congr 2
  apply intervalIntegral.integral_congr
  intro u _
  simp only [epsilon_projection]
  have h : N.τ * (u / (q.val : ℝ) - u / (p.val : ℝ)) =
      -(N.τ * (u / (p.val : ℝ) - u / (q.val : ℝ))) := by ring
  rw [h, Real.cos_neg]

/-- Fixed finite family {2,3}, all ordered pairs, unit weights. The two
self-pairs must be included when comparing with the original full pair sum. -/
noncomputable def unweightedTwoThree (t : ℝ) : Expression :=
  ε^(((continuousPairAmount ⟨2, Nat.prime_two⟩ ⟨2, Nat.prime_two⟩ t).epsilonAmount +
    (continuousPairAmount ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ t).epsilonAmount +
    (continuousPairAmount ⟨3, Nat.prime_three⟩ ⟨2, Nat.prime_two⟩ t).epsilonAmount +
    (continuousPairAmount ⟨3, Nat.prime_three⟩ ⟨3, Nat.prime_three⟩ t).epsilonAmount)·τ)

theorem unweightedTwoThree_at_three :
    DistanceEq (unweightedTwoThree 3) (ε^(6·τ)) := by
  have h22 := continuousPairAmount_self ⟨2, Nat.prime_two⟩ 3
  have h33 := continuousPairAmount_self ⟨3, Nat.prime_three⟩ 3
  have h23 := continuousPairAmount_two_three
  unfold DistanceEq at h22 h33 h23 ⊢
  simp only [epsilon_amount] at h22 h33 h23 ⊢
  have h32 : (continuousPairAmount ⟨3, Nat.prime_three⟩ ⟨2, Nat.prime_two⟩ 3).epsilonAmount = 0 := by
    rw [continuousPairAmount_symmetric]
    exact h23
  simp only [unweightedTwoThree, epsilon_amount, h22, h23, h32, h33]
  norm_num

private theorem original_pair_at_three : N.pairProjection 3 = 1 := by
  have h1 : N.spin 1 = 1 := by rw [N.spin_eq_moebius 1 (by omega)]; simp
  have h2 : N.spin 2 = -1 := by
    rw [N.spin_eq_moebius 2 (by omega), ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have h3 : N.spin 3 = -1 := by
    rw [N.spin_eq_moebius 3 (by omega), ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  have hs : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [N.pairProjection_eq, N.walk, hs, h1, h2, h3]

/-- This proposed aggregation is not the old RH quantity. The original
selection/weighting cannot be silently replaced by all unweighted prime pairs. -/
theorem unweightedTwoThree_not_original_pair :
    ¬ DistanceEq (unweightedTwoThree 3) (ε^((N.pairProjection 3)·τ)) := by
  have h := unweightedTwoThree_at_three
  unfold DistanceEq at h ⊢
  rw [epsilon_amount] at h ⊢
  rw [h, original_pair_at_three]
  norm_num

end FTNNative
#print axioms FTNNative.continuousPairAmount_symmetric
#print axioms FTNNative.unweightedTwoThree_at_three
#print axioms FTNNative.unweightedTwoThree_not_original_pair
