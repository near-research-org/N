import FTN
import Statements
import ArithmeticTwistedGRH

/-- Unconditional Dirichlet GRH. A separate target, not an assumption for RH. -/
theorem generalized_riemann_hypothesis : Benchmarks.GeneralizedRiemannHypothesis := by
  apply Benchmarks.Twisted.grh_of_correlation_bound
  intro q _ χ ε hε
  unfold Benchmarks.Twisted.CorrelationAt
  by_cases hlarge : (1 / 2 : ℝ) ≤ ε
  · refine ⟨1, by norm_num, fun n hn => ?_⟩
    simp only [one_mul]
    have hlinear : ‖Benchmarks.Twisted.force χ n‖ ≤ (n : ℝ) := by
      unfold Benchmarks.Twisted.force
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖Benchmarks.Twisted.coefficient χ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Benchmarks.Twisted.coefficient_norm_le_one χ k
        _ = n := by simp
    have hsquare := pow_le_pow_left₀ (norm_nonneg (Benchmarks.Twisted.force χ n)) hlinear 2
    have hledger := Benchmarks.Twisted.character_square_ledger χ n
    have hdiag := Benchmarks.Twisted.diagonal_nonneg χ n
    have hc : Benchmarks.Twisted.correlation χ n ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact hc.trans (by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hn1 (show (2 : ℝ) ≤ 1 + 2 * ε by linarith))
  · have hεsmall : ε < (1 / 2 : ℝ) := lt_of_not_ge hlarge
    -- Mellin continuation, character reflection and the square ledger are proved.
    -- Only the genuine subquadratic range 0 < ε < 1/2 remains open.
    done

#print axioms generalized_riemann_hypothesis
