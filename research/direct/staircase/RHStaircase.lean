import FTN
import Statements
import Staircase

/-- Unconditional RH. The failed goal is the missing bound for the first sine wave of the\nstaircase of arrows, which `N.Staircase.wave_one` proves equal to FTN's force.
No hypothesis of RH, cancellation, positivity, or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply Benchmarks.rh_of_spin_bound
  intro ε hε
  by_cases hlarge : (1 / 2 : ℝ) ≤ ε
  · refine ⟨1, fun n => ?_⟩
    simp only [one_mul]
    have hlinear : ‖(N.tickForce n : ℂ)‖ ≤ (n : ℝ) := by
      rw [N.tickForce_eq_walk, N.walk_eq_moebius, Int.cast_sum]
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
        _ = n := by simp
    by_cases hn : n = 0
    · subst n
      have hz : N.tickForce 0 = 0 := by simp [N.tickForce]
      rw [hz, Int.cast_zero, norm_zero, Nat.cast_zero]
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact hlinear.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 / 2 + ε by linarith))
  · have hεsmall : ε < (1 / 2 : ℝ) := lt_of_not_ge hlarge
    suffices hwave : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        |N.τ * ∫ x in (0 : ℝ)..1, N.Staircase.deviation n x * Real.sin (N.τ * x)|
          ≤ C * (n : ℝ) ^ (1 / 2 + ε) by
      obtain ⟨C, hC⟩ := hwave
      refine ⟨C, fun n => ?_⟩
      by_cases hn : n = 0
      · subst n
        have hz : N.tickForce 0 = 0 := by simp [N.tickForce]
        rw [hz, Int.cast_zero, norm_zero, Nat.cast_zero,
          Real.zero_rpow (show (1 : ℝ) / 2 + ε ≠ 0 by linarith), mul_zero]
      · have h := hC n (by omega)
        rw [N.Staircase.wave_one] at h
        rw [N.tickForce_eq_walk, Complex.norm_intCast]
        exact h
    -- Only the genuine sublinear power range 0 < ε < 1/2 remains.
    -- Missing: one constant for this ε that bounds the first sine wave of the staircase of
    -- arrows at every reach. By `N.Staircase.wave_one` that wave is the walk itself.
    done

#print axioms riemann_hypothesis
