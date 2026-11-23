import FTN
import EnergyRule

/-- Unconditional RH through the proposed rule with the conservation law. The failed goal is that
the rule never gets stuck. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_live (1 : DirichletCharacter ℂ 1)
  intro ε hε
  by_cases hlarge : (1 / 2 : ℝ) ≤ ε
  · -- Proved: with a budget at least the square of the time, plain counting keeps the law.
    refine ⟨1 / 2, (N.live_iff _ _).mpr fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : ((N.walk n : ℤ) : ℝ) ^ 2 = (N.count n : ℝ) + 2 * (N.pairs n : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (N.walk_sq n)
    have hc : (0 : ℝ) ≤ N.count n := by exact_mod_cast N.count_nonneg n
    have hw : |((N.walk n : ℤ) : ℝ)| ≤ n := by
      unfold N.walk
      push_cast
      calc |∑ b ∈ Finset.Icc 1 n, ((N.spin b : ℤ) : ℝ)|
          ≤ ∑ b ∈ Finset.Icc 1 n, |((N.spin b : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun b _ => by
            have h : ((N.spin b : ℤ) : ℝ) ^ 2 ≤ 1 := by exact_mod_cast N.spin_sq_le_one b
            exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
        _ = n := by simp
    have hw2 : ((N.walk n : ℤ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    linarith
  · have hεsmall : ε < (1 / 2 : ℝ) := lt_of_not_ge hlarge
    -- Missing: for this ε, one constant C such that the rule with budget C·t^(1+2ε) reaches
    -- every length.
    done

#print axioms riemann_hypothesis
