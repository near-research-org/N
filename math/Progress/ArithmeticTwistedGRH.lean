import ArithmeticTwistedLedger
import ArithmeticTwistedReflection

/-! Full analytic bridge from the unchanged FTN character readings to Dirichlet
GRH. The remaining signed-correlation estimate is stated as a hypothesis of this
proved reduction, never as a new axiom or an assumed premise of the GRH target. -/
namespace Benchmarks.Twisted

/-- It suffices to control the signed cross terms character by character.
Constants can depend on the modulus, character and positive epsilon. -/
theorem grh_of_correlation_bound
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ ε : ℝ, 0 < ε → CorrelationAt χ ε) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  apply grh_of_no_zeros_right
  intro q _ χ s hs hu
  exact no_zero_right_of_correlation_bound χ (h q χ) hs hu

/-- The same full bridge directly in terms of FTN's executable spin reading. -/
theorem grh_of_tickSpin_bound
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
        ‖∑ k ∈ Finset.Icc 1 n, ((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)‖
          ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  apply grh_of_no_zeros_right
  intro q _ χ s hs hu
  exact no_zero_right_of_tickSpin_bound χ (h q χ) hs hu

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.grh_of_correlation_bound
#print axioms Benchmarks.Twisted.grh_of_tickSpin_bound
