import FTN
import Statements
import ArithmeticTwistedGRH

/-- Unconditional Dirichlet GRH. A separate target, not an assumption for RH. -/
theorem generalized_riemann_hypothesis : Benchmarks.GeneralizedRiemannHypothesis := by
  apply Benchmarks.Twisted.grh_of_correlation_bound
  intro q _ χ ε hε
  unfold Benchmarks.Twisted.CorrelationAt
  -- Mellin continuation, character reflection and the complex square ledger
  -- are proved. The actual signed phase-correlation estimate remains open.
  done

#print axioms generalized_riemann_hypothesis
