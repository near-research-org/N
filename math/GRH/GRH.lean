import FTN
import Statements

/-- Unconditional Dirichlet GRH. A separate target, not an assumption for RH. -/
theorem generalized_riemann_hypothesis : Benchmarks.GeneralizedRiemannHypothesis := by
  intro q _ χ s hs0 hs1 hz
  have reading := Benchmarks.twistedSpin_eq_moebius χ
  -- The finite arithmetic reading is proved. The estimate and analytic
  -- argument forcing every such zero onto the line remain unproved.
  done

#print axioms generalized_riemann_hypothesis
