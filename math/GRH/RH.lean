import FTN
import Statements

/-- Unconditional RH. The failed goal is the missing bound for FTN's force.
No hypothesis of RH, cancellation, positivity, or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply Benchmarks.rh_of_spin_bound
  intro ε hε
  -- Missing: one constant for this ε that bounds the force at every n.
  done

#print axioms riemann_hypothesis
