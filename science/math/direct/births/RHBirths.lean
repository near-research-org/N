import FTN
import Births

/-- Unconditional RH through the births alone. The failed goal is the energy of the births' own
wobble on the log clock. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthLaw
  intro ε hε
  unfold N.BirthAt
  -- Missing: the births' wobble has finite energy against the decay e^(−εu), for every ε > 0.
  done

#print axioms riemann_hypothesis
