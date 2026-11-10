import FTN
import FTNCalculus

/-- Unconditional RH, in FTN proper. The failed goal is the births' integral law. No hypothesis of
RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthIntegralLaw
  unfold N.BirthIntegralLaw
  -- Missing: one constant C that holds the births' integral within C · ε ^ (3/2 × own t)
  -- at any time t.
  done

#print axioms N.RH_of_birthIntegralLaw
