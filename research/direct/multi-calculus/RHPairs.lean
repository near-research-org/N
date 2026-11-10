import FTN
import MultiCalculus

/-- Unconditional RH. The failed goal is the pair law in two variables, for room less than a second
power of time. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_pairIntegralLaw
  intro δ hδ
  by_cases hlarge : 1 ≤ δ
  · exact N.pairIntegral_of_one_le hlarge
  · have hsmall : δ < 1 := lt_of_not_ge hlarge
    -- Missing: for 0 < δ < 1, the two-variable integral of the spins stays within C · t^(1 + δ).
    done

#print axioms N.RH_of_pairIntegralLaw
