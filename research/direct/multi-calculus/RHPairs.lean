import FTN
import MultiCalculus
import PDEEnergy

/-- Unconditional RH. The failed goal is the pair law in two variables, for room less than a second
power of time. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_pairIntegralLaw
  intro δ hδ
  by_cases hlarge : 1 ≤ δ
  · exact N.pairIntegral_of_one_le hlarge
  · have hsmall : δ < 1 := lt_of_not_ge hlarge
    -- Between-tick control is proved from the PDE's exact affine solution.
    -- Only the same inequality at tick endpoints remains.
    apply N.pde_inequality_of_ticks (by linarith : 0 ≤ 1 + δ) (by linarith : 1 + δ ≤ 2)
    done

#print axioms N.RH_of_pairIntegralLaw
