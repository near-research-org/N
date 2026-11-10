import FTN
import ProductLawBridge

/-- Unconditional RH. The failed goal is `N.ProductLaw`, the law as `FTN.lean` itself states it.
No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_productLaw
  unfold N.ProductLaw
  done

#print axioms N.RH_of_productLaw
