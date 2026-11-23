import Energy
import Reflection

/-! **127: positivity at every reach.** The law and its energy form give Mathlib's
RiemannHypothesis (Final.lean, Energy.lean); 122 turns that into reflection positivity. Kept apart
so that the law ⇒ RH chain does not load 122's import graph. -/

namespace N.BoomBust

/-- **Pedro's boom-and-bust law ⇒ reflection positivity across home, at every reach.** -/
theorem reflection_positive_of_law (hL : Law) : N.Reflection.ReflectionPositive :=
  N.Reflection.RH_iff_reflection_positive.mp (RH_of_law hL)

/-- **The equal split ⇒ reflection positivity across home, at every reach.** -/
theorem reflection_positive_of_energy (hEn : EnergyLaw) : N.Reflection.ReflectionPositive :=
  N.Reflection.RH_iff_reflection_positive.mp (RH_of_energy hEn)

#print axioms reflection_positive_of_law
#print axioms reflection_positive_of_energy

end N.BoomBust
