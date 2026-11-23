import FTN
import Births
import Epsilon

/-!
# The births' law in powers of ε

The same law as `N.BirthAt`, written with ε (the base, defined from the births in `Epsilon.lean`)
and with the growth rate written δ. No `e` appears in the statement.
-/

namespace N

/-- The births' law in powers of ε. -/
theorem birthAt_iff_eps (δ : ℝ) : BirthAt δ ↔ MeasureTheory.IntegrableOn
    (fun u : ℝ => ((Chebyshev.theta (ε ^ u) - ε ^ u) / ε ^ (u / 2)) ^ 2 * ε ^ (-2 * δ * u))
    (Set.Ioi 0) := by
  unfold BirthAt birthWobble
  simp only [eps_rpow]

end N

/-- Unconditional RH through the births alone, stated in ε. The failed goal is the energy of the
births' own wobble on the log clock. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthLaw
  intro δ hδ
  rw [N.birthAt_iff_eps]
  -- Missing: the births' wobble has finite energy against the decay ε^(−2δu), for every δ > 0.
  done

#print axioms N.birthAt_iff_eps
