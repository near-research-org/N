import Frontier.PrimorialLimit
import PrimeNumberTheoremAnd.Erdos970.Consequences

/-!
The maintained upstream prime number theorem supplies the exact asymptotic
premise of the native primorial-root completion. This module does not import
the quasi-RH or two-point-correlation applications.
-/
namespace Frontier.OpenAI
open ProofConstruction AllSyntax
noncomputable section

/-- The actual PNT proof discharges the primorial-root completion premise.
Each degree is the selected prime cutoff itself, not the number of primes. -/
theorem ePrime_derives (z : ℂ) :
    Derives z PrimorialLimit.ePrimeTerm (Real.exp 1 : ℂ) :=
  PrimorialLimit.ePrime_derives_of_pnt z Erdos970.chebyshev_asymptotic

#print axioms ePrime_derives

end
end Frontier.OpenAI
