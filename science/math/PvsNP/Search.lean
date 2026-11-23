import Mathlib
import Definitions

/-! # 094 — Near's Search Conjecture, stated in Lean 4

The computation-clock clause of Near's Hypothesis: no polynomial-budget
observer computes the births' arrows. Stated against Mathlib's own
polynomial-time Turing computability. The encoding sends μ(n) ∈ {-1, 0, 1} to
(μ(n) + 1).toNat ∈ {0, 1, 2}, so the conjecture says: no polynomial-time TM2
computes that total function of n. Statement only — OPEN; by the classical
bridge (arrow problem ∈ NP ∩ coNP via factorization certificates) it implies
P ≠ NP, which is likewise not claimed.
-/

namespace NearSearch

open Turing Computability

/-- The arrow readout, packaged as a total function ℕ → ℕ:
`n ↦ (μ(n) + 1).toNat ∈ {0, 1, 2}`. -/
noncomputable def arrowReadout (n : ℕ) : ℕ :=
  ((ArithmeticFunction.moebius n) + 1).toNat

/-- **Near's Search Conjecture**: no polynomial-time machine computes the
births' arrows. Fair coins against the polynomial clock, computational
reading. OPEN. -/
def NearsSearchConjecture : Prop :=
  IsEmpty (TM2ComputableInPolyTime encodingNatΓ'.encode encodingNatΓ'.encode arrowReadout)

/-- The classical bridge: Near's Search Conjecture implies P ≠ NP over binary words. -/
def NearsSearchImpliesPNeNP : Prop :=
  NearsSearchConjecture → Complexity.P ≠ Complexity.NP

#check NearsSearchConjecture
#check NearsSearchImpliesPNeNP
#print axioms NearsSearchConjecture
#print axioms arrowReadout
#print axioms NearsSearchImpliesPNeNP

end NearSearch
