prelude
import Init.Core
import N

namespace N

/-- Inverse maps between proofs give round trips for every observation of propositions
under the round-trip equality hypothesis. -/
theorem propositionRoundTrips
    (equalityOfRoundTrips :
      ∀ (first : Prop), ∀ (second : Prop), (RoundTripEquality first second : Prop)) :
    ObservationRoundTrips Iff (fun proposition => proposition) :=
  fun lhs rhs equivalent observe =>
    let equal := equalityOfRoundTrips lhs rhs equivalent.mp equivalent.mpr
      (fun proof => Equal.refl lhs proof)
      (fun proof => Equal.refl rhs proof)
    let forward := transport Prop lhs rhs equal observe
    let backward := transport Prop lhs rhs equal
      (fun proposition => implies (observe proposition) (observe lhs))
      (fun proof => proof)
    And.intro forward backward

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Equivalent propositions are equal given round-trip equality for propositions. -/
theorem propext
    (equalityOfRoundTrips :
      ∀ (first : Prop), ∀ (second : Prop), (RoundTripEquality first second : Prop))
    {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  (propositionRoundTrips equalityOfRoundTrips).sound h

end N
