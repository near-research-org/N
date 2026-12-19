prelude
import Init.Core
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Given `equalityOfRoundTrips`, transport reflexivity to obtain equality of propositions. -/
theorem propext
    (equalityOfRoundTrips :
      ∀ (first : Prop), ∀ (second : Prop), (RoundTripEquality first second : Prop))
    {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  transport Prop lhs rhs
    (equalityOfRoundTrips lhs rhs h.mp h.mpr
      (fun proof => Equal.refl lhs proof)
      (fun proof => Equal.refl rhs proof))
    (fun proposition => lhs = proposition)
    (Eq.refl lhs)

end N
