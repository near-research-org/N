prelude
import Init.Core
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Descend the identity observation on propositions modulo logical equivalence. -/
theorem propext (descent : PredicateDescent Iff)
    {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  let identity := fun proposition : Prop => proposition
  let respects := fun first second (equivalent : first ↔ second) =>
    And.intro equivalent.mp equivalent.mpr
  let imagesEqual := descent.roundTrips.sound h
  Nonempty.elim ((descent identity).left respects) fun decode =>
    (decode.property lhs).symm.trans
      ((congrArg decode.val imagesEqual).trans (decode.property rhs))

/-- Recover the original principle for propositions. Proof irrelevance already
closes both proof-level round trips, so only the two directions are needed. -/
theorem PredicateDescent.roundTripEquality (descent : PredicateDescent Iff)
    (lhs rhs : Prop) : (RoundTripEquality lhs rhs : Prop) :=
  fun forward backward _ _ =>
    Eq.subst (motive := fun other => (Equal Prop lhs other : Prop))
      (N.propext descent (Iff.intro forward backward)) (Equal.refl Prop lhs)

end N
