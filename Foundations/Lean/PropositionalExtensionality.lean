module

prelude
public import Init.Core
public import N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Test the identity observation for equality with the initial proposition. -/
public theorem propext (hypothesis : «Near’s Hypothesis».{1, 0} Iff)
    {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  let identity := fun proposition : Prop => proposition
  let respects := fun first second (equivalent : first ↔ second) =>
    And.intro equivalent.mp equivalent.mpr
  hypothesis.agree (observe := identity) respects h

/-- Recover the original principle for propositions. Proof irrelevance already
closes both proof-level round trips, so only the two directions are needed. -/
public theorem «Near’s Hypothesis».roundTripEquality (hypothesis : «Near’s Hypothesis».{1, 0} Iff)
    (lhs rhs : Prop) : (RoundTripEquality lhs rhs : Prop) :=
  fun forward backward _ _ =>
    Eq.subst (motive := fun other => (Equal Prop lhs other : Prop))
      (N.propext hypothesis (Iff.intro forward backward)) (Equal.refl Prop lhs)

end N
