prelude
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
/-- Recover equality of related images from the reverse direction of predicate descent. -/
theorem Quot.sound.{α} {carrier : Sort α} {r : carrier → carrier → Prop}
    (descent : PredicateDescent r)
    {x y : carrier} (h : r x y) : Eq (Quot.mk r x) (Quot.mk r y) :=
  descent.roundTrips.sound h

end N
