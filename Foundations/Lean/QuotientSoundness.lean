prelude
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
/-- Related representatives have equal images if every proposition on the quotient
admits a round trip between those images. -/
theorem Quot.sound.{α} {carrier : Sort α} {r : carrier → carrier → Prop}
    (roundTrips : ObservationRoundTrips r (Quot.mk r))
    {x y : carrier} (h : r x y) : Eq (Quot.mk r x) (Quot.mk r y) :=
  roundTrips.sound h

end N
