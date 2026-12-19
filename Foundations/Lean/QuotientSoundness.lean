prelude
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
/-- Compare the two images with the test for the starting phase. -/
theorem Quot.sound.{α} {carrier : Sort α} {r : carrier → carrier → Prop}
    (hypothesis : «Near’s Hypothesis».{α, 0} r)
    {x y : carrier} (h : r x y) : Eq (Quot.mk r x) (Quot.mk r y) :=
  hypothesis.sound h

end N
