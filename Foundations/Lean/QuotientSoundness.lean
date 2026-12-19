module

prelude
public import N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
/-- Compare the two images with the test for the starting phase. -/
public theorem Quot.sound.{𝒩} {carrier : Sort 𝒩} {r : carrier → carrier → Prop}
    {x y : carrier} (h : r x y) : Eq (Quot.mk r x) (Quot.mk r y) :=
  Nonempty.elim «Near’s Hypothesis».{𝒩, 0} fun near =>
    (PhaseTransport.ofPrime near r).sound h

end N
