prelude
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
/-- Hold the evidence fixed and ask for an inhabitant of the constant family. -/
def Classical.choice.{α} {carrier : Sort α}
    (hypothesis : «Near’s Hypothesis».{0, α} (@Eq (Nonempty carrier)))
    (h : Nonempty carrier) : carrier :=
  hypothesis.choose (Eq.refl h) h

end N
