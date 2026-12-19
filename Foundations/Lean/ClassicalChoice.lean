module

prelude
public import N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
/-- Hold the evidence fixed and ask for an inhabitant of the constant family. -/
@[expose] public def Classical.choice.{𝒩} {carrier : Sort 𝒩}
    (hypothesis : «Near’s Hypothesis».{0, 𝒩} (@Eq (Nonempty carrier)))
    (h : Nonempty carrier) : carrier :=
  hypothesis.choose (Eq.refl h) h

end N
