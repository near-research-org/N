module

prelude
public import N
-- Choice returns data, so it uses the witness named inside the theorem.
import all N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
/-- Hold the evidence fixed and ask for an inhabitant of the constant family. -/
public noncomputable def Classical.choice.{𝒩} {carrier : Sort 𝒩}
    (h : Nonempty carrier) : carrier :=
  let near := Prime.carryOfRestore «Near’s Hypothesis».restore.{0, 𝒩}
  (PhaseTransport.ofPrime near (@Eq (Nonempty carrier))).choose (Eq.refl h) h

end N
