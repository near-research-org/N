prelude
import N

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
/-- Recover an inhabitant by closing the round trip from evidence of nonemptiness. -/
def Classical.choice.{α} {carrier : Sort α}
    (recover : SelectionRoundTrip (@Nonempty.intro carrier))
    (h : Nonempty carrier) : carrier :=
  -- Proof irrelevance identifies each witness’s evidence with h.
  let predecessor := recover h
    (Nonempty.elim h fun value =>
      Nonempty.intro (Subtype.mk value (Equal.refl (Nonempty carrier) h)))
  predecessor.val

end N
