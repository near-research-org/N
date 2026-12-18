prelude
import Init.Prelude

namespace N

universe «1»

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
/-- Choose an element of `α` given only a proof that `α` is nonempty. -/
noncomputable def Classical.choice {α : Sort «1»} (h : Nonempty α) : α :=
  ?_

end N
