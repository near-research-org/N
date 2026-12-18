prelude
import Init.Core

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Two propositions are equal if each implies the other. -/
theorem propext {p q : Prop} (h : p ↔ q) : p = q :=
  ?_

end N
