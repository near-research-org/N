import Init

namespace Ordinary

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
theorem propext {p q : Prop} (h : p ↔ q) : p = q := by
  exact ?_

end Ordinary
