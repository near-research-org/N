import Init

namespace Ordinary

noncomputable section

universe a

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
def Classical.choice {α : Sort a} (h : Nonempty α) : α := by
  exact ?_

end

end Ordinary
