prelude

namespace N

noncomputable section

universe «1»

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
def Classical.choice {α : Sort «1»} (h : Nonempty α) : α := by
  exact ?_

end

end N
