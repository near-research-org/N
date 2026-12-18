import Init

namespace Ordinary

universe a

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
theorem Quot.sound {α : Sort a} {r : α → α → Prop} {x y : α}
    (h : r x y) : Quot.mk r x = Quot.mk r y := by
  exact ?_

end Ordinary
