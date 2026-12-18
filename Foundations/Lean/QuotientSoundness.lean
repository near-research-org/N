prelude
import Init.Notation

namespace N

universe «1»

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
/-- If `r` relates `x` and `y`, their images in the quotient by `r` are equal. -/
theorem Quot.sound {α : Sort «1»} {r : α → α → Prop} {x y : α}
    (h : r x y) : Quot.mk r x = Quot.mk r y :=
  ?_

end N
