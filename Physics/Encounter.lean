prelude
import Physics.Fermions
import World

/-! Two separate runs. All positions and phases are fixed before tick zero. -/

dynamize universe isolated
    with τ  on Red  at (-1, 0, -1)

dynamize universe approach
    with τ  on Red  at (-1, 0, -1)
     and ι′ on Cyan at (2, 0, 3)
