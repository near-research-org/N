prelude
import Init.Core

namespace N

/-- Form a function type. At levels zero and zero, this is logical implication. -/
def implies.{α, β} :=
  -- Tick 0. Receive the source and target at independent levels.
  fun (source : Sort α) => -- Memory 1
  fun (target : Sort β) => -- Memory 2

    -- Tick 1. Introduce an input of the source type.
    ((∀ (_input : source),

      -- Tick 2. Specify the output type. In N, we read β = 0 as a cycle.
      target) : Sort (imax α β))

/-- Transport a value across equivalent propositions for any observation into Sort β. -/
def transport.{β}
    -- Tick 0. Take two propositions as primitives of duration one.
    (lhs : Sort 0) -- Memory 1
    (rhs : Sort 0) -- Memory 2

    -- Tick 1. Receive both directions at the same prime level.
    (forward : implies.{0, 0} lhs rhs)  -- Memory 1
    (backward : implies.{0, 0} rhs lhs) -- Memory 2

    -- Tick 2. Choose an observation and a value at lhs.
    (observe : implies.{1, β + 1} (Sort 0) (Sort β)) : -- Memory 1
    implies.{β, β} (observe lhs) (observe rhs) :=
  fun (valueAtLhs : observe lhs) => -- Memory 2

    -- Tick 3. Construct a value for the same observation at rhs.
    (?_ : observe rhs)

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Transport reflexivity along a logical equivalence to obtain equality. -/
theorem propext {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  transport.{0} lhs rhs h.mp h.mpr
    (fun proposition => lhs = proposition)
    (Eq.refl lhs)

end N
