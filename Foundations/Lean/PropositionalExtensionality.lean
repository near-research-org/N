prelude
import Init.Core

namespace N

/-- Form a function type. At levels zero and zero, this is logical implication. -/
def implies.{α, β} :=
  -- Tick 0. Receive the source and target at independent levels.
  fun (source : Sort α) => -- Memory 1
  fun (target : Sort β) => -- Memory 2

    -- Tick 1. Bind a hypothetical input of the source type.
    -- We use `_` because `target` is independent of the input value.
    ((∀ (_ : source),

      -- Tick 2. Specify the output type. In N, we read β = 0 as a cycle.
      target) : Sort (imax α β))

/-- Open goal. Can every observation into Sort β be transported across an equivalence
of types in Sort α? At α = 0 the two round trips follow from proof irrelevance. -/
def transport.{α, β} :=
  -- Tick 0. Take two types at the same level.
  fun (lhs : Sort α) => -- Memory 1
  fun (rhs : Sort α) => -- Memory 2

    -- Tick 1. Receive both directions.
    fun (forward : implies.{α, α} lhs rhs) =>  -- Memory 1
    fun (backward : implies.{α, α} rhs lhs) => -- Memory 2

      -- Tick 2. Require each round trip to recover its starting value.
      fun (returnToLhs : ∀ (value : lhs), backward (forward value) = value) => -- Memory 1
      fun (returnToRhs : ∀ (value : rhs), forward (backward value) = value) => -- Memory 2

        -- Tick 3. Choose an observation and a value at lhs.
        let Observation := implies.{α + 1, β + 1} (Sort α) (Sort β)
        -- The inner levels belong to the observation and the map between its values.
        let Transport : Sort (imax (imax (α + 1) (β + 1)) (imax β β)) :=
          ∀ (observe : Observation),
          implies.{β, β} (observe lhs) (observe rhs)

        show Transport from
          fun (observe : Observation) =>    -- Memory 1
          fun (valueAtLhs : observe lhs) => -- Memory 2

            -- Tick 4. Construct a value for the same observation at rhs.
            (?_ : observe rhs)

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Transport reflexivity along a logical equivalence to obtain equality. -/
theorem propext {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  transport.{0, 0} lhs rhs h.mp h.mpr
    (fun proof => Eq.refl proof)
    (fun proof => Eq.refl proof)
    (fun proposition => lhs = proposition)
    (Eq.refl lhs)

end N
