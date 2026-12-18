prelude

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L26-L30
-- With prelude alone, Lean lacks the runtime markers lcErased and lcAny
-- used when compiling inductive types and structures. This import also makes axioms available.
-- Run `lake -d Flake/Lean lint && lake -d Flake/Lean test` to build N and audit its dependencies.
import Init.Prelude

namespace N

universe «1»

/-- Extend the phases in `before` with one new phase, `self`. -/
inductive Time.Prime (before : Sort «1») : Sort («1» + 1) where
  | private previous : before → Time.Prime before
  | private self

/-- Select the new phase of the next time prime. -/
def Time.Prime.next (before : Sort «1») : Time.Prime.{«1» + 1} (Time.Prime.{«1»} before) :=
  .self

/-- A space prime stores a phase of a time prime. -/
structure Space.Prime {before : Sort «1»} : Sort («1» + 1) where
  /-- The phase held in memory. -/
  memory : Time.Prime.{«1»} before

end N
