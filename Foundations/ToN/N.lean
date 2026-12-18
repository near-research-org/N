prelude

-- Lean needs the runtime marker lcAny to compile Time.Prime.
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
