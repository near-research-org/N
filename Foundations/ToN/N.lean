prelude

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L26-L30
-- With prelude alone, Lean lacks the runtime markers lcErased and lcAny
-- needed to compile Category. This import also makes axioms available.
-- Run `lake build +Foundations.CheckAxioms` to catch direct or indirect uses in N.
import Init.Prelude

namespace N

universe a

inductive Time.Prime (Previous : Type a) : Type (a + 1) where
  | private previous : Previous → Time.Prime Previous
  | private self

def Time.Prime.next (Previous : Type a) : Time.Prime.{a + 1} (Time.Prime.{a} Previous) :=
  .self

structure Space.Prime (Previous : Type a) : Type (a + 1) where
  memory : Time.Prime.{a} Previous

structure Category : Type (a + 1) where
  duration : Type a
  space : duration → Type a
  phase : duration

end N
