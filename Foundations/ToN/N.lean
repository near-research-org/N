prelude

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L26-L30
-- With prelude alone, Lean lacks the runtime markers lcErased and lcAny
-- needed to compile Category. This import also makes axioms available.
-- Run `lake build +Foundations.CheckAxioms` to catch direct or indirect uses in N.
import Init.Prelude

namespace N

universe a

inductive Prime (Previous : Type a) : Type (a + 1) where
  | private previous : Previous → Prime Previous
  | private self

def Prime.next (Previous : Type a) : Prime.{a + 1} (Prime.{a} Previous) :=
  .self

structure Category : Type (a + 1) where
  duration : Type a
  space : duration → Type a
  phase : duration

end N
