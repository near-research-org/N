prelude

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L26-L30
-- With prelude alone, Lean lacks the runtime markers lcErased and lcAny
-- needed to compile Category. This import also makes axioms available.
-- Run `lake build +Foundations.CheckAxioms` to catch direct or indirect uses in N.
import Init.Prelude

namespace N

universe a

structure Category : Type (a + 1) where
  duration : Type a
  space : duration → Type a
  phase : duration

end N
