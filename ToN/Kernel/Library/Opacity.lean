prelude
import ToN.Kernel.Library.Combinators

/-!
# Theory of N (`ToN`) — Definition-Boundary Arithmetic Opacity (`ToN/Kernel/Library/Opacity.lean`)

Single source of truth for kernel opacity.

All foundational `ToN.Kernel.*` and `ToN.Kernel.Library.Combinators` proofs complete BEFORE this module.
From this boundary onward, every Peano-backed arithmetic primitive, relation, decision procedure, and
rational/positive constant is marked `@[irreducible]` ONCE at the environment level so Lean 4's
`whnf` and `isDefEq` NEVER unfold symbolic arithmetic into unary Peano `N.rec` recursion anywhere in
the Equilibrium Engine or in any downstream category.

Concrete ground-literal evaluators (`!e.hasFVar`) explicitly opt into `withTransparency .all`.
-/

set_option allowUnsafeReducibility true

-- Relations & boolean decisions (never unfold into `nLe` / `N.rec` during unification)
attribute [irreducible]
  ToN.nLe ToN.nLt ToN.nDivides ToN.nLeDec
  ToN.zEq ToN.zLe ToN.zLt
  ToN.qEq ToN.qLe ToN.qLt ToN.qLeDec
  ToN.posEq ToN.posLe ToN.posLeDec

-- Peano-backed arithmetic operators (`Q`, `PosQ`, `Z`, `N` multiplication & powers)
-- (`zNeg`/`qNeg` are O(1) non-recursive struct-field swaps; `qInvPos x := qOfPos (posInv x)` stops at two irreducible heads)
attribute [irreducible]
  ToN.nMul ToN.nPow
  ToN.zMul ToN.zMul_n
  ToN.Q.den ToN.qOfZ ToN.qOfN ToN.qAdd ToN.qMul ToN.qPosPart
  ToN.PosQ.num ToN.PosQ.den ToN.posOfN ToN.posAdd ToN.posMul ToN.posInv ToN.posPow
  ToN.qOfPos

-- Named rational & positive constants (preserve clean symbolic heads `qZero`, `qHalf`, `posOne`, ...)
attribute [irreducible]
  ToN.qZero ToN.qOne ToN.qTwo ToN.qThree ToN.qFour ToN.qFive ToN.qHalf
  ToN.qNegOne ToN.qNegTwo ToN.qNegFour
  ToN.posOne ToN.posTwo ToN.posThree ToN.posFive ToN.posSeven ToN.posEight
  ToN.posHalf ToN.posThird ToN.posTwoThirds ToN.posFifth ToN.posOneQuarter ToN.posThreeQuarters
