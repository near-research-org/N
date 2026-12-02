prelude
import ToN.Kernel
import ToN.Rationals

/-!
# Theory of N (`ToN`) — Standard Library: `PrimeSums` (`ToN/PrimeSums.lean`)

Finite Prime-Error Cutoff Identity, Star Inequality Annihilation, and Window Squeeze:
  1. `scaledPosTerm_eq_cutoffTerm` & `prime_error_sum_identity` (`New/Endgame/PrimeError.lean`):
       `∑_{ν ∈ L} λ(ν) * posPart(A/ν - A/z) / A  =  ∑_{ν ∈ L, ν ≤ z} λ(ν) * (1/ν - 1/z)`
  2. `star_annihilation_squeeze` (`New/Main.lean`, `star_inequality`):
       `d > 0`, `d * (h_main - 3L) ≤ d * ((h_main - m_rem) + errTotal) ⇒ m_rem ≤ 3L + errTotal`
  3. `window_squeeze_motion` & `prime_error_from_star_and_window_motion` (`New/Main.lean`):
       combines Star Inequality + window tail to bound `primeError` directly!

Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. Exact Finite Prime-Error Identity (`New/Endgame/PrimeError.lean`)
-- ============================================================================

def scaledPosTerm (lam : PosQ → Q) (A z nu : PosQ) : Q :=
  qDivPos (qMul (lam nu) (qPosPart (qSub (qDivPos (qOfPos A) nu) (qDivPos (qOfPos A) z)))) A

def cutoffTerm (lam : PosQ → Q) (z nu : PosQ) : Q :=
  match posLeDec nu z with
  | true => qMul (lam nu) (qSub (qInvPos nu) (qInvPos z))
  | false => qZero

def primeSumScaled (lam : PosQ → Q) (A z : PosQ) : PList PosQ → Q
  | .nil => qZero
  | .cons nu rest => qAdd (scaledPosTerm lam A z nu) (primeSumScaled lam A z rest)

def primeSumCutoff (lam : PosQ → Q) (z : PosQ) : PList PosQ → Q
  | .nil => qZero
  | .cons nu rest => qAdd (cutoffTerm lam z nu) (primeSumCutoff lam z rest)

rule scaledPosTerm_eq_cutoffTerm (lam : PosQ → Q) (A z nu : PosQ) :
    qEq (scaledPosTerm lam A z nu) (cutoffTerm lam z nu)

/-- Finite Prime-Error Sum Identity — ZERO proof body (auto-induction)! -/
rule prime_error_sum_identity (lam : PosQ → Q) (A z : PosQ) (L : PList PosQ) :
    qEq (primeSumScaled lam A z L) (primeSumCutoff lam z L)

-- ============================================================================
-- 2. Star Inequality Annihilation & Window Squeeze (`New/Main.lean`)
-- ============================================================================

/-- Star Inequality Annihilation (`New/Main.lean`, `star_inequality`) — ZERO proof body! -/
rule star_annihilation_squeeze
    {d h_main m_rem threeL errTotal : Q}
    (hd : qPos d)
    (hSqueeze : qLe (d * (h_main - threeL)) (d * ((h_main - m_rem) + errTotal))) :
    qLe m_rem (threeL + errTotal)

/-- Window Squeeze (`New/Main.lean`, `eventually_primeError_le_rpow`) — ZERO proof body! -/
rule window_squeeze_motion
    {primeErr m_rem starBound windowDiff expNegT : Q}
    {scale : PosQ}
    (hDecomp : qEq primeErr (m_rem / scale + windowDiff))
    (hStar : qLe m_rem starBound)
    (hWindow : qLe windowDiff expNegT) :
    qLe primeErr (starBound / scale + expNegT)

/-- Combined Star + Window Prime-Error Squeeze — ZERO proof body! -/
rule prime_error_from_star_and_window_motion
    {d h_main m_rem threeL errTotal primeErr windowDiff expNegT : Q}
    {scale : PosQ}
    (hd : qPos d)
    (hSqueeze : qLe (d * (h_main - threeL)) (d * ((h_main - m_rem) + errTotal)))
    (hDecomp : qEq primeErr (m_rem / scale + windowDiff))
    (hWindow : qLe windowDiff expNegT) :
    qLe primeErr ((threeL + errTotal) / scale + expNegT)

end ToN
