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

private theorem peqOfLeanEq {α : Sort u} {a b : α} (h : Eq a b) : PEq a b :=
  match h with
  | rfl => .refl

theorem div_sub_sign_eq_posLeDec (A z nu : PosQ) :
    PEq (nLeDec (qSub (qDivPos (qOfPos A) nu) (qDivPos (qOfPos A) z)).num.n
                (qSub (qDivPos (qOfPos A) nu) (qDivPos (qOfPos A) z)).num.p)
        (posLeDec nu z) :=
  let lhs := (qSub (qDivPos (qOfPos A) nu) (qDivPos (qOfPos A) z)).num.n
  let rhs := (qSub (qDivPos (qOfPos A) nu) (qDivPos (qOfPos A) z)).num.p
  let K := nMul A.num A.den
  let kM1 : N := match K with | .zero => .zero | .succ k => k
  have eK : PEq (N.succ kM1) K := .refl
  have eLhs : PEq lhs (nMul (nMul nu.num z.den) K) :=
    have e0 : PEq (nMul (nAdd (nMul A.num .zero) (nMul .zero nu.den)) (nMul A.den z.num)) .zero :=
      (PEq.congr (fun t => nMul t (nMul A.den z.num))
        ((nZero_add (nMul .zero nu.den)).trans (nZero_mul nu.den))).trans (nZero_mul (nMul A.den z.num))
    (PEq.congr (fun t => nAdd t _) e0).trans
    ((nZero_add _).trans
     ((nMul4 A.num z.den A.den nu.num).trans
      ((PEq.congr (nMul K) (nMul_comm z.den nu.num)).trans (nMul_comm K (nMul nu.num z.den)))))
  have eRhs : PEq rhs (nMul (nMul z.num nu.den) K) :=
    have e0 : PEq (nMul (nAdd (nMul A.num .zero) (nMul .zero z.den)) (nMul A.den nu.num)) .zero :=
      (PEq.congr (fun t => nMul t (nMul A.den nu.num))
        ((nZero_add (nMul .zero z.den)).trans (nZero_mul z.den))).trans (nZero_mul (nMul A.den nu.num))
    (PEq.congr (nAdd _) e0).trans
    ((nMul4 A.num nu.den A.den z.num).trans
     ((PEq.congr (nMul K) (nMul_comm nu.den z.num)).trans (nMul_comm K (nMul z.num nu.den))))
  match h1 : nLeDec lhs rhs, h2 : posLeDec nu z with
  | true, true => .refl
  | false, false => .refl
  | true, false =>
    have le1 : nLe (nMul (nMul nu.num z.den) (.succ kM1)) (nMul (nMul z.num nu.den) (.succ kM1)) :=
      nLe_rw (eLhs.trans (PEq.congr (nMul _) eK.symm)) (eRhs.trans (PEq.congr (nMul _) eK.symm))
             (nLeDec_true lhs rhs (peqOfLeanEq h1))
    have le2 : nLe (nMul nu.num z.den) (nMul z.num nu.den) := nMul_pos_cancel_le kM1 le1
    have lt2 : nLt (nMul z.num nu.den) (nMul nu.num z.den) := nLeDec_false _ _ (peqOfLeanEq h2)
    PFalse.elim (nLt_irrefl (nLe_trans lt2 le2))
  | false, true =>
    have le2 : nLe (nMul nu.num z.den) (nMul z.num nu.den) := nLeDec_true _ _ (peqOfLeanEq h2)
    have le1 : nLe lhs rhs := nLe_rw eLhs.symm eRhs.symm (nLe_mul_right K le2)
    have lt1 : nLt rhs lhs := nLeDec_false lhs rhs (peqOfLeanEq h1)
    PFalse.elim (nLt_irrefl (nLe_trans lt1 le1))

private theorem qPosPart_true (x : Q) (h : PEq (nLeDec x.num.n x.num.p) true) : PEq (qPosPart x) x :=
  PEq.congr (fun b => match b with | true => x | false => qZero) h

private theorem qPosPart_false (x : Q) (h : PEq (nLeDec x.num.n x.num.p) false) : PEq (qPosPart x) qZero :=
  PEq.congr (fun b => match b with | true => x | false => qZero) h

private theorem cutoffTerm_true (lam : PosQ → Q) (z nu : PosQ) (h : PEq (posLeDec nu z) true) :
    PEq (cutoffTerm lam z nu) (qMul (lam nu) (qSub (qInvPos nu) (qInvPos z))) :=
  PEq.congr (fun b => match b with | true => qMul (lam nu) (qSub (qInvPos nu) (qInvPos z)) | false => qZero) h

private theorem cutoffTerm_false (lam : PosQ → Q) (z nu : PosQ) (h : PEq (posLeDec nu z) false) :
    PEq (cutoffTerm lam z nu) qZero :=
  PEq.congr (fun b => match b with | true => qMul (lam nu) (qSub (qInvPos nu) (qInvPos z)) | false => qZero) h

@[ton] theorem scaledPosTerm_eq_cutoffTerm (lam : PosQ → Q) (A z nu : PosQ) :
    qEq (scaledPosTerm lam A z nu) (cutoffTerm lam z nu) :=
  let d := qSub (qDivPos (qOfPos A) nu) (qDivPos (qOfPos A) z)
  have hSign := div_sub_sign_eq_posLeDec A z nu
  match hC : posLeDec nu z with
  | true =>
    have hPosPart : PEq (qPosPart d) d := qPosPart_true d (hSign.trans (peqOfLeanEq hC))
    have hL : PEq (scaledPosTerm lam A z nu) (qMul (qMul (lam nu) d) (qInvPos A)) :=
      PEq.congr (fun t => qMul (qMul (lam nu) t) (qInvPos A)) hPosPart
    have hR : PEq (cutoffTerm lam z nu) (qMul (lam nu) (qSub (qInvPos nu) (qInvPos z))) :=
      cutoffTerm_true lam z nu (peqOfLeanEq hC)
    PEq.subst (P := fun x => qEq x (cutoffTerm lam z nu)) hL.symm
      (PEq.subst (P := fun y => qEq (qMul (qMul (lam nu) d) (qInvPos A)) y) hR.symm ton!)
  | false =>
    have hPosPart : PEq (qPosPart d) qZero := qPosPart_false d (hSign.trans (peqOfLeanEq hC))
    have hL : PEq (scaledPosTerm lam A z nu) (qMul (qMul (lam nu) qZero) (qInvPos A)) :=
      PEq.congr (fun t => qMul (qMul (lam nu) t) (qInvPos A)) hPosPart
    have hR : PEq (cutoffTerm lam z nu) qZero := cutoffTerm_false lam z nu (peqOfLeanEq hC)
    PEq.subst (P := fun x => qEq x (cutoffTerm lam z nu)) hL.symm
      (PEq.subst (P := fun y => qEq (qMul (qMul (lam nu) qZero) (qInvPos A)) y) hR.symm ton!)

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
