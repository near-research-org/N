prelude
import N

/-! # Hilbert 17 · Artin sum-of-squares certificates -/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false

universe u v w

noncomputable section

namespace NCLean

def sqCertPolys : SqCert -> List QPoly
  | List.nil => List.nil
  | List.cons (Prod.mk _ (Prod.mk _ sp)) rest => List.cons sp (sqCertPolys rest)

theorem sqCert_eq_zero_all (vars : PNat -> QRat) :
    forall (sqs : SqCert), Eq (checkPosWeights sqs) Bool.true -> QRat.Eqv (evalSqCert vars sqs) QRat.zero ->
      AllQPolyZero vars (sqCertPolys sqs)
  | List.nil, _, _ => True.intro
  | List.cons (Prod.mk wn (Prod.mk wd sp)) rest, hpos, hz =>
    have hwn_pos : ZInt.IsPos wn := ZInt.isPos_of_bool wn (bool_and_left hpos)
    have hrest_pos := bool_and_right hpos
    have ht_nn : QRat.Le QRat.zero (QRat.mul (QRat.rat wn wd) (QRat.mul (QPoly.eval vars sp) (QPoly.eval vars sp))) :=
      QRat.mul_nonneg (QRat.rat_nonneg wd (ZInt.nonneg_of_isPos hwn_pos)) (QRat.sq_nonneg _)
    have hr_nn := evalSqCert_nonneg vars rest hrest_pos
    have hpair := QRat.add_nonneg_eq_zero ht_nn hr_nn hz
    And.intro (QRat.pos_mul_sq_eq_zero (w := QRat.rat wn wd) hwn_pos hpair.left)
      (sqCert_eq_zero_all vars rest hrest_pos hpair.right)

def checkArtinSOS (lhs rhs : HQExpr) (denomSqs numerSqs : SqCert)
    (bCofs : List QPoly) (bSqs : SqCert) : Bool :=
  let goal := (HQExpr.norm List.nil (HQExpr.sub lhs rhs)).w
  boolAnd
    (boolAnd
      (boolAnd (boolAnd (checkPosWeights denomSqs) (checkPosWeights numerSqs)) (checkPosWeights bSqs))
      (QPoly.eqCheck (QPoly.mul (normSqCert denomSqs) goal) (normSqCert numerSqs)))
    (QPoly.eqCheck goal (QPoly.add (normQPolyComb bCofs (sqCertPolys denomSqs)) (normSqCert bSqs)))

theorem verify_artin_sos_ge (vars : PNat -> QRat) (lhs rhs : HQExpr)
    (denomSqs numerSqs : SqCert) (bCofs : List QPoly) (bSqs : SqCert)
    (hok : Eq (checkArtinSOS lhs rhs denomSqs numerSqs bCofs bSqs) Bool.true) :
    HQ.Le (HQExpr.eval vars List.nil rhs) (HQExpr.eval vars List.nil lhs) :=
  have h1234 := bool_and_left hok
  have h_bound_eq := bool_and_right hok
  have h123 := bool_and_left h1234
  have h_artin_eq := bool_and_right h1234
  have h12 := bool_and_left h123
  have hb_pos_w := bool_and_right h123
  have hd_pos_w := bool_and_left h12
  have hn_pos_w := bool_and_right h12
  let dVal := evalSqCert vars denomSqs
  let goalVal := (HQ.sub (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs)).w
  have hgoal_sound : QRat.Eqv (QPoly.eval vars (HQExpr.norm List.nil (HQExpr.sub lhs rhs)).w) goalVal :=
    (HQExpr.norm_sound vars (HQExpr.sub lhs rhs) List.nil List.nil True.intro).left
  have hd_nn : ZInt.NonNeg dVal.num :=
    QRat.num_nonneg_of_nonneg (evalSqCert_nonneg vars denomSqs hd_pos_w)
  have hgoal_nn : QRat.Le QRat.zero goalVal :=
    have go : forall (n : ZInt), Eq dVal.num n -> ZInt.NonNeg n -> QRat.Le QRat.zero goalVal :=
      fun n hn hnn =>
        match n, hn, hnn with
        | ZInt.pos p, hn, _ =>
          have hdpos : ZInt.IsPos dVal.num := Eq.subst (motive := ZInt.IsPos) (Eq.symm hn) (ZInt.IsPos.pos p)
          have hnum_nn : QRat.Le QRat.zero (QPoly.eval vars (normSqCert numerSqs)) :=
            QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm (normSqCert_sound vars numerSqs))
              (evalSqCert_nonneg vars numerSqs hn_pos_w)
          have hprod_eqv : QRat.Eqv (QPoly.eval vars (normSqCert numerSqs)) (QRat.mul dVal goalVal) :=
            QRat.eqv_trans (QRat.eqv_symm (QPoly.eqCheck_sound vars _ _ h_artin_eq))
              (QRat.eqv_trans (QPoly.mul_sound vars _ _)
                (QRat.mul_congr (normSqCert_sound vars denomSqs) hgoal_sound))
          QRat.artin_cancel hdpos (QRat.le_congr (QRat.eqv_refl _) hprod_eqv hnum_nn)
        | ZInt.zero, hn, _ =>
          have hd_eqv0 : QRat.Eqv dVal QRat.zero := QRat.eqv_zero_of_num_zero hn
          have hall0 := sqCert_eq_zero_all vars denomSqs hd_pos_w hd_eqv0
          have hcomb0 := normQPolyComb_zero vars bCofs (sqCertPolys denomSqs) hall0
          have hbsq_nn : QRat.Le QRat.zero (QPoly.eval vars (normSqCert bSqs)) :=
            QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm (normSqCert_sound vars bSqs))
              (evalSqCert_nonneg vars bSqs hb_pos_w)
          have hsum_eqv : QRat.Eqv
              (QPoly.eval vars (QPoly.add (normQPolyComb bCofs (sqCertPolys denomSqs)) (normSqCert bSqs)))
              (QPoly.eval vars (normSqCert bSqs)) :=
            QRat.eqv_trans
              (QPoly.add_sound vars (normQPolyComb bCofs (sqCertPolys denomSqs)) (normSqCert bSqs))
              (QRat.eqv_trans (QRat.add_congr hcomb0 (QRat.eqv_refl _)) (QRat.zero_add _))
          have hsum_nn := QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm hsum_eqv) hbsq_nn
          have hb_goal : QRat.Eqv
              (QPoly.eval vars (QPoly.add (normQPolyComb bCofs (sqCertPolys denomSqs)) (normSqCert bSqs)))
              goalVal :=
            QRat.eqv_trans (QRat.eqv_symm (QPoly.eqCheck_sound vars _ _ h_bound_eq)) hgoal_sound
          QRat.le_congr (QRat.eqv_refl _) hb_goal hsum_nn
        | ZInt.neg _, _, hnn => False.elim (ZInt.nonneg_neg_false hnn)
    go dVal.num (Eq.refl _) hd_nn
  QRat.le_of_sub_nonneg hgoal_nn

end NCLean

end
