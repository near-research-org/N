prelude
import ToN.Kernel.Primes
import ToN.Kernel.Time
import ToN.Kernel.Category

/-!
# Theory of N (`ToN`) — Kernel Library: Pure Proof Combinators (`ToN/Kernel/Library/Combinators.lean`)

100% pure `prelude` mathematics (ZERO `Lean.Meta`, ZERO `Lean.Elab`, ZERO axioms `[]`).
Supplies the minimal certified proof-term building blocks emitted by the Kernel's
Equilibrium Engine so every `claim`, `rule`, and `ton!` compiles to a genuine
zero-axiom Lean proof term.
-/

namespace ToN

-- ============================================================================
-- 1. Logic & Order Combinators
-- ============================================================================

theorem pAnd_left {P Q : Prop} (h : PAnd P Q) : P :=
  match h with | .intro a _ => a

theorem pAnd_right {P Q : Prop} (h : PAnd P Q) : Q :=
  match h with | .intro _ b => b

theorem qNonneg_of_qPos {a : Q} (h : qPos a) : qNonneg a :=
  match h with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)

theorem qNonneg_of_eq {a b : Q} (h : qEq a b) (ha : qNonneg a) : qNonneg b :=
  qLe_trans ha (qLe_of_eq h)

theorem qMul_nonneg_both {a b : Q} (ha : qNonneg a) (hb : qNonneg b) : qNonneg (qMul a b) :=
  qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left b))) (qLe_mul_nonneg ha hb)

theorem qMul_scalar_le {c a b : Q} (hc : qNonneg c) (hab : qLe a b) : qLe (qMul c a) (qMul c b) :=
  qLe_trans (qLe_of_eq (qMul_comm c a))
    (qLe_trans (qLe_mul_nonneg hab hc) (qLe_of_eq (qMul_comm b c)))

theorem qTerm_mul_comb (c1 m1 c2 m2 : Q) :
    qEq (qMul (qMul c1 m1) (qMul c2 m2)) (qMul (qMul c1 c2) (qMul m1 m2)) :=
  qEq_trans (qMul_assoc c1 m1 (qMul c2 m2))
    (qEq_trans (qMul_congr (qEq_refl c1)
      (qEq_trans (qEq_symm (qMul_assoc m1 c2 m2))
        (qEq_trans (qMul_congr (qMul_comm m1 c2) (qEq_refl m2)) (qMul_assoc c2 m1 m2))))
      (qEq_symm (qMul_assoc c1 c2 (qMul m1 m2))))

theorem qAdd_term_cancel {c1 c2 m : Q} (h0 : qEq (qAdd c1 c2) qZero) :
    qEq (qAdd (qMul c1 m) (qMul c2 m)) qZero :=
  qEq_trans (qEq_symm (qAdd_mul_r c1 c2 m))
    (qEq_trans (qMul_congr h0 (qEq_refl m)) (qMul_zero_left m))

theorem qAdd_term_merge {c1 c2 c3 m : Q} (hc : qEq (qAdd c1 c2) c3) :
    qEq (qAdd (qMul c1 m) (qMul c2 m)) (qMul c3 m) :=
  qEq_trans (qEq_symm (qAdd_mul_r c1 c2 m)) (qMul_congr hc (qEq_refl m))

theorem qNeg_term {c cn m : Q} (hc : qEq (qNeg c) cn) :
    qEq (qNeg (qMul c m)) (qMul cn m) :=
  qEq_trans (qEq_symm (qMul_neg_left c m)) (qMul_congr hc (qEq_refl m))

theorem qEq_of_sub_eq_zero {a b : Q} (h : qEq (qSub b a) qZero) : qEq a b :=
  qEq_symm (qEq_trans (qEq_symm (qSub_add_cancel b a)) (qEq_trans (qAdd_congr h (qEq_refl a)) (qAdd_zero_left a)))

theorem qSub_eq_zero_of_qEq {a b : Q} (h : qEq a b) : qEq (qSub b a) qZero :=
  qEq_trans (qAdd_congr (qEq_refl b) (qNeg_congr h)) (qAdd_neg_self b)

theorem qEq_mul_zero_right {c z : Q} (hz : qEq z qZero) : qEq (qMul c z) qZero :=
  qEq_trans (qMul_congr (qEq_refl c) hz) (qMul_zero_right c)

theorem qEq_add_zero_zero {z1 z2 : Q} (h1 : qEq z1 qZero) (h2 : qEq z2 qZero) : qEq (qAdd z1 z2) qZero :=
  qEq_trans (qAdd_congr h1 h2) (qAdd_zero_right qZero)

theorem qLt_of_qPos_sub {a b : Q} (h : qPos (qSub b a)) : qLt a b :=
  qLt_rw (qEq_refl a) (qEq_trans (qAdd_comm a (qSub b a)) (qSub_add_cancel b a)) (qLt_add_pos_right h)

theorem qPos_of_eq {a b : Q} (h : qEq a b) (ha : qPos a) : qPos b :=
  qLt_rw (qEq_refl qZero) h ha

theorem qPos_of_dec {a : Q} (h : PEq (qLeDec a qZero) false) : qPos a :=
  qLt_of_dec h

theorem qLt_irrefl {a : Q} (h : qLt a a) : PFalse :=
  qLt_not_le h (qLe_refl a)

theorem qPos_add_nonneg {a b : Q} (ha : qPos a) (hb : qNonneg b) : qPos (qAdd a b) :=
  qLt_of_le_ne (qAdd_nonneg (qNonneg_of_qPos ha) hb) fun hEq =>
    qLt_not_le ha (qLe_of_eq (qAdd_nonneg_eq_zero_left (qNonneg_of_qPos ha) hb (qEq_symm hEq)))

-- ============================================================================
-- 2. Embeddings into the Single `Q` Balance Sheet (`PosQ → Q` & `N → Q`)
-- ============================================================================

theorem qLe_of_posLe {x y : PosQ} (h : posLe x y) : qLe (qOfPos x) (qOfPos y) :=
  nLe_rw (PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den)).symm
         (PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)).symm h

theorem posLe_of_qLe {x y : PosQ} (h : qLe (qOfPos x) (qOfPos y)) : posLe x y :=
  nLe_rw (PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den))
         (PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)) h

theorem qOfPos_inv_cancel (x : PosQ) : qEq (qMul (qOfPos x) (qInvPos x)) qOne :=
  qEq_trans (qEq_symm (qOfPos_mul x (posInv x))) (qEq_of_posEq (posInv_cancel x))

theorem qInvPos_mul (a b : PosQ) : qEq (qInvPos (posMul a b)) (qMul (qInvPos a) (qInvPos b)) :=
  qOfPos_mul (posInv a) (posInv b)

theorem qInvPos_congr {a b : PosQ} (h : posEq a b) : qEq (qInvPos a) (qInvPos b) :=
  qEq_of_posEq ((nMul_comm a.den b.num).trans (h.symm.trans (nMul_comm b.den a.num).symm))

theorem posEq_trans {a b c : PosQ} (h1 : posEq a b) (h2 : posEq b c) : posEq a c :=
  nLe_antisymm
    (posLe_trans (posLe_of_eq h1) (posLe_of_eq h2))
    (posLe_trans (posLe_of_eq (posEq_symm h2)) (posLe_of_eq (posEq_symm h1)))

theorem posMul_congr {a a' b b' : PosQ} (ha : posEq a a') (hb : posEq b b') :
    posEq (posMul a b) (posMul a' b') :=
  nLe_antisymm
    (posLe_mul_le (posLe_of_eq ha) (posLe_of_eq hb))
    (posLe_mul_le (posLe_of_eq (posEq_symm ha)) (posLe_of_eq (posEq_symm hb)))

theorem posMul_one_left (a : PosQ) : posEq (posMul posOne a) a :=
  posEq_trans (posMul_comm posOne a) (posMul_one_right a)

theorem qNonneg_ofN (n : N) : qNonneg (qOfN n) :=
  have h0 : PEq (nAdd (nMul .zero n1) (nMul .zero n1)) .zero := .refl
  have h1 : PEq (nAdd (nMul n n1) (nMul .zero n1)) n := nMul_one n
  nLe_rw h0.symm h1.symm (PExists.intro n (nZero_add n))

private theorem peqOfEq {α : Sort u} {a b : α} (h : Eq a b) : PEq a b :=
  match h with | rfl => .refl

private theorem zMul_n1_ofN (a : N) : PEq (nAdd (nMul a n1) (nMul .zero n1)) a :=
  nMul_one a

theorem qOfN_add (a b : N) : qEq (qOfN (nAdd a b)) (qAdd (qOfN a) (qOfN b)) :=
  have eL : PEq (nAdd (nMul (nAdd a b) n1) (nMul (nAdd (nMul .zero n1) (nMul .zero n1)) n1)) (nAdd a b) :=
    nMul_one (nAdd a b)
  have eR : PEq (nAdd (nMul (nAdd (nMul a n1) (nMul b n1)) n1) (nMul .zero n1)) (nAdd a b) :=
    (nMul_one _).trans ((PEq.congr (fun t => nAdd t (nMul b n1)) (nMul_one a)).trans (PEq.congr (nAdd a) (nMul_one b)))
  eL.trans eR.symm

theorem qOfN_mul (a b : N) : qEq (qOfN (nMul a b)) (qMul (qOfN a) (qOfN b)) :=
  have e0 : PEq (nAdd (nMul a .zero) (nMul .zero b)) .zero :=
    (nZero_add (nMul .zero b)).trans (nZero_mul b)
  have eL : PEq (nAdd (nMul (nMul a b) n1) (nMul (nAdd (nMul a .zero) (nMul .zero b)) n1)) (nMul a b) :=
    (PEq.congr (fun t => nAdd t _) (nMul_one (nMul a b))).trans
    (PEq.congr (nAdd (nMul a b)) ((PEq.congr (fun t => nMul t n1) e0).trans (nZero_mul n1)))
  have eR : PEq (nAdd (nMul (nAdd (nMul a b) .zero) n1) (nMul .zero n1)) (nMul a b) :=
    nMul_one (nMul a b)
  eL.trans eR.symm

theorem qOfN_succ (a : N) : qEq (qOfN (.succ a)) (qAdd (qOfN a) qOne) :=
  qOfN_add a n1

theorem qOfN_zero : qEq (qOfN .zero) qZero := qEq_refl qZero

theorem qOfPos_posOne : qEq (qOfPos posOne) qOne := qEq_refl qOne

theorem qInvPos_posOne : qEq (qInvPos posOne) qOne := qEq_refl qOne

theorem posPow_zero (a : PosQ) : posEq (posPow a .zero) posOne := posEq_refl posOne

theorem posPow_succ (a : PosQ) (k : N) : posEq (posPow a (.succ k)) (posMul (posPow a k) a) :=
  posEq_refl (posMul (posPow a k) a)

theorem qOfPos_posPow_zero (a : PosQ) : qEq (qOfPos (posPow a .zero)) qOne := qEq_refl qOne

theorem qOfPos_posPow_succ (a : PosQ) (k : N) :
    qEq (qOfPos (posPow a (.succ k))) (qOfPos (posMul (posPow a k) a)) :=
  qEq_refl (qOfPos (posMul (posPow a k) a))

theorem qInvPos_posPow_zero (a : PosQ) : qEq (qInvPos (posPow a .zero)) qOne := qEq_refl qOne

theorem qInvPos_posPow_succ (a : PosQ) (k : N) :
    qEq (qInvPos (posPow a (.succ k))) (qInvPos (posMul (posPow a k) a)) :=
  qEq_refl (qInvPos (posMul (posPow a k) a))

theorem qOfN_inj {a b : N} (h : qEq (qOfN a) (qOfN b)) : PEq a b :=
  (zMul_n1_ofN a).symm.trans (h.trans (zMul_n1_ofN b))

theorem qEq_of_peqN {a b : N} (h : PEq a b) : qEq (qOfN a) (qOfN b) :=
  match h with | .refl => qEq_refl (qOfN a)

theorem qLe_of_nLe {a b : N} (h : nLe a b) : qLe (qOfN a) (qOfN b) :=
  nLe_rw (zMul_n1_ofN a).symm (zMul_n1_ofN b).symm h

theorem nLe_of_qLe {a b : N} (h : qLe (qOfN a) (qOfN b)) : nLe a b :=
  nLe_rw (zMul_n1_ofN a) (zMul_n1_ofN b) h

theorem qLt_of_nLt {a b : N} (h : nLt a b) : qLt (qOfN a) (qOfN b) :=
  nLt_rw (zMul_n1_ofN a).symm (zMul_n1_ofN b).symm h

-- ============================================================================
-- 3. `qPosPart` & Constructive Decision Splitting (`nLeDec` / `qLeDec`)
-- ============================================================================

private theorem qPosPart_le_iff (x : Q) :
    PAnd (qNonneg x → nLe x.num.n x.num.p) (qLe x qZero → nLe x.num.p x.num.n) :=
  have e0L : PEq (nAdd (nMul .zero x.den) (nMul x.num.n n1)) x.num.n :=
    (PEq.congr (fun t => nAdd t (nMul x.num.n n1)) (nZero_mul x.den)).trans
    ((nZero_add _).trans (nMul_one x.num.n))
  have e0R : PEq (nAdd (nMul x.num.p n1) (nMul .zero x.den)) x.num.p :=
    (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.p)).trans
    (PEq.congr (nAdd x.num.p) (nZero_mul x.den))
  PAnd.intro
    (fun h => nLe_rw e0L e0R h)
    (fun h => nLe_rw e0R e0L h)

theorem qPosPart_eq_self {x : Q} (h : qNonneg x) : qEq (qPosPart x) x :=
  have hLe : nLe x.num.n x.num.p := (pAnd_left (qPosPart_le_iff x)) h
  match hb : nLeDec x.num.n x.num.p with
  | true =>
    have hP : PEq (qPosPart x) x :=
      PEq.congr (fun b => match b with | true => x | false => qZero) (peqOfEq hb)
    PEq.subst (P := fun y => qEq y x) hP.symm (qEq_refl x)
  | false =>
    PFalse.elim (nLt_irrefl (nLe_trans (nLeDec_false x.num.n x.num.p (peqOfEq hb)) hLe))

theorem qPosPart_eq_zero {x : Q} (h : qLe x qZero) : qEq (qPosPart x) qZero :=
  have hLe : nLe x.num.p x.num.n := (pAnd_right (qPosPart_le_iff x)) h
  match hb : nLeDec x.num.n x.num.p with
  | false =>
    have hP : PEq (qPosPart x) qZero :=
      PEq.congr (fun b => match b with | true => x | false => qZero) (peqOfEq hb)
    PEq.subst (P := fun y => qEq y qZero) hP.symm (qEq_refl qZero)
  | true =>
    have hEqNP : PEq x.num.n x.num.p := nLe_antisymm (nLeDec_true x.num.n x.num.p (peqOfEq hb)) hLe
    have hP : PEq (qPosPart x) x :=
      PEq.congr (fun b => match b with | true => x | false => qZero) (peqOfEq hb)
    have hXZ : qEq x qZero :=
      have e1 : PEq (nAdd (nMul x.num.p n1) (nMul .zero x.den)) x.num.p :=
        (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.p)).trans
        (PEq.congr (nAdd x.num.p) (nZero_mul x.den))
      have e2 : PEq (nAdd (nMul .zero x.den) (nMul x.num.n n1)) x.num.n :=
        (PEq.congr (fun t => nAdd t (nMul x.num.n n1)) (nZero_mul x.den)).trans
        ((nZero_add _).trans (nMul_one x.num.n))
      e1.trans (hEqNP.symm.trans e2.symm)
    PEq.subst (P := fun y => qEq y qZero) hP.symm hXZ

/-- Constructive boolean case-split on `nLeDec a b`: yields `true` with `nLe a b` or `false` with `nLt b a`. -/
theorem nLeDec_cases (a b : N) {P : Prop}
    (hT : PEq (nLeDec a b) true → nLe a b → P)
    (hF : PEq (nLeDec a b) false → nLt b a → P) : P :=
  match hb : nLeDec a b with
  | true => hT (peqOfEq hb) (nLeDec_true a b (peqOfEq hb))
  | false => hF (peqOfEq hb) (nLeDec_false a b (peqOfEq hb))

/-- Constructive boolean case-split on `qLeDec a b`: yields `true` with `qLe a b` or `false` with `qLt b a`. -/
theorem qLeDec_cases (a b : Q) {P : Prop}
    (hT : PEq (qLeDec a b) true → qLe a b → P)
    (hF : PEq (qLeDec a b) false → qLt b a → P) : P :=
  match hb : qLeDec a b with
  | true => hT (peqOfEq hb) (qLe_of_dec (peqOfEq hb))
  | false => hF (peqOfEq hb) (qLt_of_dec (peqOfEq hb))

/-- Constructive boolean case-split on `posLeDec a b`: yields `true` with `posLe a b` or `false` with `qLt (qOfPos b) (qOfPos a)`. -/
theorem posLeDec_cases (a b : PosQ) {P : Prop}
    (hT : PEq (posLeDec a b) true → posLe a b → P)
    (hF : PEq (posLeDec a b) false → qLt (qOfPos b) (qOfPos a) → P) : P :=
  match hb : posLeDec a b with
  | true => hT (peqOfEq hb) (nLeDec_true _ _ (peqOfEq hb))
  | false =>
    have hLt : nLt (nMul b.num a.den) (nMul a.num b.den) := nLeDec_false _ _ (peqOfEq hb)
    have eL : PEq (nAdd (nMul b.num a.den) (nMul .zero b.den)) (nMul b.num a.den) :=
      PEq.congr (nAdd (nMul b.num a.den)) (nZero_mul b.den)
    have eR : PEq (nAdd (nMul a.num b.den) (nMul .zero a.den)) (nMul a.num b.den) :=
      PEq.congr (nAdd (nMul a.num b.den)) (nZero_mul a.den)
    hF (peqOfEq hb) (nLt_rw eL.symm eR.symm hLt)

-- ============================================================================
-- 4. Wallet Height Combinators
-- ============================================================================

theorem heightLe_intro (W : WalletSystem) (detG0 : W.Coin) (A B : PosQ) (bound : W.Place → PosQ)
    {y : W.Place → W.Coin}
    (hA : posLe (W.archNorm detG0) A)
    (hLoc : (p : W.Place) → posLe (W.localNorm p (W.mulC detG0 (y p))) (bound p))
    (hProd : (L : PList W.Place) → posLe (prodPosQ (mapPosQ bound L)) B) :
    HeightLe W (posMul A B) y :=
  PExists.intro detG0 (PExists.intro A (PExists.intro bound
    (PAnd.intro hA (PAnd.intro hLoc (fun L => posLe_mul_le (posLe_refl A) (hProd L))))))

theorem heightLe_mono_eq (W : WalletSystem) {C : PosQ} {y y' : W.Place → W.Coin}
    (h : HeightLe W C y)
    (hLoc : (p : W.Place) → posLe (W.localNorm p (y' p)) (W.localNorm p (y p))) :
    HeightLe W C y' :=
  heightLe_mono W h (posLe_refl C) hLoc

end ToN
