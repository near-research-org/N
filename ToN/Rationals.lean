prelude
import ToN.Kernel

/-!
# Theory of N (`ToN`) — Standard Library: `Rationals` (`ToN/Rationals.lean`)

The scalar/division slice of the Kernel's 4D Hurwitz quaternions (`Q`, `PosQ`, `CQ`):
  - `Governed PosQ` (`Φ(x) = qOfPos x ≥ 0`) — immediately governed by the Kernel's Law
    (`=`, `≤`, `<`, `≥`, `>`, `≠`, `≰`, `≱`).
  - `Division : EquiCat` — the invertible groupoid subcategory on `PosQ` (`id = 1`, `∘ = *`,
    inverse = `/`, zero erasure).
  - Operator notations (`+`, `-`, `*`, `/`) on `Q` and `PosQ`, positive-part cutoff `qPosPart`,
    and exact scale cancellation `qMul_invPos_cancel`.
-/

namespace ToN

-- Arithmetic operators on `Q` and `PosQ`
instance : HAdd Q Q Q where hAdd := qAdd
instance : HSub Q Q Q where hSub := qSub
instance : HMul Q Q Q where hMul := qMul
instance : Neg Q where neg := qNeg
instance : HDiv Q PosQ Q where hDiv := qDivPos

instance : HAdd PosQ PosQ PosQ where hAdd := posAdd
instance : HMul PosQ PosQ PosQ where hMul := posMul
instance : HDiv PosQ PosQ PosQ where hDiv := posDiv

-- Constructive positive-rational decision
def posLeDec (a b : PosQ) : Bool :=
  nLeDec (nMul a.num b.den) (nMul b.num a.den)

theorem qMul_invPos_cancel (A : PosQ) : qEq (qMul (qOfPos A) (qInvPos A)) qOne :=
  have hPos : posEq (posMul A (posInv A)) posOne := posInv_cancel A
  qEq_trans (qEq_symm (qOfPos_mul A (posInv A))) (qEq_of_posEq hPos)

-- Hand `PosQ` to the Kernel's Law of Time (`Φ(x) = qOfPos x ≥ 0`)
instance : Governed PosQ where
  phi x := qOfPos x
  phi_nonneg x := qNonneg_ofPos x
  eq := posEq
  eq_of_peq h := match h with | .refl => .refl
  eq_symm h := posEq_symm h
  eq_trans h1 h2 :=
    nLe_antisymm
      (posLe_trans (posLe_of_eq h1) (posLe_of_eq h2))
      (posLe_trans (posLe_of_eq (posEq_symm h2)) (posLe_of_eq (posEq_symm h1)))
  eq_imp_phi h := qEq_of_posEq h

/-- Bridge between Kernel `posLe` and Law `Flow` (`≤`) on `PosQ`. -/
@[ton] theorem posFlow_of_posLe {a b : PosQ} (h : posLe a b) : a ≤ b :=
  have eL : PEq (nAdd (nMul a.num b.den) (nMul .zero a.den)) (nMul a.num b.den) :=
    PEq.congr (nAdd (nMul a.num b.den)) (nZero_mul a.den)
  have eR : PEq (nAdd (nMul b.num a.den) (nMul .zero b.den)) (nMul b.num a.den) :=
    PEq.congr (nAdd (nMul b.num a.den)) (nZero_mul b.den)
  qNonneg_sub_of_qLe (nLe_rw eL.symm eR.symm h)

theorem posLe_of_posFlow {a b : PosQ} (h : a ≤ b) : posLe a b :=
  have hQ : qLe (qOfPos a) (qOfPos b) := qLe_of_qNonneg_sub h
  have eL : PEq (nAdd (nMul a.num b.den) (nMul .zero a.den)) (nMul a.num b.den) :=
    PEq.congr (nAdd (nMul a.num b.den)) (nZero_mul a.den)
  have eR : PEq (nAdd (nMul b.num a.den) (nMul .zero b.den)) (nMul b.num a.den) :=
    PEq.congr (nAdd (nMul b.num a.den)) (nZero_mul b.den)
  nLe_rw eL eR hQ

/-- `PositiveRationals` as a category governed by the Law of Time (`EquiCat`). -/
def PositiveRationals : EquiCat := governedToEquiCat PosQ

/-- `Division` as the 1-object lossless groupoid subcategory on `PosQ` (`id = 1`, `∘ = *`, inverse = `/`). -/
def Division : EquiCat :=
  { Obj := OneObj
    State := fun _ => OneObj
    phi := fun _ => qZero
    phi_nonneg := fun _ => qLe_refl qZero
    Hom := fun _ _ => PosQ
    apply := fun _ s => s
    id := fun _ => posOne
    comp := fun g f => posMul f g
    id_apply := fun _ => .refl
    comp_apply := fun _ _ _ => .refl
    no_free_lunch := fun _ _ => qLe_refl qZero }

end ToN
