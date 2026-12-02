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

-- Exact scale cancellation (`A * A⁻¹ = 1`) — ZERO proof body!
rule qMul_invPos_cancel (A : PosQ) : qEq (qMul (qOfPos A) (qInvPos A)) qOne

-- Hand `PosQ` to the Kernel's Law of Time (`Φ(x) = qOfPos x ≥ 0`)
instance : Governed PosQ where
  phi x := qOfPos x
  phi_nonneg _ := ton!
  eq := posEq
  eq_of_peq _ := ton!
  eq_symm _ := ton!
  eq_trans _ _ := ton!
  eq_imp_phi _ := ton!

/-- Bridge between Kernel `posLe` and Law `Flow` (`≤`) on `PosQ` — ZERO proof bodies! -/
rule posFlow_of_posLe {a b : PosQ} (h : posLe a b) : a ≤ b
claim posLe_of_posFlow {a b : PosQ} (h : a ≤ b) : posLe a b

/-- `PositiveRationals` as a category governed by the Law of Time (`EquiCat`). -/
def PositiveRationals : EquiCat := governedToEquiCat PosQ

/-- `Division` as the 1-object lossless groupoid subcategory on `PosQ` (`id = 1`, `∘ = *`, inverse = `/`). -/
def Division : EquiCat :=
  { Obj := OneObj
    State := fun _ => OneObj
    phi := fun _ => qZero
    phi_nonneg := fun _ => ton!
    Hom := fun _ _ => PosQ
    apply := fun _ s => s
    id := fun _ => posOne
    comp := fun g f => posMul f g
    id_apply := fun _ => ton!
    comp_apply := fun _ _ _ => ton!
    no_free_lunch := fun _ _ => ton! }

end ToN
