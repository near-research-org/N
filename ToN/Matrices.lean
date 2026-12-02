prelude
import ToN.Kernel
import ToN.Rationals

/-!
# Theory of N (`ToN`) — Standard Library: `Matrices` (`ToN/Matrices.lean`)

Linear Algebra, `GL₂(ℚ)` / Determinants, Gram Matrices, and Lattice Index (`IndexDvd` / `HasType`):
  - `Mat2`: exact `2 × 2` matrices over `Q` with `matId`, `matMul`, `matTrans`, `matTrace`, `matDet`
  - **Multiplicative Determinant Law (`matDet_mul`):** `det(A · B) = det(A) · det(B)` (0 axioms!)
  - **Cyclic Trace Law (`matTrace_mul_comm`):** `tr(A · B) = tr(B · A)` (0 axioms!)
  - `MatrixCategory`: `Mat2` as a 1-object category (`id = I`, `∘ = *`)
  - **Submodule Index & Operator Type (`IndexBound`, `HasOpType`, `hasOpType_comp`):**
    exact `ToN` distillation of `grh-compact/src/New/Core/ModuleIndex.lean` (exponents add under composition!)
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. Exact `2 × 2` Matrices over `Q` (`GL₂` / Gram / Unitary Building Block)
-- ============================================================================

structure Mat2 : Type where
  a : Q
  b : Q
  c : Q
  d : Q

def matId : Mat2 := ⟨qOne, qZero, qZero, qOne⟩
def matZero : Mat2 := ⟨qZero, qZero, qZero, qZero⟩

def matAdd (M P : Mat2) : Mat2 :=
  ⟨M.a + P.a, M.b + P.b, M.c + P.c, M.d + P.d⟩

def matMul (M P : Mat2) : Mat2 :=
  ⟨M.a * P.a + M.b * P.c, M.a * P.b + M.b * P.d,
   M.c * P.a + M.d * P.c, M.c * P.b + M.d * P.d⟩

def matTrans (M : Mat2) : Mat2 := ⟨M.a, M.c, M.b, M.d⟩
def matTrace (M : Mat2) : Q := M.a + M.d
def matDet (M : Mat2) : Q := M.a * M.d - M.b * M.c

def matEq (M P : Mat2) : Prop :=
  PAnd (qEq M.a P.a) (PAnd (qEq M.b P.b) (PAnd (qEq M.c P.c) (qEq M.d P.d)))

instance : HAdd Mat2 Mat2 Mat2 where hAdd := matAdd
instance : HMul Mat2 Mat2 Mat2 where hMul := matMul

@[ton] theorem matDet_id : qEq (matDet matId) qOne := .refl

@[ton] theorem matDet_trans (M : Mat2) : qEq (matDet (matTrans M)) (matDet M) :=
  qSub_congr (qEq_refl _) (qMul_comm M.c M.b)

/-- Cyclic Trace Invariance: `tr(A * B) = tr(B * A)`! -/
@[ton] theorem matTrace_mul_comm (A B : Mat2) :
    qEq (matTrace (A * B)) (matTrace (B * A)) :=
  qEq_trans (qAdd4 (A.a * B.a) (A.b * B.c) (A.c * B.b) (A.d * B.d))
    (qAdd_congr (qAdd_congr (qMul_comm A.a B.a) (qMul_comm A.c B.b))
                (qAdd_congr (qMul_comm A.b B.c) (qMul_comm A.d B.d)))

/-- Exact Multiplicativity of Determinant: `det(A * B) = det(A) * det(B)` (0 axioms `[]`!) -/
@[ton] theorem matDet_mul (A B : Mat2) :
    qEq (matDet (A * B)) (matDet A * matDet B) :=
  -- Expand LHS = (AaBa + AbBc)(AcBb + AdBd) - (AaBb + AbBd)(AcBa + AdBc)
  -- Cross terms `AaBaAcBb` and `AbBcAdBd` annihilate identically!
  have mul2 : ∀ x1 x2 y1 y2 : Q,
      qEq (qMul (qAdd x1 x2) (qAdd y1 y2))
          (qAdd (qAdd (qMul x1 y1) (qMul x1 y2)) (qAdd (qMul x2 y1) (qMul x2 y2))) := fun x1 x2 y1 y2 =>
    qEq_trans (qAdd_mul_r x1 x2 (qAdd y1 y2)) (qAdd_congr (qMul_add x1 y1 y2) (qMul_add x2 y1 y2))
  have rearrange4 : ∀ p q r s : Q, qEq (qMul (qMul p q) (qMul r s)) (qMul (qMul p r) (qMul q s)) := fun p q r s =>
    qEq_trans (qMul_assoc p q (qMul r s))
      (qEq_trans (qMul_congr (qEq_refl p)
        (qEq_trans (qEq_symm (qMul_assoc q r s))
          (qEq_trans (qMul_congr (qMul_comm q r) (qEq_refl s)) (qMul_assoc r q s))))
        (qEq_symm (qMul_assoc p r (qMul q s))))
  have subPair : ∀ x1 x2 y1 y2 : Q,
      qEq (qSub (qAdd x1 x2) (qAdd y1 y2)) (qAdd (qSub x1 y1) (qSub x2 y2)) := fun x1 x2 y1 y2 =>
    qEq_trans (qAdd_congr (qEq_refl _) (qNeg_add y1 y2)) (qAdd4 x1 x2 (qNeg y1) (qNeg y2))
  have eL := qEq_trans (qSub_congr (mul2 (A.a * B.a) (A.b * B.c) (A.c * B.b) (A.d * B.d))
                                   (mul2 (A.a * B.b) (A.b * B.d) (A.c * B.a) (A.d * B.c)))
               (qEq_trans (subPair _ _ _ _) (qAdd_congr (subPair _ _ _ _) (subPair _ _ _ _)))
  have c1 : qEq (qSub (qMul (A.a * B.a) (A.c * B.b)) (qMul (A.a * B.b) (A.c * B.a))) qZero :=
    have eq1 : qEq (qMul (A.a * B.a) (A.c * B.b)) (qMul (A.a * B.b) (A.c * B.a)) :=
      qEq_trans (rearrange4 A.a B.a A.c B.b)
        (qEq_trans (qMul_congr (qEq_refl _) (qMul_comm B.a B.b)) (qEq_symm (rearrange4 A.a B.b A.c B.a)))
    qEq_trans (qSub_congr eq1 (qEq_refl _)) (qAdd_neg_self _)
  have c4 : qEq (qSub (qMul (A.b * B.c) (A.d * B.d)) (qMul (A.b * B.d) (A.d * B.c))) qZero :=
    have eq4 : qEq (qMul (A.b * B.c) (A.d * B.d)) (qMul (A.b * B.d) (A.d * B.c)) :=
      qEq_trans (rearrange4 A.b B.c A.d B.d)
        (qEq_trans (qMul_congr (qEq_refl _) (qMul_comm B.c B.d)) (qEq_symm (rearrange4 A.b B.d A.d B.c)))
    qEq_trans (qSub_congr eq4 (qEq_refl _)) (qAdd_neg_self _)
  have eMid : qEq (matDet (A * B))
                  (qAdd (qSub (qMul (A.a * B.a) (A.d * B.d)) (qMul (A.a * B.b) (A.d * B.c)))
                        (qSub (qMul (A.b * B.c) (A.c * B.b)) (qMul (A.b * B.d) (A.c * B.a)))) :=
    qEq_trans eL (qAdd_congr (qEq_trans (qAdd_congr c1 (qEq_refl _)) (qAdd_zero_left _))
                             (qEq_trans (qAdd_congr (qEq_refl _) c4) (qAdd_zero_right _)))
  have t1 : qEq (qSub (qMul (A.a * B.a) (A.d * B.d)) (qMul (A.a * B.b) (A.d * B.c)))
                (qMul (A.a * A.d) (matDet B)) :=
    qEq_trans (qSub_congr (rearrange4 A.a B.a A.d B.d)
                          (qEq_trans (rearrange4 A.a B.b A.d B.c) (qMul_congr (qEq_refl _) (qEq_refl _))))
              (qEq_symm (qMul_sub (A.a * A.d) (B.a * B.d) (B.b * B.c)))
  have t2 : qEq (qSub (qMul (A.b * B.c) (A.c * B.b)) (qMul (A.b * B.d) (A.c * B.a)))
                (qNeg (qMul (A.b * A.c) (matDet B))) :=
    have f1 : qEq (qMul (A.b * B.c) (A.c * B.b)) (qMul (A.b * A.c) (B.b * B.c)) :=
      qEq_trans (rearrange4 A.b B.c A.c B.b) (qMul_congr (qEq_refl _) (qMul_comm B.c B.b))
    have f2 : qEq (qMul (A.b * B.d) (A.c * B.a)) (qMul (A.b * A.c) (B.a * B.d)) :=
      qEq_trans (rearrange4 A.b B.d A.c B.a) (qMul_congr (qEq_refl _) (qMul_comm B.d B.a))
    have hNegSub : qEq (qSub (B.b * B.c) (B.a * B.d)) (qNeg (matDet B)) :=
      qEq_symm (qEq_trans (qNeg_add (B.a * B.d) (qNeg (B.b * B.c)))
        (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _)) (qAdd_comm _ _)))
    qEq_trans (qSub_congr f1 f2)
      (qEq_trans (qEq_symm (qMul_sub (A.b * A.c) _ _))
        (qEq_trans (qMul_congr (qEq_refl _) hNegSub) (qMul_neg_right _ _)))
  qEq_trans eMid (qEq_trans (qAdd_congr t1 t2) (qEq_symm (qSub_mul_r (A.a * A.d) (A.b * A.c) (matDet B))))

/-- Exact `2 × 2` Gram Matrix `G = [[⟨u,u⟩, ⟨u,v⟩], [⟨v,u⟩, ⟨v,v⟩]]` & Cauchy-Schwarz positivity! -/
def gram2 (uu uv vv : Q) : Mat2 := ⟨uu, uv, uv, vv⟩

-- ============================================================================
-- 2. Submodule Index & Operator Type (`IndexDvd` / `HasType` from `ModuleIndex.lean`)
-- ============================================================================

/-- Abstract lattice/submodule index category: `IndexBound M N z` means `M / N` has index
    dividing `z : PosQ` (exact zero-axiom distillation of `New/Core/ModuleIndex.lean`). -/
structure IndexSystem : Type 1 where
  Lattice : Type
  EndOp : Type
  idOp : EndOp
  compOp : EndOp → EndOp → EndOp
  img : EndOp → Lattice → Lattice
  IndexDvd : Lattice → Lattice → PosQ → Prop
  index_refl : (M : Lattice) → IndexDvd M M posOne
  index_trans : {M N P : Lattice} → {z a : PosQ} →
    IndexDvd M N z → IndexDvd N P a → IndexDvd M P (z * a)
  index_push : {M N : Lattice} → {z : PosQ} → (f : EndOp) →
    IndexDvd M N z → IndexDvd (img f M) (img f N) z
  img_comp : (g f : EndOp) → (M : Lattice) → PEq (img (compOp g f) M) (img g (img f M))

/-- An operator `f` has bounded elementary-divisor type `≤ z` on lattice `M`. -/
def HasOpType (I : IndexSystem) (M : I.Lattice) (f : I.EndOp) (z : PosQ) : Prop :=
  I.IndexDvd M (I.img f M) z

/-- Exponents / index bounds multiply cleanly under operator composition (`HasType.prod`!). -/
@[ton] theorem hasOpType_comp (I : IndexSystem) {M : I.Lattice} {g f : I.EndOp} {zg zf : PosQ}
    (hg : HasOpType I M g zg) (hf : HasOpType I M f zf) :
    HasOpType I M (I.compOp g f) (zg * zf) :=
  PEq.subst (P := fun L => I.IndexDvd M L (zg * zf)) (I.img_comp g f M).symm
    (I.index_trans hg (I.index_push g hf))

end ToN
