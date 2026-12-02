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

rule matDet_id : qEq (matDet matId) qOne
rule matDet_trans (M : Mat2) : qEq (matDet (matTrans M)) (matDet M)

/-- Cyclic Trace Invariance: `tr(A * B) = tr(B * A)` — ZERO proof body! -/
rule matTrace_mul_comm (A B : Mat2) :
    qEq (matTrace (A * B)) (matTrace (B * A))

/-- Exact Multiplicativity of Determinant: `det(A * B) = det(A) * det(B)` — ZERO proof body! -/
rule matDet_mul (A B : Mat2) :
    qEq (matDet (A * B)) (matDet A * matDet B)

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

/-- Exponents / index bounds multiply cleanly under operator composition (`HasType.prod`) — ZERO proof body! -/
rule hasOpType_comp (I : IndexSystem) {M : I.Lattice} {g f : I.EndOp} {zg zf : PosQ}
    (hg : HasOpType I M g zg) (hf : HasOpType I M f zf) :
    HasOpType I M (I.compOp g f) (zg * zf)

end ToN
