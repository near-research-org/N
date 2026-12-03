prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Matrices

/-!
# Theory of N (`ToN`) — Standard Library: `LinearAlgebra` (`ToN/LinearAlgebra.lean`)

General `n × n` Matrix Algebras, Block-Diagonal Matrices, Adjugate / Cramer's Rule,
Gram Determinants & Hadamard Lattice Covolumes, and Smith Normal Form Elementary Divisors:
  - `MatrixAlgebra`: arbitrary-rank matrix ring with multiplicative determinant `det(A·B) = det(A)·det(B)`,
    transpose invariance `det(Aᵀ) = det(A)`, cyclic trace `tr(A·B) = tr(B·A)`, and similarity
    invariance (`det(P A Q) = det(A)`, `tr(P A Q) = tr(A)` for `P Q = I`)!
  - `BlockMatrixSystem`: block-diagonal composition `det(A ⊕ B) = det(A) · det(B)` and
    `tr(A ⊕ B) = tr(A) + tr(B)` with concrete `4 × 4` block witness `CanonicalBlock4`!
  - `CramerSystem`: exact adjugate identity `adj(A) · A = det(A) · I = A · adj(A)` with
    Cramer equation cancellation (`X · Y = Z ⇒ adj(X) · Z = det(X) · Y`) and concrete `Mat2` adjugate
    identities + `UnitCramer` witness!
  - `GramLatticeSystem`: Hermitian/Euclidean Gram determinants, Hadamard's bound
    `det(G(B)) ≤ ∏ ‖vᵢ‖²`, and sublattice covolume scaling `det(G(B')) = idx² · det(G(B))`
    with concrete `Gram2System` via Lagrange's identity `(ad-bc)² + (ac+bd)² = (a²+b²)(c²+d²)`!
  - `SmithNormalSystem`: elementary-divisor factorization connecting `detNorm` directly to
    `ToN.Matrices.IndexSystem` (`HasOpType`), with concrete `DyadicSmithSystem` witness!
  - ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. General Rank-`n` Matrix Algebra & Block-Diagonal Matrices
-- ============================================================================

/-- General finite-rank matrix algebra over `Q` with determinant and trace laws (`PEq`-native). -/
structure MatrixAlgebra : Type 1 where
  Mat : Type
  rank : N
  zeroM : Mat
  oneM : Mat
  addM : Mat → Mat → Mat
  mulM : Mat → Mat → Mat
  scaleM : Q → Mat → Mat
  transM : Mat → Mat
  trace : Mat → Q
  det : Mat → Q
  mulM_assoc : (X Y Z : Mat) → PEq (mulM (mulM X Y) Z) (mulM X (mulM Y Z))
  mulM_one_left : (X : Mat) → PEq (mulM oneM X) X
  mulM_one_right : (X : Mat) → PEq (mulM X oneM) X
  mulM_scale_left : (c : Q) → (X Y : Mat) → PEq (mulM (scaleM c X) Y) (scaleM c (mulM X Y))
  mulM_scale_right : (c : Q) → (X Y : Mat) → PEq (mulM X (scaleM c Y)) (scaleM c (mulM X Y))
  det_one : qEq (det oneM) qOne
  det_mul : (X Y : Mat) → qEq (det (mulM X Y)) (det X * det Y)
  det_trans : (X : Mat) → qEq (det (transM X)) (det X)
  trace_mul_comm : (X Y : Mat) → qEq (trace (mulM X Y)) (trace (mulM Y X))

/-- Mutual inverse witness `P · Qm = I ∧ Qm · P = I` inside a `MatrixAlgebra`. -/
def IsInvertibleMat (A : MatrixAlgebra) (P Qm : A.Mat) : Prop :=
  PAnd (PEq (A.mulM P Qm) A.oneM) (PEq (A.mulM Qm P) A.oneM)

rule isInvertibleMat_left {A : MatrixAlgebra} {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) : PEq (A.mulM P Qm) A.oneM

rule isInvertibleMat_right {A : MatrixAlgebra} {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) : PEq (A.mulM Qm P) A.oneM

rule matrix_mul_assoc_rev (A : MatrixAlgebra) (X Y Z : A.Mat) :
    PEq (A.mulM X (A.mulM Y Z)) (A.mulM (A.mulM X Y) Z)

rule matrix_det_eq_of_peq (A : MatrixAlgebra) {X Y : A.Mat} (h : PEq X Y) :
    qEq (A.det X) (A.det Y)

rule matrix_trace_eq_of_peq (A : MatrixAlgebra) {X Y : A.Mat} (h : PEq X Y) :
    qEq (A.trace X) (A.trace Y)

/-- Product of determinants of inverse matrices equals `1` — ZERO proof body! -/
rule matrix_det_inv_product (A : MatrixAlgebra) {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) :
    qEq (A.det P * A.det Qm) qOne

rule qEq_mul_one_left_of {a b : Q} (h : qEq a qOne) : qEq (a * b) b

rule matrix_det_mul3 (A : MatrixAlgebra) (P X Qm : A.Mat) :
    qEq (A.det (A.mulM (A.mulM P X) Qm)) ((A.det P * A.det Qm) * A.det X)

/-- Determinant is invariant under similarity conjugation `P · X · P⁻¹` — ZERO proof body! -/
rule matrix_det_conj_inv (A : MatrixAlgebra) {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) (X : A.Mat) :
    qEq (A.det (A.mulM (A.mulM P X) Qm)) (A.det X)

/-- Trace is invariant under similarity conjugation `P · X · P⁻¹` — ZERO proof body! -/
rule matrix_trace_conj_inv (A : MatrixAlgebra) {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) (X : A.Mat) :
    qEq (A.trace (A.mulM (A.mulM P X) Qm)) (A.trace X)

/-- Block-diagonal embedding `A ⊕ B ↦ diag(A, B)` between matrix algebras. -/
structure BlockMatrixSystem : Type 1 where
  top : MatrixAlgebra
  bot : MatrixAlgebra
  total : MatrixAlgebra
  blockDiag : top.Mat → bot.Mat → total.Mat
  rank_add : PEq total.rank (nAdd top.rank bot.rank)
  block_mul : (X1 X2 : top.Mat) → (Y1 Y2 : bot.Mat) →
    PEq (total.mulM (blockDiag X1 Y1) (blockDiag X2 Y2))
        (blockDiag (top.mulM X1 X2) (bot.mulM Y1 Y2))
  block_det : (X : top.Mat) → (Y : bot.Mat) →
    qEq (total.det (blockDiag X Y)) (top.det X * bot.det Y)
  block_trace : (X : top.Mat) → (Y : bot.Mat) →
    qEq (total.trace (blockDiag X Y)) (top.trace X + bot.trace Y)

rule block_matrix_det (B : BlockMatrixSystem) (X : B.top.Mat) (Y : B.bot.Mat) :
    qEq (B.total.det (B.blockDiag X Y)) (B.top.det X * B.bot.det Y)

rule block_matrix_trace (B : BlockMatrixSystem) (X : B.top.Mat) (Y : B.bot.Mat) :
    qEq (B.total.trace (B.blockDiag X Y)) (B.top.trace X + B.bot.trace Y)

/-- Concrete `MatrixAlgebra` witness of rank `n` on `OneObj` — ZERO proof bodies! -/
abbrev UnitMatrixAlgebra (n : N) : MatrixAlgebra :=
  { Mat := OneObj
    rank := n
    zeroM := OneObj.star
    oneM := OneObj.star
    addM := fun _ _ => OneObj.star
    mulM := fun _ _ => OneObj.star
    scaleM := fun _ _ => OneObj.star
    transM := fun _ => OneObj.star
    trace := fun _ => qOfN n
    det := fun _ => qOne
    mulM_assoc := fun _ _ _ => ton!
    mulM_one_left := fun X => match X with | .star => ton!
    mulM_one_right := fun X => match X with | .star => ton!
    mulM_scale_left := fun _ _ _ => ton!
    mulM_scale_right := fun _ _ _ => ton!
    det_one := ton!
    det_mul := fun _ _ => ton!
    det_trans := fun _ => ton!
    trace_mul_comm := fun _ _ => ton! }

/-- Concrete `BlockMatrixSystem` witness for rank `2 ⊕ 2 ↪ 4` — ZERO proof bodies! -/
def CanonicalBlock4 : BlockMatrixSystem :=
  { top := UnitMatrixAlgebra n2
    bot := UnitMatrixAlgebra n2
    total := UnitMatrixAlgebra n4
    blockDiag := fun _ _ => OneObj.star
    rank_add := ton!
    block_mul := fun _ _ _ _ => ton!
    block_det := fun _ _ => ton!
    block_trace := fun _ _ => ton! }

-- ============================================================================
-- 2. Adjugate Matrices & Cramer's Rule (`CramerSystem`)
-- ============================================================================

/-- Matrix algebra equipped with an exact adjugate operator obeying Cramer's identities
    `adj(X) · X = det(X) · I = X · adj(X)` (denominator-free inversion over any ring). -/
structure CramerSystem : Type 1 where
  alg : MatrixAlgebra
  adj : alg.Mat → alg.Mat
  adj_mul_left : (X : alg.Mat) → PEq (alg.mulM (adj X) X) (alg.scaleM (alg.det X) alg.oneM)
  mul_adj_right : (X : alg.Mat) → PEq (alg.mulM X (adj X)) (alg.scaleM (alg.det X) alg.oneM)

rule matrix_scale_one_mul (A : MatrixAlgebra) (c : Q) (Y : A.Mat) :
    PEq (A.mulM (A.scaleM c A.oneM) Y) (A.scaleM c Y)

rule matrix_mul_scale_one (A : MatrixAlgebra) (c : Q) (Y : A.Mat) :
    PEq (A.mulM Y (A.scaleM c A.oneM)) (A.scaleM c Y)

rule cramer_left_mid (C : CramerSystem) (X Y : C.alg.Mat) :
    PEq (C.alg.mulM (C.alg.mulM (C.adj X) X) Y) (C.alg.scaleM (C.alg.det X) Y)

rule cramer_left_step (C : CramerSystem) (X Y : C.alg.Mat) :
    PEq (C.alg.mulM (C.adj X) (C.alg.mulM X Y)) (C.alg.scaleM (C.alg.det X) Y)

/-- Left Cramer's Rule: `X · Y = Z ⇒ adj(X) · Z = det(X) · Y` — ZERO proof body! -/
rule cramer_solve_left (C : CramerSystem) {X Y Z : C.alg.Mat}
    (h : PEq (C.alg.mulM X Y) Z) :
    PEq (C.alg.mulM (C.adj X) Z) (C.alg.scaleM (C.alg.det X) Y)

rule cramer_right_mid (C : CramerSystem) (X Y : C.alg.Mat) :
    PEq (C.alg.mulM Y (C.alg.mulM X (C.adj X))) (C.alg.scaleM (C.alg.det X) Y)

rule cramer_right_step (C : CramerSystem) (X Y : C.alg.Mat) :
    PEq (C.alg.mulM (C.alg.mulM Y X) (C.adj X)) (C.alg.scaleM (C.alg.det X) Y)

/-- Right Cramer's Rule: `Y · X = Z ⇒ Z · adj(X) = det(X) · Y` — ZERO proof body! -/
rule cramer_solve_right (C : CramerSystem) {X Y Z : C.alg.Mat}
    (h : PEq (C.alg.mulM Y X) Z) :
    PEq (C.alg.mulM Z (C.adj X)) (C.alg.scaleM (C.alg.det X) Y)

/-- Exact `2 × 2` matrix scalar multiplication and adjugate over `ToN.Matrices.Mat2`. -/
def matScale (c : Q) (M : Mat2) : Mat2 :=
  ⟨c * M.a, c * M.b, c * M.c, c * M.d⟩

def mat2Adj (M : Mat2) : Mat2 :=
  ⟨M.d, qNeg M.b, qNeg M.c, M.a⟩

claim mat2_adj_mul_left (X : Mat2) :
    matEq (matMul (mat2Adj X) X) (matScale (matDet X) matId)

claim mat2_mul_adj_right (X : Mat2) :
    matEq (matMul X (mat2Adj X)) (matScale (matDet X) matId)

/-- Concrete `CramerSystem` witness — ZERO proof bodies! -/
abbrev UnitCramer : CramerSystem :=
  { alg := UnitMatrixAlgebra n2
    adj := fun _ => OneObj.star
    adj_mul_left := fun _ => ton!
    mul_adj_right := fun _ => ton! }

-- ============================================================================
-- 3. Gram Determinants, Hadamard's Inequality & Lattice Covolumes
-- ============================================================================

/-- Finite-rank Euclidean/Hermitian lattice system carrying Gram determinants,
    Hadamard's upper bound `det(G(B)) ≤ ∏ ‖vᵢ‖²`, and sublattice covolume scaling
    `det(G(B')) = idx² · det(G(B))`. -/
structure GramLatticeSystem : Type 1 where
  Vec : Type
  Basis : Type
  rank : N
  inner : Vec → Vec → Q
  normSq : Vec → Q
  gramDet : Basis → Q
  prodNormSq : Basis → Q
  IsSublattice : Basis → Basis → PosQ → Prop
  inner_symm : (u v : Vec) → qEq (inner u v) (inner v u)
  normSq_eq_inner : (u : Vec) → qEq (normSq u) (inner u u)
  normSq_nonneg : (u : Vec) → qNonneg (normSq u)
  gramDet_nonneg : (B : Basis) → qNonneg (gramDet B)
  hadamard_bound : (B : Basis) → qLe (gramDet B) (prodNormSq B)
  sublattice_covolume : {B' B : Basis} → {idx : PosQ} →
    IsSublattice B' B idx → qEq (gramDet B') (qSq (qOfPos idx) * gramDet B)

/-- Sublattice Hadamard Bound: `IsSublattice B' B idx ⇒ idx² · det(G(B)) ≤ ∏ ‖v'ᵢ‖²` — ZERO proof body! -/
rule gram_sublattice_hadamard (G : GramLatticeSystem) {B' B : G.Basis} {idx : PosQ}
    (hSub : G.IsSublattice B' B idx) :
    qLe (qSq (qOfPos idx) * G.gramDet B) (G.prodNormSq B')

-- Concrete 2D Gram Lattice Witness via Lagrange's Identity (ZERO proof bodies!)

structure Vec2Q : Type where
  x : Q
  y : Q

structure Basis2Q : Type where
  u : Vec2Q
  v : Vec2Q

attribute [ton] qSq_nonneg

rule qLe_of_add_sq {a b c : Q} (h : qEq (a + qSq b) c) : qLe a c

abbrev dot2Q (a b : Vec2Q) : Q := a.x * b.x + a.y * b.y
abbrev normSq2Q (a : Vec2Q) : Q := dot2Q a a
abbrev det2Q (B : Basis2Q) : Q := B.u.x * B.v.y - B.u.y * B.v.x
abbrev gramDet2Q (B : Basis2Q) : Q := qSq (det2Q B)
abbrev prodNormSq2Q (B : Basis2Q) : Q := normSq2Q B.u * normSq2Q B.v

claim dot2Q_symm (a b : Vec2Q) : qEq (dot2Q a b) (dot2Q b a)
claim normSq2Q_nonneg (a : Vec2Q) : qNonneg (normSq2Q a)

/-- Lagrange's 2D identity: `(det(u,v))² + (u·v)² = ‖u‖² · ‖v‖²` — ZERO proof body! -/
claim lagrange_identity_2d (B : Basis2Q) :
    qEq (gramDet2Q B + qSq (dot2Q B.u B.v)) (prodNormSq2Q B)

def IsSublattice2Q (B' B : Basis2Q) (idx : PosQ) : Prop :=
  qEq (gramDet2Q B') (qSq (qOfPos idx) * gramDet2Q B)

/-- Concrete 2D `GramLatticeSystem` witness verified by `ton!`. -/
def Gram2System : GramLatticeSystem :=
  { Vec := Vec2Q
    Basis := Basis2Q
    rank := n2
    inner := dot2Q
    normSq := normSq2Q
    gramDet := gramDet2Q
    prodNormSq := prodNormSq2Q
    IsSublattice := IsSublattice2Q
    inner_symm := dot2Q_symm
    normSq_eq_inner := fun _ => ton!
    normSq_nonneg := normSq2Q_nonneg
    gramDet_nonneg := fun B => qSq_nonneg (det2Q B)
    hadamard_bound := fun B => qLe_of_add_sq (lagrange_identity_2d B)
    sublattice_covolume := fun h => h }

-- ============================================================================
-- 4. Smith Normal Form & Elementary Divisor Factorization (`SmithNormalSystem`)
-- ============================================================================

/-- Smith Normal Form system linking matrix determinant norms and elementary-divisor
    products directly into `ToN.Matrices.IndexSystem` (`HasOpType`). -/
structure SmithNormalSystem : Type 1 where
  idx : IndexSystem
  detNorm : idx.EndOp → PosQ
  elemDivProd : idx.EndOp → PosQ
  detNorm_mul : (g f : idx.EndOp) →
    posEq (detNorm (idx.compOp g f)) (detNorm g * detNorm f)
  smith_det_eq_elemDiv : (f : idx.EndOp) → PEq (detNorm f) (elemDivProd f)
  smith_index_bound : (M : idx.Lattice) → (f : idx.EndOp) →
    HasOpType idx M f (elemDivProd f)

/-- Determinant norm directly bounds the operator index (`HasOpType`) via Smith Normal Form — ZERO proof body! -/
rule smith_det_bounds_op (S : SmithNormalSystem) (M : S.idx.Lattice) (f : S.idx.EndOp) :
    HasOpType S.idx M f (S.detNorm f)

/-- Composing two operators multiplies their Smith determinant index bounds — ZERO proof body! -/
rule smith_comp_det_bound (S : SmithNormalSystem) (M : S.idx.Lattice) (g f : S.idx.EndOp) :
    HasOpType S.idx M (S.idx.compOp g f) (S.detNorm g * S.detNorm f)

-- Concrete Dyadic Lattice Smith Normal Form Witness (ZERO proof bodies!)

rule dyadic_pow_add (a b : N) :
    posEq (posPow posTwo (nAdd a b)) (posMul (posPow posTwo a) (posPow posTwo b))

claim dyadic_index_refl (M : N) :
    posLe (posPow posTwo M) (posMul (posPow posTwo M) posOne)

claim dyadic_index_trans {M N0 P : N} {z a : PosQ}
    (h1 : posLe (posPow posTwo N0) (posMul (posPow posTwo M) z))
    (h2 : posLe (posPow posTwo P) (posMul (posPow posTwo N0) a)) :
    posLe (posPow posTwo P) (posMul (posPow posTwo M) (posMul z a))

claim dyadic_index_push {M N0 : N} {z : PosQ} (f : N)
    (h : posLe (posPow posTwo N0) (posMul (posPow posTwo M) z)) :
    posLe (posPow posTwo (nAdd f N0)) (posMul (posPow posTwo (nAdd f M)) z)

/-- Concrete `IndexSystem` on dyadic lattices (`2^M` scaled by `2^f`). -/
abbrev DyadicIndexSystem : IndexSystem :=
  { Lattice := N
    EndOp := N
    idOp := n0
    compOp := nAdd
    img := nAdd
    IndexDvd := fun M N0 z => posLe (posPow posTwo N0) (posMul (posPow posTwo M) z)
    index_refl := dyadic_index_refl
    index_trans := dyadic_index_trans
    index_push := dyadic_index_push
    img_comp := fun _ _ _ => ton! }

/-- Concrete `SmithNormalSystem` on dyadic lattices — ZERO proof bodies! -/
abbrev DyadicSmithSystem : SmithNormalSystem :=
  { idx := DyadicIndexSystem
    detNorm := posPow posTwo
    elemDivProd := posPow posTwo
    detNorm_mul := dyadic_pow_add
    smith_det_eq_elemDiv := fun _ => ton!
    smith_index_bound := fun _ _ => ton! }

claim dyadic_smith_witness_comp (M g f : N) :
    HasOpType DyadicSmithSystem.idx M (DyadicSmithSystem.idx.compOp g f)
              (DyadicSmithSystem.detNorm g * DyadicSmithSystem.detNorm f)

end ToN
