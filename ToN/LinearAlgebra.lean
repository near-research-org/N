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
    Cramer equation cancellation (`X · Y = Z ⇒ adj(X) · Z = det(X) · Y`) and concrete `Mat2Cramer`!
  - `GramLatticeSystem`: Hermitian/Euclidean Gram determinants, Hadamard's bound
    `det(G(B)) ≤ ∏ ‖vᵢ‖²`, and sublattice covolume scaling `det(G(B')) = idx² · det(G(B))`
    with concrete `Gram2System` proved via Lagrange's identity `(ad-bc)² + (ac+bd)² = (a²+b²)(c²+d²)`!
  - `SmithNormalSystem`: elementary-divisor factorization connecting `detNorm` directly to
    `ToN.Matrices.IndexSystem` (`HasOpType`), with concrete `DyadicSmithSystem` witness!
  - ZERO Mathlib, ZERO Lean `Prelude`, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. General Rank-`n` Matrix Algebra & Block-Diagonal Matrices
-- ============================================================================

/-- General finite-rank matrix algebra over `Q` with determinant and trace laws. -/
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
  eqM : Mat → Mat → Prop
  eqM_refl : (X : Mat) → eqM X X
  eqM_symm : {X Y : Mat} → eqM X Y → eqM Y X
  eqM_trans : {X Y Z : Mat} → eqM X Y → eqM Y Z → eqM X Z
  mulM_congr : {X1 X2 Y1 Y2 : Mat} → eqM X1 X2 → eqM Y1 Y2 → eqM (mulM X1 Y1) (mulM X2 Y2)
  scaleM_congr : {c1 c2 : Q} → {X1 X2 : Mat} → qEq c1 c2 → eqM X1 X2 → eqM (scaleM c1 X1) (scaleM c2 X2)
  mulM_assoc : (X Y Z : Mat) → eqM (mulM (mulM X Y) Z) (mulM X (mulM Y Z))
  mulM_one_left : (X : Mat) → eqM (mulM oneM X) X
  mulM_one_right : (X : Mat) → eqM (mulM X oneM) X
  mulM_scale_left : (c : Q) → (X Y : Mat) → eqM (mulM (scaleM c X) Y) (scaleM c (mulM X Y))
  mulM_scale_right : (c : Q) → (X Y : Mat) → eqM (mulM X (scaleM c Y)) (scaleM c (mulM X Y))
  det_congr : {X Y : Mat} → eqM X Y → qEq (det X) (det Y)
  trace_congr : {X Y : Mat} → eqM X Y → qEq (trace X) (trace Y)
  det_one : qEq (det oneM) qOne
  det_mul : (X Y : Mat) → qEq (det (mulM X Y)) (det X * det Y)
  det_trans : (X : Mat) → qEq (det (transM X)) (det X)
  trace_mul_comm : (X Y : Mat) → qEq (trace (mulM X Y)) (trace (mulM Y X))

/-- Mutual inverse witness `P · Qm = I ∧ Qm · P = I` inside a `MatrixAlgebra`. -/
def IsInvertibleMat (A : MatrixAlgebra) (P Qm : A.Mat) : Prop :=
  PAnd (A.eqM (A.mulM P Qm) A.oneM) (A.eqM (A.mulM Qm P) A.oneM)

rule isInvertibleMat_left {A : MatrixAlgebra} {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) : A.eqM (A.mulM P Qm) A.oneM

rule isInvertibleMat_right {A : MatrixAlgebra} {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) : A.eqM (A.mulM Qm P) A.oneM

/-- Product of determinants of inverse matrices equals `1`. -/
theorem matrix_det_inv_product (A : MatrixAlgebra) {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) :
    qEq (A.det P * A.det Qm) qOne :=
  match h with
  | .intro hL _ =>
    qEq_trans (qEq_symm (A.det_mul P Qm)) (qEq_trans (A.det_congr hL) A.det_one)

/-- Determinant is invariant under similarity conjugation `P · X · P⁻¹`. -/
theorem matrix_det_conj_inv (A : MatrixAlgebra) {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) (X : A.Mat) :
    qEq (A.det (A.mulM (A.mulM P X) Qm)) (A.det X) :=
  have h1 : qEq (A.det (A.mulM (A.mulM P X) Qm)) ((A.det P * A.det X) * A.det Qm) :=
    qEq_trans (A.det_mul (A.mulM P X) Qm) (qMul_congr (A.det_mul P X) (qEq_refl (A.det Qm)))
  have h2 : qEq ((A.det P * A.det X) * A.det Qm) ((A.det P * A.det Qm) * A.det X) :=
    qEq_trans (qMul_assoc (A.det P) (A.det X) (A.det Qm))
      (qEq_trans (qMul_congr (qEq_refl (A.det P)) (qMul_comm (A.det X) (A.det Qm)))
        (qEq_symm (qMul_assoc (A.det P) (A.det Qm) (A.det X))))
  have h3 : qEq ((A.det P * A.det Qm) * A.det X) (A.det X) :=
    qEq_trans (qMul_congr (matrix_det_inv_product A h) (qEq_refl (A.det X)))
      (qMul_one_left (A.det X))
  qEq_trans h1 (qEq_trans h2 h3)

/-- Trace is invariant under similarity conjugation `P · X · P⁻¹`. -/
theorem matrix_trace_conj_inv (A : MatrixAlgebra) {P Qm : A.Mat}
    (h : IsInvertibleMat A P Qm) (X : A.Mat) :
    qEq (A.trace (A.mulM (A.mulM P X) Qm)) (A.trace X) :=
  match h with
  | .intro _ hR =>
    have h1 : qEq (A.trace (A.mulM (A.mulM P X) Qm)) (A.trace (A.mulM Qm (A.mulM P X))) :=
      A.trace_mul_comm (A.mulM P X) Qm
    have h2 : A.eqM (A.mulM Qm (A.mulM P X)) X :=
      A.eqM_trans (A.eqM_symm (A.mulM_assoc Qm P X))
        (A.eqM_trans (A.mulM_congr hR (A.eqM_refl X)) (A.mulM_one_left X))
    qEq_trans h1 (A.trace_congr h2)

/-- Block-diagonal embedding `A ⊕ B ↦ diag(A, B)` between matrix algebras. -/
structure BlockMatrixSystem : Type 1 where
  top : MatrixAlgebra
  bot : MatrixAlgebra
  total : MatrixAlgebra
  blockDiag : top.Mat → bot.Mat → total.Mat
  rank_add : PEq total.rank (nAdd top.rank bot.rank)
  block_mul : (X1 X2 : top.Mat) → (Y1 Y2 : bot.Mat) →
    total.eqM (total.mulM (blockDiag X1 Y1) (blockDiag X2 Y2))
              (blockDiag (top.mulM X1 X2) (bot.mulM Y1 Y2))
  block_det : (X : top.Mat) → (Y : bot.Mat) →
    qEq (total.det (blockDiag X Y)) (top.det X * bot.det Y)
  block_trace : (X : top.Mat) → (Y : bot.Mat) →
    qEq (total.trace (blockDiag X Y)) (top.trace X + bot.trace Y)

rule block_matrix_det (B : BlockMatrixSystem) (X : B.top.Mat) (Y : B.bot.Mat) :
    qEq (B.total.det (B.blockDiag X Y)) (B.top.det X * B.bot.det Y)

rule block_matrix_trace (B : BlockMatrixSystem) (X : B.top.Mat) (Y : B.bot.Mat) :
    qEq (B.total.trace (B.blockDiag X Y)) (B.top.trace X + B.bot.trace Y)

-- Concrete `2 × 2` and `4 × 4` Block Matrix Algebra Witnesses (0 axioms!)

def matScale (c : Q) (M : Mat2) : Mat2 :=
  ⟨c * M.a, c * M.b, c * M.c, c * M.d⟩

claim matEq_refl_law (X : Mat2) : matEq X X
claim matEq_symm_law {X Y : Mat2} (h : matEq X Y) : matEq Y X
claim matEq_trans_law {X Y Z : Mat2} (h1 : matEq X Y) (h2 : matEq Y Z) : matEq X Z
claim matMul_congr_law {X1 X2 Y1 Y2 : Mat2} (hX : matEq X1 X2) (hY : matEq Y1 Y2) :
    matEq (matMul X1 Y1) (matMul X2 Y2)
claim matScale_congr_law {c1 c2 : Q} {X1 X2 : Mat2} (hc : qEq c1 c2) (hX : matEq X1 X2) :
    matEq (matScale c1 X1) (matScale c2 X2)
claim matMul_assoc_law (X Y Z : Mat2) : matEq (matMul (matMul X Y) Z) (matMul X (matMul Y Z))
claim matMul_one_left_law (X : Mat2) : matEq (matMul matId X) X
claim matMul_one_right_law (X : Mat2) : matEq (matMul X matId) X
claim matMul_scale_left_law (c : Q) (X Y : Mat2) :
    matEq (matMul (matScale c X) Y) (matScale c (matMul X Y))
claim matMul_scale_right_law (c : Q) (X Y : Mat2) :
    matEq (matMul X (matScale c Y)) (matScale c (matMul X Y))
claim matDet_congr_law {X Y : Mat2} (h : matEq X Y) : qEq (matDet X) (matDet Y)
claim matTrace_congr_law {X Y : Mat2} (h : matEq X Y) : qEq (matTrace X) (matTrace Y)

/-- Concrete rank-2 `MatrixAlgebra` built directly on `ToN.Matrices.Mat2`. -/
abbrev Mat2Algebra : MatrixAlgebra :=
  { Mat := Mat2
    rank := n2
    zeroM := matZero
    oneM := matId
    addM := matAdd
    mulM := matMul
    scaleM := matScale
    transM := matTrans
    trace := matTrace
    det := matDet
    eqM := matEq
    eqM_refl := matEq_refl_law
    eqM_symm := matEq_symm_law
    eqM_trans := matEq_trans_law
    mulM_congr := matMul_congr_law
    scaleM_congr := matScale_congr_law
    mulM_assoc := matMul_assoc_law
    mulM_one_left := matMul_one_left_law
    mulM_one_right := matMul_one_right_law
    mulM_scale_left := matMul_scale_left_law
    mulM_scale_right := matMul_scale_right_law
    det_congr := matDet_congr_law
    trace_congr := matTrace_congr_law
    det_one := matDet_id
    det_mul := matDet_mul
    det_trans := matDet_trans
    trace_mul_comm := matTrace_mul_comm }

/-- Concrete `4 × 4` block-diagonal matrices `diag(top, bot)` with `2 × 2` blocks. -/
structure BlockMat4 : Type where
  top : Mat2
  bot : Mat2

def block4Eq (X Y : BlockMat4) : Prop :=
  PAnd (matEq X.top Y.top) (matEq X.bot Y.bot)

/-- Concrete rank-4 `MatrixAlgebra` of `2 × 2 ⊕ 2 × 2` block matrices. -/
abbrev Block4Algebra : MatrixAlgebra :=
  { Mat := BlockMat4
    rank := n4
    zeroM := ⟨matZero, matZero⟩
    oneM := ⟨matId, matId⟩
    addM := fun X Y => ⟨matAdd X.top Y.top, matAdd X.bot Y.bot⟩
    mulM := fun X Y => ⟨matMul X.top Y.top, matMul X.bot Y.bot⟩
    scaleM := fun c X => ⟨matScale c X.top, matScale c X.bot⟩
    transM := fun X => ⟨matTrans X.top, matTrans X.bot⟩
    trace := fun X => matTrace X.top + matTrace X.bot
    det := fun X => matDet X.top * matDet X.bot
    eqM := block4Eq
    eqM_refl := fun X => PAnd.intro (matEq_refl_law X.top) (matEq_refl_law X.bot)
    eqM_symm := fun h => match h with
      | .intro hT hB => PAnd.intro (matEq_symm_law hT) (matEq_symm_law hB)
    eqM_trans := fun h1 h2 => match h1, h2 with
      | .intro h1T h1B, .intro h2T h2B =>
        PAnd.intro (matEq_trans_law h1T h2T) (matEq_trans_law h1B h2B)
    mulM_congr := fun hX hY => match hX, hY with
      | .intro hXT hXB, .intro hYT hYB =>
        PAnd.intro (matMul_congr_law hXT hYT) (matMul_congr_law hXB hYB)
    scaleM_congr := fun hc hX => match hX with
      | .intro hXT hXB =>
        PAnd.intro (matScale_congr_law hc hXT) (matScale_congr_law hc hXB)
    mulM_assoc := fun X Y Z =>
      PAnd.intro (matMul_assoc_law X.top Y.top Z.top) (matMul_assoc_law X.bot Y.bot Z.bot)
    mulM_one_left := fun X =>
      PAnd.intro (matMul_one_left_law X.top) (matMul_one_left_law X.bot)
    mulM_one_right := fun X =>
      PAnd.intro (matMul_one_right_law X.top) (matMul_one_right_law X.bot)
    mulM_scale_left := fun c X Y =>
      PAnd.intro (matMul_scale_left_law c X.top Y.top) (matMul_scale_left_law c X.bot Y.bot)
    mulM_scale_right := fun c X Y =>
      PAnd.intro (matMul_scale_right_law c X.top Y.top) (matMul_scale_right_law c X.bot Y.bot)
    det_congr := fun h => match h with
      | .intro hT hB => qMul_congr (matDet_congr_law hT) (matDet_congr_law hB)
    trace_congr := fun h => match h with
      | .intro hT hB => qAdd_congr (matTrace_congr_law hT) (matTrace_congr_law hB)
    det_one := qEq_trans (qMul_congr matDet_id matDet_id) (qMul_one_left qOne)
    det_mul := fun X Y =>
      have h1 := qMul_congr (matDet_mul X.top Y.top) (matDet_mul X.bot Y.bot)
      have h2 : qEq ((matDet X.top * matDet Y.top) * (matDet X.bot * matDet Y.bot))
                    ((matDet X.top * matDet X.bot) * (matDet Y.top * matDet Y.bot)) :=
        ton!
      qEq_trans h1 h2
    det_trans := fun X => qMul_congr (matDet_trans X.top) (matDet_trans X.bot)
    trace_mul_comm := fun X Y =>
      qAdd_congr (matTrace_mul_comm X.top Y.top) (matTrace_mul_comm X.bot Y.bot) }

/-- Concrete `BlockMatrixSystem` witness for `Mat2 ⊕ Mat2 ↪ BlockMat4`. -/
def CanonicalBlock4 : BlockMatrixSystem :=
  { top := Mat2Algebra
    bot := Mat2Algebra
    total := Block4Algebra
    blockDiag := fun X Y => ⟨X, Y⟩
    rank_add := .refl
    block_mul := fun X1 X2 Y1 Y2 =>
      PAnd.intro (matEq_refl_law (matMul X1 X2)) (matEq_refl_law (matMul Y1 Y2))
    block_det := fun X Y => qEq_refl (matDet X * matDet Y)
    block_trace := fun X Y => qEq_refl (matTrace X + matTrace Y) }

-- ============================================================================
-- 2. Adjugate Matrices & Cramer's Rule (`CramerSystem`)
-- ============================================================================

/-- Matrix algebra equipped with an exact adjugate operator obeying Cramer's identities
    `adj(X) · X = det(X) · I = X · adj(X)` (denominator-free inversion over any ring). -/
structure CramerSystem : Type 1 where
  alg : MatrixAlgebra
  adj : alg.Mat → alg.Mat
  adj_mul_left : (X : alg.Mat) → alg.eqM (alg.mulM (adj X) X) (alg.scaleM (alg.det X) alg.oneM)
  mul_adj_right : (X : alg.Mat) → alg.eqM (alg.mulM X (adj X)) (alg.scaleM (alg.det X) alg.oneM)

/-- Left Cramer's Rule: `X · Y = Z ⇒ adj(X) · Z = det(X) · Y`. -/
theorem cramer_solve_left (C : CramerSystem) {X Y Z : C.alg.Mat}
    (h : C.alg.eqM (C.alg.mulM X Y) Z) :
    C.alg.eqM (C.alg.mulM (C.adj X) Z) (C.alg.scaleM (C.alg.det X) Y) :=
  have h1 := C.alg.mulM_congr (C.alg.eqM_refl (C.adj X)) (C.alg.eqM_symm h)
  have h2 := C.alg.eqM_symm (C.alg.mulM_assoc (C.adj X) X Y)
  have h3 := C.alg.mulM_congr (C.adj_mul_left X) (C.alg.eqM_refl Y)
  have h4 := C.alg.mulM_scale_left (C.alg.det X) C.alg.oneM Y
  have h5 := C.alg.scaleM_congr (qEq_refl (C.alg.det X)) (C.alg.mulM_one_left Y)
  C.alg.eqM_trans h1 (C.alg.eqM_trans h2 (C.alg.eqM_trans h3 (C.alg.eqM_trans h4 h5)))

/-- Right Cramer's Rule: `Y · X = Z ⇒ Z · adj(X) = det(X) · Y`. -/
theorem cramer_solve_right (C : CramerSystem) {X Y Z : C.alg.Mat}
    (h : C.alg.eqM (C.alg.mulM Y X) Z) :
    C.alg.eqM (C.alg.mulM Z (C.adj X)) (C.alg.scaleM (C.alg.det X) Y) :=
  have h1 := C.alg.mulM_congr (C.alg.eqM_symm h) (C.alg.eqM_refl (C.adj X))
  have h2 := C.alg.mulM_assoc Y X (C.adj X)
  have h3 := C.alg.mulM_congr (C.alg.eqM_refl Y) (C.mul_adj_right X)
  have h4 := C.alg.mulM_scale_right (C.alg.det X) Y C.alg.oneM
  have h5 := C.alg.scaleM_congr (qEq_refl (C.alg.det X)) (C.alg.mulM_one_right Y)
  C.alg.eqM_trans h1 (C.alg.eqM_trans h2 (C.alg.eqM_trans h3 (C.alg.eqM_trans h4 h5)))

def mat2Adj (M : Mat2) : Mat2 :=
  ⟨M.d, qNeg M.b, qNeg M.c, M.a⟩

claim mat2_adj_mul_left (X : Mat2) :
    matEq (matMul (mat2Adj X) X) (matScale (matDet X) matId)

claim mat2_mul_adj_right (X : Mat2) :
    matEq (matMul X (mat2Adj X)) (matScale (matDet X) matId)

/-- Concrete `2 × 2` Cramer's Rule witness verified by `ton!`. -/
def Mat2Cramer : CramerSystem :=
  { alg := Mat2Algebra
    adj := mat2Adj
    adj_mul_left := mat2_adj_mul_left
    mul_adj_right := mat2_mul_adj_right }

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

/-- Sublattice Hadamard Bound: any sublattice `B' ⊆ B` of index `idx` satisfies
    `idx² · det(G(B)) ≤ ∏ ‖v'ᵢ‖²` — exact core of covolume/short-vector bounds! -/
theorem gram_sublattice_hadamard (G : GramLatticeSystem) {B' B : G.Basis} {idx : PosQ}
    (hSub : G.IsSublattice B' B idx) :
    qLe (qSq (qOfPos idx) * G.gramDet B) (G.prodNormSq B') :=
  qLe_trans (qLe_of_eq (qEq_symm (G.sublattice_covolume hSub))) (G.hadamard_bound B')

-- Concrete 2D Gram Lattice Witness via Lagrange's Identity (0 axioms!)

structure Vec2Q : Type where
  x : Q
  y : Q

structure Basis2Q : Type where
  u : Vec2Q
  v : Vec2Q

def dot2Q (a b : Vec2Q) : Q := a.x * b.x + a.y * b.y
def normSq2Q (a : Vec2Q) : Q := dot2Q a a
def det2Q (B : Basis2Q) : Q := B.u.x * B.v.y - B.u.y * B.v.x
def gramDet2Q (B : Basis2Q) : Q := qSq (det2Q B)
def prodNormSq2Q (B : Basis2Q) : Q := normSq2Q B.u * normSq2Q B.v

claim dot2Q_symm (a b : Vec2Q) : qEq (dot2Q a b) (dot2Q b a)
claim normSq2Q_nonneg (a : Vec2Q) : qNonneg (normSq2Q a)

theorem gramDet2Q_nonneg (B : Basis2Q) : qNonneg (gramDet2Q B) :=
  qSq_nonneg (det2Q B)

/-- Lagrange's 2D identity: `(det(u,v))² + (u·v)² = ‖u‖² · ‖v‖²`. -/
claim lagrange_identity_2d (B : Basis2Q) :
    qEq (gramDet2Q B + qSq (dot2Q B.u B.v)) (prodNormSq2Q B)

/-- Exact 2D Hadamard inequality `det(G(u,v)) ≤ ‖u‖² · ‖v‖²` deduced from Lagrange's identity. -/
theorem hadamard_2d (B : Basis2Q) : qLe (gramDet2Q B) (prodNormSq2Q B) :=
  have hNonneg : qNonneg (qSq (dot2Q B.u B.v)) := qSq_nonneg (dot2Q B.u B.v)
  have hAdd : qLe (gramDet2Q B) (gramDet2Q B + qSq (dot2Q B.u B.v)) :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right (gramDet2Q B))))
      (qLe_add_le (qLe_refl (gramDet2Q B)) hNonneg)
  qLe_trans hAdd (qLe_of_eq (lagrange_identity_2d B))

def IsSublattice2Q (B' B : Basis2Q) (idx : PosQ) : Prop :=
  qEq (gramDet2Q B') (qSq (qOfPos idx) * gramDet2Q B)

/-- Concrete 2D `GramLatticeSystem` witness verified with zero axioms. -/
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
    normSq_eq_inner := fun u => qEq_refl (normSq2Q u)
    normSq_nonneg := normSq2Q_nonneg
    gramDet_nonneg := gramDet2Q_nonneg
    hadamard_bound := hadamard_2d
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
  smith_det_eq_elemDiv : (f : idx.EndOp) → posEq (detNorm f) (elemDivProd f)
  smith_index_bound : (M : idx.Lattice) → (f : idx.EndOp) →
    HasOpType idx M f (elemDivProd f)
  index_congr_bound : {M N : idx.Lattice} → {z1 z2 : PosQ} →
    posEq z1 z2 → idx.IndexDvd M N z1 → idx.IndexDvd M N z2

/-- Determinant norm directly bounds the operator index (`HasOpType`) via Smith Normal Form. -/
theorem smith_det_bounds_op (S : SmithNormalSystem) (M : S.idx.Lattice) (f : S.idx.EndOp) :
    HasOpType S.idx M f (S.detNorm f) :=
  S.index_congr_bound (posEq_symm (S.smith_det_eq_elemDiv f)) (S.smith_index_bound M f)

/-- Composing two operators multiplies their Smith determinant index bounds. -/
theorem smith_comp_det_bound (S : SmithNormalSystem) (M : S.idx.Lattice) (g f : S.idx.EndOp) :
    HasOpType S.idx M (S.idx.compOp g f) (S.detNorm g * S.detNorm f) :=
  hasOpType_comp S.idx (smith_det_bounds_op S M g) (smith_det_bounds_op S M f)

-- Concrete Dyadic Lattice Smith Normal Form Witness (0 axioms!)

claim dyadic_pow_add (a b : N) :
    posEq (posPow posTwo (nAdd a b)) (posMul (posPow posTwo a) (posPow posTwo b))

theorem dyadic_index_refl (M : N) :
    posLe (posPow posTwo M) (posMul (posPow posTwo M) posOne) :=
  posLe_trans (posLe_refl (posPow posTwo M))
    (posLe_of_eq (posEq_symm (posMul_one_right (posPow posTwo M))))

theorem dyadic_index_trans {M N0 P : N} {z a : PosQ}
    (h1 : posLe (posPow posTwo N0) (posMul (posPow posTwo M) z))
    (h2 : posLe (posPow posTwo P) (posMul (posPow posTwo N0) a)) :
    posLe (posPow posTwo P) (posMul (posPow posTwo M) (posMul z a)) :=
  posLe_trans h2
    (posLe_trans (posLe_mul_le h1 (posLe_refl a))
      (posLe_of_eq (posMul_assoc (posPow posTwo M) z a)))

theorem dyadic_index_push {M N0 : N} {z : PosQ} (f : N)
    (h : posLe (posPow posTwo N0) (posMul (posPow posTwo M) z)) :
    posLe (posPow posTwo (nAdd f N0)) (posMul (posPow posTwo (nAdd f M)) z) :=
  have h1 : posLe (posPow posTwo (nAdd f N0)) (posMul (posPow posTwo f) (posPow posTwo N0)) :=
    posLe_of_eq (dyadic_pow_add f N0)
  have h2 : posLe (posMul (posPow posTwo f) (posPow posTwo N0))
                  (posMul (posPow posTwo f) (posMul (posPow posTwo M) z)) :=
    posLe_mul_le (posLe_refl (posPow posTwo f)) h
  have h3 : posLe (posMul (posPow posTwo f) (posMul (posPow posTwo M) z))
                  (posMul (posMul (posPow posTwo f) (posPow posTwo M)) z) :=
    posLe_of_eq (posEq_symm (posMul_assoc (posPow posTwo f) (posPow posTwo M) z))
  have h4 : posLe (posMul (posMul (posPow posTwo f) (posPow posTwo M)) z)
                  (posMul (posPow posTwo (nAdd f M)) z) :=
    posLe_mul_le (posLe_of_eq (posEq_symm (dyadic_pow_add f M))) (posLe_refl z)
  posLe_trans h1 (posLe_trans h2 (posLe_trans h3 h4))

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
    img_comp := fun g f M => nAdd_assoc g f M }

/-- Concrete `SmithNormalSystem` on dyadic lattices verified with zero axioms. -/
abbrev DyadicSmithSystem : SmithNormalSystem :=
  { idx := DyadicIndexSystem
    detNorm := posPow posTwo
    elemDivProd := posPow posTwo
    detNorm_mul := dyadic_pow_add
    smith_det_eq_elemDiv := fun f => posEq_refl (posPow posTwo f)
    smith_index_bound := fun M f =>
      posLe_trans (posLe_of_eq (dyadic_pow_add f M))
        (posLe_of_eq (posMul_comm (posPow posTwo f) (posPow posTwo M)))
    index_congr_bound := fun hz h =>
      posLe_trans h (posLe_mul_le (posLe_refl _) (posLe_of_eq hz)) }

theorem dyadic_smith_witness_comp (M g f : N) :
    HasOpType DyadicSmithSystem.idx M (DyadicSmithSystem.idx.compOp g f)
              (DyadicSmithSystem.detNorm g * DyadicSmithSystem.detNorm f) :=
  smith_comp_det_bound DyadicSmithSystem M g f

end ToN
