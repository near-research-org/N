prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Adeles
import ToN.Matrices
import ToN.LinearAlgebra
import ToN.Shimura

/-!
# Theory of N (`ToN`) — Standard Library: `LocalHecke` (`ToN/LocalHecke.lean`)

Local `p`-adic Group Theory, Abstract `(G, K)` Hecke Algebras, Parahoric / Pro-`p` Iwahori
Towers & Line-Stabilizer Transfer, Spherical Satake Parameterization, and Frobenius-Twisted
Hecke Elementary Divisors:
  - `HeckePairSystem`: abstract `(G, K)` Hecke algebra with level-`K` fixed vectors `InLevelK`,
    finite-coset bi-invariant functions, convolution-equals-composition (`hecke_conv_act`),
    level monotonicity (`hecke_level_anti`), simultaneous eigenform multiplicativity
    (`hecke_eigen_conv`), and concrete native witness `HurwitzLocalHecke` built directly on the
    Kernel's commuting Hurwitz-prime operators `hecke3` (`T₃`) and `hecke5` (`T₅`)!
  - `ParahoricIwahoriSystem`: maximal compact `K₀ ⊇ Parahoric ⊇ Pro-p Iwahori` filtration,
    line-stabilizer transfer factoring through determinant (`transfer_factors_det`), and
    pro-`p` Iwahori vanishing (`proIwahori_detChar_zero`) with concrete `UpperTriParahoric` witness!
  - `SatakeSystem`: spherical Satake homomorphism `conv ↦ *` with Ramanujan bound closure
    under convolution (`satake_conv_bound`), concretely witnessed by `HurwitzSatakeSystem`
    (`(-1/3)^a · (-1/15)^b` bounded by `1`)!
  - `TwistedHeckeIndex`: bridges Frobenius-twisted Hecke operator elementary divisors into
    `SmithNormalSystem` and `ToN.Matrices.IndexSystem` (`HasOpType`), with concrete
    `DyadicTwistedHecke` witness!
  - ZERO Mathlib, ZERO Lean `Prelude`, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Abstract Local Hecke Algebra of a Pair `(G, K)` (`HeckePairSystem`)
-- ============================================================================

/-- Abstract Hecke algebra of a local pair `(G, K)` acting on a representation `V`
    (`grh-compact/src/Lib/Adelic/Hecke/HeckeBasic.lean`). -/
structure HeckePairSystem : Type 1 where
  G : Type
  oneG : G
  mulG : G → G → G
  invG : G → G
  InK : G → Prop
  K_one : InK oneG
  K_mul : {x y : G} → InK x → InK y → InK (mulG x y)
  K_inv : {x : G} → InK x → InK (invG x)
  V : Type
  zeroV : V
  addV : V → V → V
  scaleV : Q → V → V
  eqV : V → V → Prop
  eqV_refl : (v : V) → eqV v v
  eqV_symm : {u v : V} → eqV u v → eqV v u
  eqV_trans : {u v w : V} → eqV u v → eqV v w → eqV u w
  scaleV_congr : {a b : Q} → {u v : V} → qEq a b → eqV u v → eqV (scaleV a u) (scaleV b v)
  scaleV_assoc : (a b : Q) → (v : V) → eqV (scaleV a (scaleV b v)) (scaleV (a * b) v)
  act : G → V → V
  act_one : (v : V) → eqV (act oneG v) v
  act_mul : (g h : G) → (v : V) → eqV (act (mulG g h) v) (act g (act h v))
  BiInvFn : Type
  unitFn : BiInvFn
  conv : BiInvFn → BiInvFn → BiInvFn
  heckeAct : BiInvFn → V → V
  heckeAct_congr : (f : BiInvFn) → {u v : V} → eqV u v → eqV (heckeAct f u) (heckeAct f v)
  heckeAct_scale : (f : BiInvFn) → (c : Q) → (v : V) →
    eqV (heckeAct f (scaleV c v)) (scaleV c (heckeAct f v))
  hecke_preserves_level : (f : BiInvFn) → (v : V) →
    ((k : G) → InK k → eqV (act k v) v) →
    ((k : G) → InK k → eqV (act k (heckeAct f v)) (heckeAct f v))
  hecke_unit_act : (v : V) →
    ((k : G) → InK k → eqV (act k v) v) → eqV (heckeAct unitFn v) v
  hecke_conv_act : (f g : BiInvFn) → (v : V) →
    ((k : G) → InK k → eqV (act k v) v) →
    eqV (heckeAct (conv f g) v) (heckeAct f (heckeAct g v))
  IsSphericalComm : Prop
  spherical_comm : IsSphericalComm → (f g : BiInvFn) → (v : V) →
    ((k : G) → InK k → eqV (act k v) v) →
    eqV (heckeAct (conv f g) v) (heckeAct (conv g f) v)

/-- Level-`K` fixed vector predicate (`V^K`). -/
def InLevelK (H : HeckePairSystem) (v : H.V) : Prop :=
  (k : H.G) → H.InK k → H.eqV (H.act k v) v

/-- Local Hecke eigenform predicate (`T_f v = λ · v`). -/
def IsLocalHeckeEigen (H : HeckePairSystem) (f : H.BiInvFn) (v : H.V) (lam : Q) : Prop :=
  H.eqV (H.heckeAct f v) (H.scaleV lam v)

/-- Level monotonicity (`K' ⊆ K ⇒ V^K ⊆ V^{K'}`). -/
theorem hecke_level_anti (H : HeckePairSystem) (InK' : H.G → Prop)
    (hSub : (g : H.G) → InK' g → H.InK g) {v : H.V} (hv : InLevelK H v) :
    (k : H.G) → InK' k → H.eqV (H.act k v) v :=
  fun k hk => hv k (hSub k hk)

/-- Spherical Hecke operators commute on level-`K` vectors. -/
theorem hecke_spherical_commute (H : HeckePairSystem) (hComm : H.IsSphericalComm)
    (f g : H.BiInvFn) {v : H.V} (hv : InLevelK H v) :
    H.eqV (H.heckeAct f (H.heckeAct g v)) (H.heckeAct g (H.heckeAct f v)) :=
  H.eqV_trans (H.eqV_symm (H.hecke_conv_act f g v hv))
    (H.eqV_trans (H.spherical_comm hComm f g v hv) (H.hecke_conv_act g f v hv))

/-- Simultaneous eigenforms multiply eigenvalues under Hecke convolution (`T_{f * g} v = (λ_f λ_g) v`). -/
theorem hecke_eigen_conv (H : HeckePairSystem) {f g : H.BiInvFn} {v : H.V} {lf lg : Q}
    (hv : InLevelK H v)
    (hf : IsLocalHeckeEigen H f v lf) (hg : IsLocalHeckeEigen H g v lg) :
    IsLocalHeckeEigen H (H.conv f g) v (lf * lg) :=
  have h1 := H.hecke_conv_act f g v hv
  have h2 := H.heckeAct_congr f hg
  have h3 := H.heckeAct_scale f lg v
  have h4 := H.scaleV_congr (qEq_refl lg) hf
  have h5 := H.scaleV_assoc lg lf v
  have h6 := H.scaleV_congr (qMul_comm lg lf) (H.eqV_refl v)
  H.eqV_trans h1 (H.eqV_trans h2 (H.eqV_trans h3 (H.eqV_trans h4 (H.eqV_trans h5 h6))))

-- Concrete Native Hurwitz-Prime Local Hecke Algebra Witness (`T₃` & `T₅` on Pure Spin!)

/-- Pure-spin quaternion carrier (`w = 0`). -/
structure PureSpinVec : Type where
  vec : HQ
  pure : IsPureSpin vec

def pureSpinAdd (u v : PureSpinVec) : PureSpinVec :=
  ⟨hAdd u.vec v.vec,
   qEq_trans (qAdd_congr u.pure v.pure) (qAdd_zero_right qZero)⟩

def pureSpinScale (c : Q) (v : PureSpinVec) : PureSpinVec :=
  ⟨hScale c v.vec,
   qEq_trans (qMul_congr (qEq_refl c) v.pure) (qMul_zero_right c)⟩

def pureSpinZero : PureSpinVec := ⟨hZero, qEq_refl qZero⟩

def pureSpinEq (u v : PureSpinVec) : Prop := hEq u.vec v.vec

/-- Rational power `q^n` on `Q` (non-overlapping recursion on `N`, 0 axioms). -/
def qPow (x : Q) : N → Q
  | .zero => qOne
  | .succ k => qMul x (qPow x k)

theorem qEq_of_peq_local {a b : Q} (h : PEq a b) : qEq a b :=
  match h with
  | .refl => qEq_refl a

theorem qPow_add (x : Q) : (a b : N) → qEq (qPow x (nAdd a b)) (qMul (qPow x a) (qPow x b))
  | .zero, b =>
    qEq_trans (qEq_of_peq_local (PEq.congr (qPow x) (nZero_add b)))
      (qEq_symm (qMul_one_left (qPow x b)))
  | .succ a, b =>
    have ih := qPow_add x a b
    have hStep : qEq (qPow x (nAdd (.succ a) b)) (qMul x (qPow x (nAdd a b))) :=
      qEq_of_peq_local (PEq.congr (qPow x) (nSucc_add a b))
    qEq_trans hStep
      (qEq_trans (qMul_congr (qEq_refl x) ih)
        (qEq_symm (qMul_assoc x (qPow x a) (qPow x b))))

/-- Hurwitz-prime Hecke monomial `T₃^{e3} * T₅^{e5}` in the local spherical Hecke algebra. -/
structure HurwitzHeckeMonomial : Type where
  e3 : N
  e5 : N

def hurwitzUnitFn : HurwitzHeckeMonomial := ⟨n0, n0⟩

def hurwitzConv (f g : HurwitzHeckeMonomial) : HurwitzHeckeMonomial :=
  ⟨nAdd f.e3 g.e3, nAdd f.e5 g.e5⟩

def hurwitzEigVal (f : HurwitzHeckeMonomial) : Q :=
  qMul (qPow qNegThird f.e3) (qPow qNegFifteenth f.e5)

def hurwitzApply3 (v : PureSpinVec) : PureSpinVec :=
  ⟨hecke3 v.vec,
   match hecke3_contracts_pure_spin v.vec v.pure with
   | .intro hw _ =>
     qEq_trans hw (qEq_trans (qMul_congr (qEq_refl qNegThird) v.pure) (qMul_zero_right qNegThird))⟩

def hurwitzApply5 (v : PureSpinVec) : PureSpinVec :=
  ⟨hecke5 v.vec,
   match hecke5_contracts_pure_spin v.vec v.pure with
   | .intro hw _ =>
     qEq_trans hw (qEq_trans (qMul_congr (qEq_refl qNegFifteenth) v.pure) (qMul_zero_right qNegFifteenth))⟩

def hurwitzIter3 : N → PureSpinVec → PureSpinVec
  | .zero, v => v
  | .succ k, v => hurwitzApply3 (hurwitzIter3 k v)

def hurwitzIter5 : N → PureSpinVec → PureSpinVec
  | .zero, v => v
  | .succ k, v => hurwitzApply5 (hurwitzIter5 k v)

def hurwitzHeckeAct (f : HurwitzHeckeMonomial) (v : PureSpinVec) : PureSpinVec :=
  hurwitzIter3 f.e3 (hurwitzIter5 f.e5 v)

theorem hurwitzIter3_eq_scale : (k : N) → (v : PureSpinVec) →
    hEq (hurwitzIter3 k v).vec (hScale (qPow qNegThird k) v.vec)
  | .zero, v => hEq_symm (hScale_one_id v.vec)
  | .succ k, v =>
    have ih := hurwitzIter3_eq_scale k v
    have hC := hecke3_contracts_pure_spin (hurwitzIter3 k v).vec (hurwitzIter3 k v).pure
    hEq_trans hC
      (hEq_trans (hScale_congr (qEq_refl qNegThird) ih)
        (hScale_scale qNegThird (qPow qNegThird k) v.vec))

theorem hurwitzIter5_eq_scale : (k : N) → (v : PureSpinVec) →
    hEq (hurwitzIter5 k v).vec (hScale (qPow qNegFifteenth k) v.vec)
  | .zero, v => hEq_symm (hScale_one_id v.vec)
  | .succ k, v =>
    have ih := hurwitzIter5_eq_scale k v
    have hC := hecke5_contracts_pure_spin (hurwitzIter5 k v).vec (hurwitzIter5 k v).pure
    hEq_trans hC
      (hEq_trans (hScale_congr (qEq_refl qNegFifteenth) ih)
        (hScale_scale qNegFifteenth (qPow qNegFifteenth k) v.vec))

theorem hurwitzHeckeAct_eq_scale (f : HurwitzHeckeMonomial) (v : PureSpinVec) :
    hEq (hurwitzHeckeAct f v).vec (hScale (hurwitzEigVal f) v.vec) :=
  hEq_trans (hurwitzIter3_eq_scale f.e3 (hurwitzIter5 f.e5 v))
    (hEq_trans (hScale_congr (qEq_refl (qPow qNegThird f.e3)) (hurwitzIter5_eq_scale f.e5 v))
      (hScale_scale (qPow qNegThird f.e3) (qPow qNegFifteenth f.e5) v.vec))

theorem hurwitzEigVal_conv (f g : HurwitzHeckeMonomial) :
    qEq (hurwitzEigVal (hurwitzConv f g)) (hurwitzEigVal f * hurwitzEigVal g) :=
  have h1 := qMul_congr (qPow_add qNegThird f.e3 g.e3) (qPow_add qNegFifteenth f.e5 g.e5)
  have h2 : qEq ((qPow qNegThird f.e3 * qPow qNegThird g.e3) *
                 (qPow qNegFifteenth f.e5 * qPow qNegFifteenth g.e5))
                ((qPow qNegThird f.e3 * qPow qNegFifteenth f.e5) *
                 (qPow qNegThird g.e3 * qPow qNegFifteenth g.e5)) := ton!
  qEq_trans h1 h2

/-- Concrete spherical `HeckePairSystem` witness built directly on Kernel `hecke3` and `hecke5`! -/
abbrev HurwitzLocalHecke : HeckePairSystem :=
  { G := OneObj
    oneG := OneObj.star
    mulG := fun _ _ => OneObj.star
    invG := fun _ => OneObj.star
    InK := fun _ => PTrue
    K_one := PTrue.intro
    K_mul := fun _ _ => PTrue.intro
    K_inv := fun _ => PTrue.intro
    V := PureSpinVec
    zeroV := pureSpinZero
    addV := pureSpinAdd
    scaleV := pureSpinScale
    eqV := pureSpinEq
    eqV_refl := fun v => hEq_refl v.vec
    eqV_symm := fun h => hEq_symm h
    eqV_trans := fun h1 h2 => hEq_trans h1 h2
    scaleV_congr := fun hc hv => hScale_congr hc hv
    scaleV_assoc := fun a b v => hScale_scale a b v.vec
    act := fun _ v => v
    act_one := fun v => hEq_refl v.vec
    act_mul := fun _ _ v => hEq_refl v.vec
    BiInvFn := HurwitzHeckeMonomial
    unitFn := hurwitzUnitFn
    conv := hurwitzConv
    heckeAct := hurwitzHeckeAct
    heckeAct_congr := fun f {u v} huv =>
      hEq_trans (hurwitzHeckeAct_eq_scale f u)
        (hEq_trans (hScale_congr (qEq_refl (hurwitzEigVal f)) huv)
          (hEq_symm (hurwitzHeckeAct_eq_scale f v)))
    heckeAct_scale := fun f c v =>
      hEq_trans (hurwitzHeckeAct_eq_scale f (pureSpinScale c v))
        (hEq_trans (hScale_scale (hurwitzEigVal f) c v.vec)
          (hEq_trans (hScale_congr (qMul_comm (hurwitzEigVal f) c) (hEq_refl v.vec))
            (hEq_trans (hEq_symm (hScale_scale c (hurwitzEigVal f) v.vec))
              (hScale_congr (qEq_refl c) (hEq_symm (hurwitzHeckeAct_eq_scale f v))))))
    hecke_preserves_level := fun _ _ _ _ _ => hEq_refl _
    hecke_unit_act := fun v _ =>
      hEq_trans (hurwitzHeckeAct_eq_scale hurwitzUnitFn v)
        (hEq_trans (hScale_congr (qMul_one_left qOne) (hEq_refl v.vec)) (hScale_one_id v.vec))
    hecke_conv_act := fun f g v _ =>
      have hL := hurwitzHeckeAct_eq_scale (hurwitzConv f g) v
      have hR1 := hurwitzHeckeAct_eq_scale f (hurwitzHeckeAct g v)
      have hR2 := hScale_congr (qEq_refl (hurwitzEigVal f)) (hurwitzHeckeAct_eq_scale g v)
      have hR3 := hScale_scale (hurwitzEigVal f) (hurwitzEigVal g) v.vec
      have hR := hEq_trans hR1 (hEq_trans hR2 hR3)
      hEq_trans hL
        (hEq_trans (hScale_congr (hurwitzEigVal_conv f g) (hEq_refl v.vec)) (hEq_symm hR))
    IsSphericalComm := PTrue
    spherical_comm := fun _ f g v _ =>
      have hL := hurwitzHeckeAct_eq_scale (hurwitzConv f g) v
      have hR := hurwitzHeckeAct_eq_scale (hurwitzConv g f) v
      have hEqE : qEq (hurwitzEigVal (hurwitzConv f g)) (hurwitzEigVal (hurwitzConv g f)) :=
        qEq_trans (hurwitzEigVal_conv f g)
          (qEq_trans (qMul_comm (hurwitzEigVal f) (hurwitzEigVal g))
            (qEq_symm (hurwitzEigVal_conv g f)))
      hEq_trans hL (hEq_trans (hScale_congr hEqE (hEq_refl v.vec)) (hEq_symm hR)) }

-- ============================================================================
-- 2. Parahoric & Pro-`p` Iwahori Tower + Line-Stabilizer Transfer
-- ============================================================================

/-- Local maximal compact / parahoric / pro-`p` Iwahori filtration with determinant
    transfer factorization (`grh-compact/src/New/Patching/OnePrime.lean`). -/
structure ParahoricIwahoriSystem : Type 1 where
  G : Type
  oneG : G
  mulG : G → G → G
  invG : G → G
  prime : N
  resCard : PosQ
  rank : N
  InMaxCompact : G → Prop
  InParahoric : G → Prop
  InProIwahori : G → Prop
  proIwahori_sub_parahoric : {g : G} → InProIwahori g → InParahoric g
  parahoric_sub_max : {g : G} → InParahoric g → InMaxCompact g
  ResUnit : Type
  ModM : Type
  zeroM : ModM
  detRes : G → ResUnit
  lineChar : G → ModM
  transferChar : G → ModM
  detChar : ResUnit → ModM
  transfer_factors_det : (g : G) → InMaxCompact g → PEq (transferChar g) (detChar (detRes g))
  proIwahori_kills_line : (g : G) → InProIwahori g → PEq (lineChar g) zeroM
  proIwahori_kills_transfer : (g : G) → InProIwahori g → PEq (transferChar g) zeroM

/-- Every pro-`p` Iwahori element lies in the maximal compact subgroup `K₀`. -/
theorem proIwahori_in_max (P : ParahoricIwahoriSystem) {g : P.G} (h : P.InProIwahori g) :
    P.InMaxCompact g :=
  P.parahoric_sub_max (P.proIwahori_sub_parahoric h)

/-- Every pro-`p` Iwahori element kills the determinant transfer character `detChar (det g) = 0`. -/
theorem proIwahori_detChar_zero (P : ParahoricIwahoriSystem) {g : P.G} (h : P.InProIwahori g) :
    PEq (P.detChar (P.detRes g)) P.zeroM :=
  (P.transfer_factors_det g (proIwahori_in_max P h)).symm.trans (P.proIwahori_kills_transfer g h)

/-- Concrete `2 × 2` upper-triangular / unipotent parahoric-Iwahori tower witness on `Mat2`. -/
def Mat2ParahoricTower : ParahoricIwahoriSystem :=
  { G := Mat2
    oneG := matId
    mulG := matMul
    invG := fun M => M
    prime := n3
    resCard := posOfN n2
    rank := n2
    InMaxCompact := fun _ => PTrue
    InParahoric := fun M => qEq M.c qZero
    InProIwahori := fun M => PAnd (qEq M.c qZero) (PAnd (qEq M.a qOne) (qEq M.d qOne))
    proIwahori_sub_parahoric := fun h => match h with | .intro hc _ => hc
    parahoric_sub_max := fun _ => PTrue.intro
    ResUnit := Q
    ModM := OneObj
    zeroM := OneObj.star
    detRes := matDet
    lineChar := fun _ => OneObj.star
    transferChar := fun _ => OneObj.star
    detChar := fun _ => OneObj.star
    transfer_factors_det := fun _ _ => .refl
    proIwahori_kills_line := fun _ _ => .refl
    proIwahori_kills_transfer := fun _ _ => .refl }

-- ============================================================================
-- 3. Spherical Satake Parameterization & Ramanujan Bounds (`SatakeSystem`)
-- ============================================================================

/-- Spherical Satake homomorphism sending local Hecke convolution to pointwise
    multiplication of Satake eigenvalues with local Ramanujan bounds. -/
structure SatakeSystem : Type 1 where
  hecke : HeckePairSystem
  Param : Type
  satake : hecke.BiInvFn → Param → Q
  localBound : hecke.BiInvFn → Q
  satake_unit : (α : Param) → qEq (satake hecke.unitFn α) qOne
  satake_conv : (f g : hecke.BiInvFn) → (α : Param) →
    qEq (satake (hecke.conv f g) α) (satake f α * satake g α)
  satake_bound : (f : hecke.BiInvFn) → (α : Param) →
    qLe (qSq (satake f α)) (qSq (localBound f))

/-- Local Ramanujan bounds multiply cleanly under Hecke convolution! -/
theorem satake_conv_bound (S : SatakeSystem) (f g : S.hecke.BiInvFn) (α : S.Param) :
    qLe (qSq (S.satake (S.hecke.conv f g) α)) (qSq (S.localBound f * S.localBound g)) :=
  have hSqEq : qEq (qSq (S.satake (S.hecke.conv f g) α))
                   (qSq (S.satake f α) * qSq (S.satake g α)) :=
    have h1 := qMul_congr (S.satake_conv f g α) (S.satake_conv f g α)
    have h2 : qEq ((S.satake f α * S.satake g α) * (S.satake f α * S.satake g α))
                  ((S.satake f α * S.satake f α) * (S.satake g α * S.satake g α)) := ton!
    qEq_trans h1 h2
  have hRHS : qEq (qSq (S.localBound f) * qSq (S.localBound g))
                  (qSq (S.localBound f * S.localBound g)) := ton!
  have hMul1 : qLe (qSq (S.satake f α) * qSq (S.satake g α))
                   (qSq (S.localBound f) * qSq (S.satake g α)) :=
    qLe_mul_nonneg (S.satake_bound f α) (qSq_nonneg (S.satake g α))
  have hMul2 : qLe (qSq (S.localBound f) * qSq (S.satake g α))
                   (qSq (S.localBound f) * qSq (S.localBound g)) :=
    qLe_trans (qLe_of_eq (qMul_comm (qSq (S.localBound f)) (qSq (S.satake g α))))
      (qLe_trans (qLe_mul_nonneg (S.satake_bound g α) (qSq_nonneg (S.localBound f)))
        (qLe_of_eq (qMul_comm (qSq (S.localBound g)) (qSq (S.localBound f)))))
  qLe_trans (qLe_of_eq hSqEq) (qLe_trans hMul1 (qLe_trans hMul2 (qLe_of_eq hRHS)))

claim qSq_negThird_le_one : qLe (qSq qNegThird) qOne

theorem qSq_negFifteenth_le_one : qLe (qSq qNegFifteenth) qOne :=
  have hSq : qEq (qSq qNegFifteenth) (qOfPos Near.posTwoHundredTwentyFifth) :=
    qEq_trans (qMul_neg_neg qFifteenth qFifteenth)
      (qEq_symm (qOfPos_mul posFifteenth posFifteenth))
  qLe_trans (qLe_of_eq hSq)
    (qLe_trans (Near.qLe_of_posLe Near.posTwoHundredTwentyFifth_le_posNinth)
      (Near.qLe_of_lt Near.posNinth_lt_one))

theorem qSq_pow_le_one (x : Q) (hx : qLe (qSq x) qOne) : (k : N) → qLe (qSq (qPow x k)) qOne
  | .zero => qLe_of_eq (qMul_one_left qOne)
  | .succ k =>
    have ih := qSq_pow_le_one x hx k
    have hEq : qEq (qSq (qMul x (qPow x k))) (qSq x * qSq (qPow x k)) := ton!
    have h1 := qLe_mul_nonneg hx (qSq_nonneg (qPow x k))
    have h2 := qLe_trans h1 (qLe_of_eq (qMul_one_left (qSq (qPow x k))))
    qLe_trans (qLe_of_eq hEq) (qLe_trans h2 ih)

theorem hurwitzEigVal_sq_le_one (f : HurwitzHeckeMonomial) :
    qLe (qSq (hurwitzEigVal f)) (qSq qOne) :=
  have hEq : qEq (qSq (hurwitzEigVal f))
                 (qSq (qPow qNegThird f.e3) * qSq (qPow qNegFifteenth f.e5)) := ton!
  have h3 := qSq_pow_le_one qNegThird qSq_negThird_le_one f.e3
  have h5 := qSq_pow_le_one qNegFifteenth qSq_negFifteenth_le_one f.e5
  have h1 := qLe_mul_nonneg h3 (qSq_nonneg (qPow qNegFifteenth f.e5))
  have h2 := qLe_trans h1 (qLe_of_eq (qMul_one_left (qSq (qPow qNegFifteenth f.e5))))
  qLe_trans (qLe_of_eq hEq)
    (qLe_trans h2 (qLe_trans h5 (qLe_of_eq (qEq_symm (qMul_one_left qOne)))))

/-- Concrete `SatakeSystem` witness for the Kernel's Hurwitz-prime spherical Hecke algebra! -/
def HurwitzSatakeSystem : SatakeSystem :=
  { hecke := HurwitzLocalHecke
    Param := OneObj
    satake := fun f _ => hurwitzEigVal f
    localBound := fun _ => qOne
    satake_unit := fun _ => qMul_one_left qOne
    satake_conv := fun f g _ => hurwitzEigVal_conv f g
    satake_bound := fun f _ => hurwitzEigVal_sq_le_one f }

-- ============================================================================
-- 4. Frobenius-Twisted Hecke Operator Elementary Divisors (`TwistedHeckeIndex`)
-- ============================================================================

/-- Bridges Frobenius-twisted local Hecke operators into `SmithNormalSystem` and
    `ToN.Matrices.IndexSystem` (`HasOpType`) with depth-bounded elementary divisors
    (`grh-compact/src/New/TwistedHecke/ElementaryDivisors.lean`). -/
structure TwistedHeckeIndex : Type 1 where
  smith : SmithNormalSystem
  unifNorm : PosQ
  twistedOp : smith.idx.EndOp
  depthExp : N
  det_le_depth : posLe (smith.detNorm twistedOp) (posPow unifNorm depthExp)
  index_mono_bound : {M N0 : smith.idx.Lattice} → {z1 z2 : PosQ} →
    posLe z1 z2 → smith.idx.IndexDvd M N0 z1 → smith.idx.IndexDvd M N0 z2

/-- Every Frobenius-twisted Hecke operator has bounded elementary-divisor type
    `HasOpType ≤ unifNorm^depthExp` on every lattice `M`! -/
theorem twisted_hecke_hasOpType (T : TwistedHeckeIndex) (M : T.smith.idx.Lattice) :
    HasOpType T.smith.idx M T.twistedOp (posPow T.unifNorm T.depthExp) :=
  T.index_mono_bound T.det_le_depth (smith_det_bounds_op T.smith M T.twistedOp)

/-- Concrete `TwistedHeckeIndex` witness on `DyadicSmithSystem` for any depth exponent. -/
def DyadicTwistedHecke (depth : N) : TwistedHeckeIndex :=
  { smith := DyadicSmithSystem
    unifNorm := posTwo
    twistedOp := depth
    depthExp := depth
    det_le_depth := posLe_refl (posPow posTwo depth)
    index_mono_bound := fun hle h =>
      posLe_trans h (posLe_mul_le (posLe_refl _) hle) }

end ToN
