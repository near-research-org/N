prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.Euclidean4D
import ToN.GaugeMeasure

/-!
# Theory of N (`ToN`) — Standard Library: `HurwitzHaar` (`ToN/HurwitzHaar.lean`)

Pure Quaternionic Hurwitz 5-Design, Rational Cayley `S³` Parametrization, and Hurwitz–Hecke
Haar Equilibrium Integration (ZERO Mathlib measure theory, ZERO transcendental `exp`/`log`!):

1. **24 Hurwitz Units (`2T` Spherical 5-Design on `S³ ⊂ HQ`, scaled by `2` to exact integers)**:
   - Represents all 24 Hurwitz units `u ∈ 2T ⊂ S³` via their exact integer doubles `v = 2u ∈ ℤ⁴`
     (`‖v‖² = 4`): 8 axis vectors `(±2, 0, 0, 0)` + 16 half-integer doubles `(±1, ±1, ±1, ±1)`.
   - Proves exact 2nd- and 4th-moment `SO(4)` isotropy:
     - `∑_{v ∈ 2·2T} ‖v‖² = 96 = 24 · 4` (every unit has `‖u‖² = 1`),
     - `∑ v_x² = 24` (`avg(u_x²) = 24 / (24 · 4) = 1/4`),
     - `∑ v_x² v_w² = 16` (`avg(u_x² u_w²) = 16 / (24 · 16) = 1/24`),
     - `∑ v_x⁴ = 48` (`avg(u_x⁴) = 48 / (24 · 16) = 1/8 = 3 · avg(u_x² u_w²)`, exact 4th-order
       isotropy, which the 8-point cubic axis set fails!).
   - **Exact One-Loop Asymptotic Freedom Coefficient (`hurwitz24_one_loop_sum_eq_neg88`)**:
     on `v = 2u`, the 4D Yang–Mills one-loop angular symbol `4(u_x² - 4 u_x² u_w² - 1)` is
     identically `v_x² - v_x² v_w² - 4`; summing over all 24 Hurwitz units yields `-88 = 8 · (-11)`,
     so the exact 24-point average is `-88 / 24 = -11 / 3` (Gross–Wilczek–Politzer) in 24 integers!

2. **Rational Quaternionic Cayley Chart (`Im(HQ) → S³`)**:
   - `cayleyNum x y z = (1 - r², 2x, 2y, 2z)`, `cayleyDen x y z = 1 + r² > 0` (`r² = x² + y² + z²`).
   - Proves `‖cayleyNum‖² = (cayleyDen)²`, normalized `‖cayleyUnit‖² = 1`, and exact rational
     Wilson action `wilsonAction(cayleyUnit) = 2 r² / (1 + r²)` — purely algebraic, no `exp`/`log`!

3. **Hurwitz–Hecke Haar Equilibrium Integration (`HeckeHaarSystem G`) & `SU(2)` Root Embeddings**:
   - Defines left/right-invariant Haar expectation on any `CompactGaugeGroup` as the unique
     contractive equilibrium of rational Hecke averaging (`heckeErr k ≤ η^k`), proving exact
     left/right Haar invariance via Kernel Bernoulli annihilation (`Near.DiffSqBoundedBy`),
     plus `SU2RootEmbedding G` embedding `SpinFrame` (`SU(2)`) into arbitrary compact simple `G`.

ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

attribute [ton] Near.diffSqBoundedBy_decay_forces_eq

-- ============================================================================
-- 1. 24 Hurwitz Units (`2T` Spherical 5-Design in Exact Integer Coordinates `2u`)
-- ============================================================================

abbrev pos2 : PosQ := posAdd posOne posOne
abbrev pos3 : PosQ := posAdd pos2 posOne
abbrev pos4 : PosQ := posMul pos2 pos2
abbrev pos6 : PosQ := posAdd pos4 pos2
abbrev pos8 : PosQ := posMul pos4 pos2
abbrev pos11 : PosQ := posAdd pos8 pos3
abbrev pos16 : PosQ := posMul pos4 pos4
abbrev pos24 : PosQ := posMul pos4 pos6
abbrev pos32 : PosQ := posMul pos4 pos8
abbrev pos48 : PosQ := posMul pos6 pos8
abbrev pos88 : PosQ := posMul pos8 pos11
abbrev pos96 : PosQ := posMul pos4 pos24

/-- Balanced 8-term sum over the scaled cubic axis units `(±2, 0, 0, 0)` and permutations (`‖v‖² = 4`). -/
abbrev cubic8IntSum (f : HQ → Q) : Q :=
  ((f ⟨qTwo, qZero, qZero, qZero⟩ + f ⟨qNegTwo, qZero, qZero, qZero⟩) +
   (f ⟨qZero, qTwo, qZero, qZero⟩ + f ⟨qZero, qNegTwo, qZero, qZero⟩)) +
  ((f ⟨qZero, qZero, qTwo, qZero⟩ + f ⟨qZero, qZero, qNegTwo, qZero⟩) +
   (f ⟨qZero, qZero, qZero, qTwo⟩ + f ⟨qZero, qZero, qZero, qNegTwo⟩))

/-- Balanced 8-term sum over the 8 half-integer Hurwitz doubles with `w = +1` (`(1, ±1, ±1, ±1)`). -/
abbrev hurwitz8PosWIntSum (f : HQ → Q) : Q :=
  ((f ⟨qOne, qOne, qOne, qOne⟩ + f ⟨qOne, qOne, qOne, qNegOne⟩) +
   (f ⟨qOne, qOne, qNegOne, qOne⟩ + f ⟨qOne, qOne, qNegOne, qNegOne⟩)) +
  ((f ⟨qOne, qNegOne, qOne, qOne⟩ + f ⟨qOne, qNegOne, qOne, qNegOne⟩) +
   (f ⟨qOne, qNegOne, qNegOne, qOne⟩ + f ⟨qOne, qNegOne, qNegOne, qNegOne⟩))

/-- Balanced 8-term sum over the 8 half-integer Hurwitz doubles with `w = -1` (`(-1, ±1, ±1, ±1)`). -/
abbrev hurwitz8NegWIntSum (f : HQ → Q) : Q :=
  ((f ⟨qNegOne, qOne, qOne, qOne⟩ + f ⟨qNegOne, qOne, qOne, qNegOne⟩) +
   (f ⟨qNegOne, qOne, qNegOne, qOne⟩ + f ⟨qNegOne, qOne, qNegOne, qNegOne⟩)) +
  ((f ⟨qNegOne, qNegOne, qOne, qOne⟩ + f ⟨qNegOne, qNegOne, qOne, qNegOne⟩) +
   (f ⟨qNegOne, qNegOne, qNegOne, qOne⟩ + f ⟨qNegOne, qNegOne, qNegOne, qNegOne⟩))

/-- Exact balanced 24-point sum over the binary tetrahedral group `2T` in integer coordinates `v = 2u`. -/
abbrev hurwitz24IntSum (f : HQ → Q) : Q :=
  cubic8IntSum f + (hurwitz8PosWIntSum f + hurwitz8NegWIntSum f)

/-- Every one of the 24 scaled Hurwitz units has `‖2u‖² = 4`: total sum `24 · 4 = 96` — ZERO proof body! -/
claim hurwitz24_unit_norm_sum :
    qEq (hurwitz24IntSum hNormSq) (qOfPos pos96)

/-- 2nd-moment exact `SO(4)` isotropy on `2T`: `∑ (2u_x)² = 24` (`avg(u_x²) = 24 / (24 · 4) = 1/4`) — ZERO proof body! -/
claim hurwitz24_second_moment_x :
    qEq (hurwitz24IntSum fun v => qSq v.x) (qOfPos pos24)

/-- 2nd-moment exact `SO(4)` isotropy on `2T`: `∑ (2u_w)² = 24` (`avg(u_w²) = 1/4`) — ZERO proof body! -/
claim hurwitz24_second_moment_w :
    qEq (hurwitz24IntSum fun v => qSq v.w) (qOfPos pos24)

/-- Contrast: the 8-point cubic axis set FAILS 4th-order mixed isotropy (`∑_{cubic8} v_x² v_w² = 0`) — ZERO proof body! -/
claim cubic8_mixed_fourth_vanishes :
    qEq (cubic8IntSum fun v => qSq v.x * qSq v.w) qZero

/-- Mixed 4th-moment exact isotropy on `2T`: `∑ (2u_x)² (2u_w)² = 16` (`avg(u_x² u_w²) = 16 / (24 · 16) = 1/24`) — ZERO proof body! -/
claim hurwitz24_fourth_moment_mixed :
    qEq (hurwitz24IntSum fun v => qSq v.x * qSq v.w) (qOfPos pos16)

/-- Pure 4th-moment exact isotropy on `2T`: `∑ (2u_x)⁴ = 48 = 3 · 16` (`avg(u_x⁴) = 3 · avg(u_x² u_w²) = 1/8`) — ZERO proof body! -/
claim hurwitz24_fourth_moment_pure :
    qEq (hurwitz24IntSum fun v => qSq v.x * qSq v.x) (qOfPos pos48)

/-- 4D one-loop Yang–Mills angular integrand in integer `v = 2u` coordinates:
    `4((v_x/2)² - 4(v_x/2)²(v_w/2)² - 1) = v_x² - v_x² v_w² - 4`. -/
abbrev oneLoopAngularIntSymbol (v : HQ) : Q :=
  qSq v.x - qSq v.x * qSq v.w - qFour

/-- **Exact Gross–Wilczek–Politzer One-Loop Coefficient via 24 Hurwitz Units**:
    `∑_{v ∈ 2·2T} (v_x² - v_x² v_w² - 4) = 24 - 16 - 96 = -88 = 8 · (-11)`,
    so the exact 24-point spherical average is `-88 / 24 = -11 / 3` — ZERO proof body! -/
claim hurwitz24_one_loop_sum_eq_neg88 :
    qEq (hurwitz24IntSum oneLoopAngularIntSymbol) (qNeg (qOfPos pos88))

/-- Exact reduced factorization showing `-88 / 24 = -11 / 3` (`-88 = 8 · (-11)` and `24 = 8 · 3`) — ZERO proof body! -/
claim hurwitz24_one_loop_eleven_thirds_ratio :
    PAnd (qEq (qNeg (qOfPos pos88)) (qOfPos pos8 * qNeg (qOfPos pos11)))
         (qEq (qOfPos pos24) (qOfPos pos8 * qOfPos pos3))

-- ============================================================================
-- 2. Rational Quaternionic Cayley Chart (`Im(HQ) → S³ ⊂ HQ`, ZERO `exp`/`log`)
-- ============================================================================

/-- Squared norm of a pure imaginary tangent vector `v = (0, x, y, z) ∈ Im(HQ)`. -/
abbrev pureNormSq (x y z : Q) : Q :=
  qSq x + qSq y + qSq z

/-- Unnormalized quaternionic Cayley numerator `(1 - ‖v‖², 2x, 2y, 2z)`. -/
abbrev cayleyNum (x y z : Q) : HQ :=
  ⟨qOne - pureNormSq x y z, qTwo * x, qTwo * y, qTwo * z⟩

/-- Quaternionic Cayley denominator `1 + ‖v‖²` (strictly positive everywhere on `Q³`). -/
abbrev cayleyDen (x y z : Q) : Q :=
  qOne + pureNormSq x y z

/-- Normalized rational Cayley point on `S³` for any `d : PosQ` matching `1 + ‖v‖²`. -/
abbrev cayleyUnit (x y z : Q) (d : PosQ) : HQ :=
  ⟨(qOne - pureNormSq x y z) / d, (qTwo * x) / d, (qTwo * y) / d, (qTwo * z) / d⟩

/-- Pure imaginary squared norm is non-negative everywhere — ZERO proof body! -/
rule pureNormSq_nonneg (x y z : Q) :
    qNonneg (pureNormSq x y z)

/-- Helper: `qOfPos p + a > 0` for any `p : PosQ` and `a ≥ 0` — ZERO proof body! -/
rule qPos_ofPos_add_nonneg (p : PosQ) (a : Q) (ha : qNonneg a) :
    qPos (qAdd (qOfPos p) a)

/-- The Cayley denominator `1 + ‖v‖²` is strictly positive everywhere — ZERO proof body! -/
rule cayley_den_pos (x y z : Q) :
    qPos (qAdd (qOfPos posOne) (pureNormSq x y z))

/-- Exact polynomial identity `‖cayleyNum x y z‖² = (1 + ‖v‖²)²` — ZERO proof body! -/
rule cayley_norm_identity (x y z : Q) :
    qEq (hNormSq (cayleyNum x y z)) (qSq (cayleyDen x y z))

/-- Exact unnormalized Wilson action numerator: `(1 + ‖v‖²) - (1 - ‖v‖²) = 2‖v‖²` — ZERO proof body! -/
rule cayley_wilson_numerator (x y z : Q) :
    qEq (cayleyDen x y z - (cayleyNum x y z).w) (qTwo * pureNormSq x y z)

/-- Scaling a quaternion by `d⁻¹` scales its norm squared by `(d⁻¹)²` — ZERO proof body! -/
rule hNormSq_divPos (q : HQ) (d : PosQ) :
    qEq (hNormSq ⟨q.w / d, q.x / d, q.y / d, q.z / d⟩) (hNormSq q * qSq (qInvPos d))

/-- Exact rational subtraction with common denominator: `1 - a / d = (d - a) / d` — ZERO proof body! -/
rule qOne_sub_divPos (a : Q) (d : PosQ) :
    qEq (qOne - a / d) ((qOfPos d - a) / d)

/-- Dividing zero by any positive rational yields zero — ZERO proof body! -/
rule qDivPos_zero_left (a : Q) (d : PosQ) (ha : qEq a qZero) :
    qEq (a / d) qZero

/-- Division cancellation under equality: `d = x ⇒ x / d = 1` — ZERO proof body! -/
rule qDivPos_of_eq (x : Q) (d : PosQ) (hd : qEq (qOfPos d) x) :
    qEq (x / d) qOne

/-- Product of squares with inverse factors as `(x / d)²` — ZERO proof body! -/
rule qSq_divPos_eq (x : Q) (d : PosQ) :
    qEq (qSq x * qSq (qInvPos d)) (qSq (x / d))

/-- If `u = 1` then `u² = 1` — ZERO proof body! -/
rule qEq_one_imp_sq_one (u : Q) (hu : qEq u qOne) :
    qEq (qSq u) qOne

/-- Exact squared inverse cancellation: `d = x ⇒ x² · (d⁻¹)² = 1` — ZERO proof body! -/
rule qSq_mul_invPos_sq_cancel (x : Q) (d : PosQ) (hd : qEq (qOfPos d) x) :
    qEq (qSq x * qSq (qInvPos d)) qOne

/-- **Exact Rational Unit-Sphere Parametrization**: whenever `d = 1 + ‖v‖²`, `cayleyUnit x y z d`
    lies identically on `S³` (`‖u(v)‖² = 1`) — ZERO proof body! -/
rule cayleyUnit_is_unit (x y z : Q) (d : PosQ) (hd : qEq (qOfPos d) (cayleyDen x y z)) :
    qEq (hNormSq (cayleyUnit x y z d)) qOne

/-- **Exact Rational Wilson Action on the Cayley Chart**:
    `wilsonAction (cayleyUnit x y z d) = 2‖v‖² / (1 + ‖v‖²)` (pure quadratic near `0`, zero series!) — ZERO proof body! -/
rule cayleyUnit_wilson_action (x y z : Q) (d : PosQ) (hd : qEq (qOfPos d) (cayleyDen x y z)) :
    qEq (wilsonAction (cayleyUnit x y z d)) ((qTwo * pureNormSq x y z) / d)

-- ============================================================================
-- 3. Hurwitz–Hecke Haar Equilibrium Integration & `SU(2)` Root Embeddings
-- ============================================================================

/-- Contractive Hecke–Haar equilibrium integration system on a `CompactGaugeGroup G`:
    models Haar expectation `haar : (G.Elem → Q) → Q` as the invariant fixed point of a
    scale-indexed rational Hecke averaging flow (`heckeErr k → 0`), proving exact left/right
    Haar invariance via Kernel Bernoulli annihilation (`Near.DiffSqBoundedBy`). -/
structure HeckeHaarSystem (G : CompactGaugeGroup) : Type 1 where
  haar : (G.Elem → Q) → Q
  haar_const_one : qEq (haar (fun _ => qOne)) qOne
  haar_nonneg : (f : G.Elem → Q) → ((u : G.Elem) → qNonneg (f u)) → qNonneg (haar f)
  haar_mono : (f h : G.Elem → Q) → ((u : G.Elem) → qLe (f u) (h u)) → qLe (haar f) (haar h)
  heckeErr : N → Q
  heckeErr_nonneg : (k : N) → qNonneg (heckeErr k)
  left_inv_bounded : (g : G.Elem) → (f : G.Elem → Q) →
    Near.DiffSqBoundedBy (haar (fun u => f (G.mulG g u))) (haar f) heckeErr
  right_inv_bounded : (g : G.Elem) → (f : G.Elem → Q) →
    Near.DiffSqBoundedBy (haar (fun u => f (G.mulG u g))) (haar f) heckeErr

/-- Exponential Hecke–Ramanujan contraction rate (`heckeErr k ≤ η^k`, `0 < η < 1`, e.g. `η = 1/9` for `hecke3`). -/
def HasHeckeContraction {G : CompactGaugeGroup} (H : HeckeHaarSystem G) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((k : N) → qLe (H.heckeErr k) (qOfPos (posPow η k)))

/-- **Exact Left Haar Invariance** from contractive Hecke averaging — ZERO proof body! -/
rule hecke_haar_left_invariant {G : CompactGaugeGroup} (H : HeckeHaarSystem G)
    (hCon : HasHeckeContraction H) (g : G.Elem) (f : G.Elem → Q) :
    qEq (H.haar (fun u => f (G.mulG g u))) (H.haar f)

/-- **Exact Right Haar Invariance** from contractive Hecke averaging — ZERO proof body! -/
rule hecke_haar_right_invariant {G : CompactGaugeGroup} (H : HeckeHaarSystem G)
    (hCon : HasHeckeContraction H) (g : G.Elem) (f : G.Elem → Q) :
    qEq (H.haar (fun u => f (G.mulG u g))) (H.haar f)

/-- Embedding of an `SU(2)` root subgroup (`SpinFrame`) into any compact gauge group `G`,
    carrying the quaternionic Cayley chart and Wilson action into `G`. -/
structure SU2RootEmbedding (G : CompactGaugeGroup) : Type where
  embed : SpinFrame → G.Elem
  embed_id : PEq (embed spinFrame_id) G.oneG
  embed_mul : (u v : SpinFrame) → PEq (embed (spinFrame_comp u v)) (G.mulG (embed u) (embed v))
  embed_wilson_eq : (u : SpinFrame) → qEq (G.wilsonAct (embed u)) (wilsonAction u.g)

/-- Concrete identity `SU(2)` root embedding into `SU2GaugeGroup`. -/
def CanonicalSU2RootEmbedding : SU2RootEmbedding SU2GaugeGroup :=
  { embed := fun u => u
    embed_id := .refl
    embed_mul := fun _ _ => .refl
    embed_wilson_eq := fun _ => ton! }

/-- Concrete 1-element group witness proving `HeckeHaarSystem` is non-vacuous. -/
def TrivialGaugeGroup : CompactGaugeGroup :=
  { Elem := OneObj
    oneG := OneObj.star
    mulG := fun _ _ => OneObj.star
    invG := fun _ => OneObj.star
    commA := OneObj.star
    commB := OneObj.star
    lieDim := N.zero
    wilsonAct := fun _ => qZero
    wilsonAct_nonneg := fun _ => ton!
    wilsonAct_one := ton!
    IsSimple := PFalse
    IsAbelian := PTrue
    simple_comm_pos := fun h => PFalse.elim h
    abelian_comm_zero := fun _ _ _ => ton! }

/-- Exact Haar expectation on `TrivialGaugeGroup` (`haar f = f .star`). -/
def TrivialHeckeHaar : HeckeHaarSystem TrivialGaugeGroup :=
  { haar := fun f => f OneObj.star
    haar_const_one := ton!
    haar_nonneg := fun _ hf => hf OneObj.star
    haar_mono := fun _ _ hle => hle OneObj.star
    heckeErr := fun k => qOfPos (posPow posHalf k)
    heckeErr_nonneg := fun k => qNonneg_ofPos (posPow posHalf k)
    left_inv_bounded := fun _ f =>
      Near.DiffSqBoundedBy.intro (fun k =>
        qLe_trans (qLe_of_eq (qMul_congr (qAdd_neg_self (f OneObj.star)) (qAdd_neg_self (f OneObj.star))))
          (qLe_trans (qLe_of_eq (qMul_zero_left qZero)) (qNonneg_ofPos (posPow posHalf k))))
    right_inv_bounded := fun _ f =>
      Near.DiffSqBoundedBy.intro (fun k =>
        qLe_trans (qLe_of_eq (qMul_congr (qAdd_neg_self (f OneObj.star)) (qAdd_neg_self (f OneObj.star))))
          (qLe_trans (qLe_of_eq (qMul_zero_left qZero)) (qNonneg_ofPos (posPow posHalf k)))) }

end ToN
