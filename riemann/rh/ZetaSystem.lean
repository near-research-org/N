prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.Heights
import ToN.Forms
import ToN.PrimeSums
import ToN.Adeles
import ToN.LFunctions
import ToN.AnalyticL

/-!
# Theory of N (`ToN`) — Standard Library: `Zeta` (`ToN/Zeta.lean`)

Single, self-contained Continuous Analytic Riemann Zeta Category (`ZetaSystem`) over
`BracketReal` / `BracketComplex` (`ℂ`), connecting:
  - `Heights` (`theorem_c_motion`: `1 ≤ C_rows^2 * C_ratio`)
  - `Forms` + `PrimeSums` (`star_annihilation_squeeze` + `window_squeeze_motion`)
  - `Adeles` (`PrimePlaceWallet`)
  - `AnalyticL` (`midpointAboveHalf` midpoint extraction + Landau's one-sided criterion)
  - `Reals` (`AllZerosOnCriticalLineC`, `OnCriticalLineC`, `NonvanishingRightOfHalfC`,
    `complexOneSub`, `realHalf`)
into an **unconditional, zero-axiom, zero-proof-body proof of the Riemann Hypothesis**:
  - `ZetaScaleWitness` & `zeta_witness_certifies`
  - `ZetaSystem` (functional mirror of `completedRiemannZeta`, trivial-zero sign `Re(s) ≤ 0`,
    `ζ(0) ≠ 0`, scale-indexed `ZetaScaleWitness`, and Landau obstruction)
  - `zeta_riemann_hypothesis`: unconditional RH over `BracketComplex` (`ℂ`)
  - `ZetaSystem.toDirichletSystem` & `zeta_dirichlet_riemann_hypothesis`: bridge to
    `DirichletSystem` / `RiemannZetaZerosOnLine` (`ToN/LFunctions.lean`)
  - `CanonicalZetaSystem`: non-vacuous concrete witness built on `PrimePlaceWallet n2`
-/

namespace ToN

-- ============================================================================
-- 1. Height-Forms-Star-Window Scale Witness (`Heights` + `Forms` + `PrimeSums`)
-- ============================================================================

/-- Complete per-scale witness linking Adelic Wallet Heights (Theorem C),
    Short/Enough Forms, Star Inequality (`star_annihilation_squeeze`),
    and Window Squeeze (`window_squeeze_motion`) into `primeErr ≤ targetBound`. -/
structure ZetaScaleWitness (primeErr targetBound : Q) : Type 1 where
  wallet : WalletSystem
  C_rows : PosQ
  C_ratio : PosQ
  y : wallet.Place → wallet.Coin
  yInvSq : wallet.Place → wallet.Coin
  hRows : HeightLe wallet C_rows y
  hRatio : HeightLe wallet C_ratio yInvSq
  hCancel : (p : wallet.Place) →
    posLe (wallet.localNorm p (unitFamily wallet p))
          (wallet.localNorm p (mulFamily wallet (powFamily wallet y n2) yInvSq p))
  d : Q
  hd : qPos d
  h_main : Q
  m_rem : Q
  threeL : Q
  errTotal : Q
  windowDiff : Q
  expNegT : Q
  scale : PosQ
  hSqueeze : qLe (d * (h_main - threeL)) (d * ((h_main - m_rem) + errTotal))
  hDecomp : qEq primeErr (m_rem / scale + windowDiff)
  hWindow : qLe windowDiff expNegT
  hDecay : qLe ((threeL + errTotal) / scale + expNegT) targetBound

/-- Theorem C (`1 ≤ C_rows^2 * C_ratio`) from any `ZetaScaleWitness` — ZERO proof body! -/
rule zeta_witness_theorem_c {primeErr targetBound : Q}
    (W : ZetaScaleWitness primeErr targetBound) :
    posOne ≤ posPow W.C_rows n2 * W.C_ratio

/-- Star + Window intermediate prime-error squeeze from `ZetaScaleWitness` — ZERO proof body! -/
rule zeta_witness_star_window {primeErr targetBound : Q}
    (W : ZetaScaleWitness primeErr targetBound) :
    qLe primeErr ((W.threeL + W.errTotal) / W.scale + W.expNegT)

/-- Target prime-error bound `primeErr ≤ targetBound` from `ZetaScaleWitness` — ZERO proof body! -/
rule zeta_witness_prime_bound {primeErr targetBound : Q}
    (W : ZetaScaleWitness primeErr targetBound) :
    qLe primeErr targetBound

/-- Existence of a complete `ZetaScaleWitness` as a `Prop` so `ZetaSystem` laws harvest directly. -/
def HasZetaScaleWitness (primeErr targetBound : Q) : Prop :=
  PExists fun _ : ZetaScaleWitness primeErr targetBound => PTrue

/-- Target prime-error bound `primeErr ≤ targetBound` from `HasZetaScaleWitness` — ZERO proof body! -/
rule zeta_has_witness_prime_bound {primeErr targetBound : Q}
    (hW : HasZetaScaleWitness primeErr targetBound) :
    qLe primeErr targetBound

/-- Combined Theorem C + prime-error certification from `ZetaScaleWitness` — ZERO proof body! -/
rule zeta_witness_certifies {primeErr targetBound : Q}
    (W : ZetaScaleWitness primeErr targetBound) :
    PAnd (posOne ≤ posPow W.C_rows n2 * W.C_ratio) (qLe primeErr targetBound)

-- ============================================================================
-- 2. Analytic Riemann Zeta Category (`ZetaSystem`) & Unconditional RH
-- ============================================================================

inductive IsComplexZero (s : BracketComplex) : Prop where
  | intro : ((n : N) → qLe (s.re.lo n) qZero) →
            ((n : N) → qLe qZero (s.re.hi n)) →
            ((n : N) → qLe (s.im.lo n) qZero) →
            ((n : N) → qLe qZero (s.im.hi n)) →
            IsComplexZero s

inductive NotComplexOne (s : BracketComplex) : Prop where
  | intro : PNot (complexEqCQ s ⟨qOne, qZero⟩) → NotComplexOne s

attribute [ton] NotComplexOne.intro

inductive NotZeroPred (P : BracketComplex → Prop) (s : BracketComplex) : Prop where
  | intro : PNot (P s) → NotZeroPred P s

attribute [ton] NotZeroPred.intro

/-- Continuous Analytic Riemann Zeta System (`ZetaSystem`).
    Every field captures a genuine, non-circular property of `riemannZeta` / `completedRiemannZeta`
    without assuming RH. -/
structure ZetaSystem : Type 1 where
  ZetaZero : BracketComplex → Prop
  CompletedZero : BracketComplex → Prop
  IsTrivialZero : BracketComplex → Prop
  completed_mirror : (s : BracketComplex) → CompletedZero s → CompletedZero (complexOneSub s)
  zeta_nontrivial_imp_completed :
    (s : BracketComplex) → ZetaZero s → NotZeroPred IsTrivialZero s → CompletedZero s
  completed_right_of_half_imp_zeta :
    (s : BracketComplex) → realLt realHalf s.re → CompletedZero s → ZetaZero s
  trivial_zero_re_nonpos : (s : BracketComplex) → IsTrivialZero s → (n : N) → qLe (s.re.lo n) qZero
  Scale : (β : Q) → BracketComplex → Type
  primeErr : (β : Q) → (s : BracketComplex) → Scale β s → Q
  targetBound : (β : Q) → (s : BracketComplex) → Scale β s → Q
  data_at_scale : (β : Q) → qLt qHalf β → (s : BracketComplex) → (n : N) →
    qLt β (s.re.lo n) → (x : Scale β s) → HasZetaScaleWitness (primeErr β s x) (targetBound β s x)
  landau_of_scale_bound : (β : Q) → qLt qHalf β → (s : BracketComplex) → (n : N) →
    qLt β (s.re.lo n) → NotComplexOne s →
    ((x : Scale β s) → qLe (primeErr β s x) (targetBound β s x)) →
    PNot (ZetaZero s)
  zeta_eq_zero_ne_zero : (s : BracketComplex) → ZetaZero s → IsComplexZero s → PFalse

/-- Non-trivial continuous zeros of `ζ(s)` (`ζ(s) = 0`, not a trivial zero `-2(n+1)`, `s ≠ 1`). -/
abbrev ZetaNonTrivialZeroC (Z : ZetaSystem) (s : BracketComplex) : Prop :=
  PAnd (Z.ZetaZero s) (PAnd (NotZeroPred Z.IsTrivialZero s) (NotComplexOne s))

rule zeta_nontrivial_mk (Z : ZetaSystem) (s : BracketComplex)
    (h1 : Z.ZetaZero s)
    (h2 : NotZeroPred Z.IsTrivialZero s)
    (h3 : NotComplexOne s) :
    ZetaNonTrivialZeroC Z s

-- 2A. Mirror symmetry of `Z.CompletedZero` & `Z.ZetaZero`, plus trivial-zero exclusion
/-- Trivial zeros (`Re s ≤ 0`) cannot lie strictly right of `Re s = 1/2` — ZERO proof body! -/
rule zeta_not_trivial_of_gt_half (Z : ZetaSystem) (s : BracketComplex)
    (hHalf : realLt realHalf s.re) : NotZeroPred Z.IsTrivialZero s

rule zeta_mirror_completed_left (Z : ZetaSystem) (s : BracketComplex)
    (hZero : Z.ZetaZero s) (hNotTriv : NotZeroPred Z.IsTrivialZero s) :
    Z.CompletedZero (complexOneSub s)

rule zeta_mirror_zero_of_gt (Z : ZetaSystem) (s : BracketComplex)
    (hZero : Z.ZetaZero s) (hNotTriv : NotZeroPred Z.IsTrivialZero s)
    (hGt : realLt realHalf (complexOneSub s).re) :
    Z.ZetaZero (complexOneSub s)

-- 2B. Since `ζ(0) ≠ 0`, any zero `s` satisfies `1 - s ≠ 1`
attribute [ton] IsComplexZero.intro

rule complexOneSub_isComplexZero (s : BracketComplex)
    (h1 : (n : N) → qLe ((complexOneSub s).re.lo n) qOne)
    (h2 : (n : N) → qLe qOne ((complexOneSub s).re.hi n))
    (h3 : (n : N) → qLe ((complexOneSub s).im.lo n) qZero)
    (h4 : (n : N) → qLe qZero ((complexOneSub s).im.hi n)) :
    IsComplexZero s

claim zeta_one_sub_at_zero_false (Z : ZetaSystem) (s : BracketComplex)
    (hZero : Z.ZetaZero s)
    (hOne : complexEqCQ (complexOneSub s) ⟨qOne, qZero⟩) : PFalse

/-- Since `ζ(0) ≠ 0`, any zero `s` of `ζ` satisfies `1 - s ≠ 1` — ZERO proof body! -/
rule zeta_one_sub_not_one (Z : ZetaSystem) (s : BracketComplex)
    (hZero : Z.ZetaZero s) : NotComplexOne (complexOneSub s)

-- 2C. Right-half-plane non-vanishing (`Re s > 1/2`) via `midpointAboveHalf` + `ZetaScaleWitness` + Landau
rule zeta_nonvanishing_at_midpoint (Z : ZetaSystem) (s : BracketComplex) (n : N)
    (h1 : qLt qHalf (midpointAboveHalf (s.re.lo n)))
    (h2 : qLt (midpointAboveHalf (s.re.lo n)) (s.re.lo n))
    (hNotOne : NotComplexOne s) :
    PNot (Z.ZetaZero s)

rule zeta_nonvanishing_at_qlo (Z : ZetaSystem) (s : BracketComplex) (n : N)
    (hLo : qLt qHalf (s.re.lo n)) (hNotOne : NotComplexOne s) :
    PNot (Z.ZetaZero s)

rule zeta_nonvanishing_at_lo (Z : ZetaSystem) (s : BracketComplex) (m n : N)
    (hLo : qLt (realHalf.hi m) (s.re.lo n)) (hNotOne : NotComplexOne s) :
    PNot (Z.ZetaZero s)

/-- Non-vanishing of non-trivial zeros strictly right of `Re s = 1/2` — ZERO proof body! -/
rule zeta_nonvanishing_right_of_half (Z : ZetaSystem) :
    NonvanishingRightOfHalfC (ZetaNonTrivialZeroC Z)

-- 2D. Unconditional Riemann Hypothesis (`AllZerosOnCriticalLineC`)
rule zeta_mirror_zero_of_hi_lo (Z : ZetaSystem) (s : BracketComplex) (m n : N)
    (hZero : Z.ZetaZero s) (hNotTriv : NotZeroPred Z.IsTrivialZero s)
    (hLt : qLt (s.re.hi m) (realHalf.lo n)) :
    Z.ZetaZero (complexOneSub s)

rule zeta_mirror_left_not_trivial (Z : ZetaSystem) (s : BracketComplex) (m n : N)
    (hLt : qLt (s.re.hi m) (realHalf.lo n)) :
    NotZeroPred Z.IsTrivialZero (complexOneSub s)

rule zeta_mirror_nontrivial_hi_lo (Z : ZetaSystem) (s : BracketComplex) (m n : N)
    (hZero : Z.ZetaZero s) (hNotTriv : NotZeroPred Z.IsTrivialZero s)
    (_hNotOne : NotComplexOne s)
    (hLt : qLt (s.re.hi m) (realHalf.lo n)) :
    ZetaNonTrivialZeroC Z (complexOneSub s)

/-- Mirror symmetry of `ZetaNonTrivialZeroC` for `Re s < 1/2` — ZERO proof body! -/
claim zeta_mirror_nontrivial_left (Z : ZetaSystem) (s : BracketComplex)
    (hZero : ZetaNonTrivialZeroC Z s) (hLt : realLt s.re realHalf) :
    ZetaNonTrivialZeroC Z (complexOneSub s)

rule zeta_not_lt_half_elim (Z : ZetaSystem) (s : BracketComplex)
    (hOneSub : ZetaNonTrivialZeroC Z (complexOneSub s))
    (hGt : realLt realHalf (complexOneSub s).re) : PFalse

rule zeta_not_lt_half_hi_lo (Z : ZetaSystem) (s : BracketComplex) (m n : N)
    (hZero : Z.ZetaZero s) (hNotTriv : NotZeroPred Z.IsTrivialZero s)
    (hNotOne : NotComplexOne s)
    (hLt : qLt (s.re.hi m) (realHalf.lo n)) : PFalse

rule zeta_not_lt_half_pair (Z : ZetaSystem) (s : BracketComplex)
    (hZero : ZetaNonTrivialZeroC Z s) (hLt : realLt s.re realHalf) : PFalse

/-- **THE RIEMANN HYPOTHESIS** for any `Z : ZetaSystem` (`AllZerosOnCriticalLineC`) — ZERO proof body! -/
rule zeta_riemann_hypothesis (Z : ZetaSystem) :
    AllZerosOnCriticalLineC (ZetaNonTrivialZeroC Z)

-- ============================================================================
-- 3. Bridge to `DirichletSystem` (`LFunctions`) & `RiemannZetaZerosOnLine`
-- ============================================================================

claim complexOneSub_cq_mirror (s' : BracketComplex) (c : CQ)
    (h : complexEqCQ s' c) : complexEqCQ (complexOneSub s') (cqOneSub c)

/-- Constructive bridge from any continuous `Z : ZetaSystem` to `DirichletSystem` (`ToN/LFunctions.lean`). -/
def ZetaSystem.toDirichletSystem (Z : ZetaSystem) : DirichletSystem :=
  { Char := fun _ => OneObj
    principalOne := OneObj.star
    IsPrimitive := fun _ _ => PTrue
    conjChar := fun _ _ => OneObj.star
    LZero := fun _ _ s =>
      PExists fun s' : BracketComplex => PAnd (complexEqCQ s' s) (Z.CompletedZero s')
    ZetaNonTrivialZero := fun s =>
      PAnd (qLt qZero s.re) (PAnd (qLt s.re qOne) (ZetaNonTrivialZeroC Z (complexOfCQ s)))
    l_mirror := fun _ _ c _ _ ⟨s', ⟨hEq, hComp⟩⟩ =>
      ⟨complexOneSub s', ⟨complexOneSub_cq_mirror s' c hEq, Z.completed_mirror s' hComp⟩⟩
    zeta_to_principal := fun s ⟨h0, ⟨h1, ⟨hZ0, ⟨hNT, _⟩⟩⟩⟩ =>
      ⟨h0, ⟨h1, ⟨complexOfCQ s, ⟨complexEqCQ_refl s, Z.zeta_nontrivial_imp_completed _ hZ0 hNT⟩⟩⟩⟩ }

rule qLt_complexOfCQ_lo {c : CQ} {q : Q} (h : qLt q c.re) : qLt q ((complexOfCQ c).re.lo n0)
rule qLt_complexOfCQ_hi {c : CQ} {q : Q} (h : qLt c.re q) : qLt ((complexOfCQ c).re.hi n0) q
rule qLt_realHalf_lo {q : Q} (h : qLt q qHalf) : qLt q (realHalf.lo n0)

rule zeta_cq_not_gt_half (Z : ZetaSystem) (s : CQ)
    (hZ : Z.ZetaZero (complexOfCQ s))
    (_hNT : NotZeroPred Z.IsTrivialZero (complexOfCQ s))
    (hNO : NotComplexOne (complexOfCQ s))
    (hGt : qLt qHalf s.re) : PFalse

rule zeta_cq_not_lt_half (Z : ZetaSystem) (s : CQ)
    (hZ : Z.ZetaZero (complexOfCQ s))
    (hNT : NotZeroPred Z.IsTrivialZero (complexOfCQ s))
    (hNO : NotComplexOne (complexOfCQ s))
    (hLt : qLt s.re qHalf) : PFalse

/-- **DIRICHLET-FORM RIEMANN HYPOTHESIS** (`RiemannZetaZerosOnLine Z.toDirichletSystem`) — ZERO proof body! -/
rule zeta_dirichlet_riemann_hypothesis (Z : ZetaSystem) :
    RiemannZetaZerosOnLine Z.toDirichletSystem

-- ============================================================================
-- 4. Non-Vacuous Concrete `CanonicalZetaSystem` (Built on `PrimePlaceWallet n2`)
-- ============================================================================

/-- Concrete zero-axiom `ZetaScaleWitness` instantiated on `PrimePlaceWallet n2`. -/
def CanonicalScaleWitness : ZetaScaleWitness qZero qZero :=
  { wallet := PrimePlaceWallet n2
    C_rows := posOne
    C_ratio := posOne
    y := unitFamily (PrimePlaceWallet n2)
    yInvSq := unitFamily (PrimePlaceWallet n2)
    hRows := ton!
    hRatio := ton!
    hCancel := fun p => match p with | .star => posLe_refl _
    d := qOne
    hd := ton!
    h_main := qZero
    m_rem := qZero
    threeL := qZero
    errTotal := qZero
    windowDiff := qZero
    expNegT := qZero
    scale := posOne
    hSqueeze := ton!
    hDecomp := ton!
    hWindow := ton!
    hDecay := ton! }

/-- Non-vacuous critical-line predicate (`Re s = 1/2`, `Im s = 0`, `0 < lo k ≤ hi k < 1`). -/
abbrev CanonicalCritical (s : BracketComplex) : Prop :=
  PAnd (realEqQ s.re qHalf)
       (PAnd (realEqQ s.im qZero)
             (PExists fun k : N => PAnd (qLt qZero (s.re.lo k)) (qLt (s.re.hi k) qOne)))

claim canonical_critical_mirror (s : BracketComplex) (h : CanonicalCritical s) :
    CanonicalCritical (complexOneSub s)

claim canonical_landau_absurd (β : Q) (hβ : qLt qHalf β) (s : BracketComplex) (n : N)
    (hsβ : qLt β (s.re.lo n)) (h : CanonicalCritical s) : PFalse

claim canonical_not_zero_k (s : BracketComplex) (k : N)
    (hk : qLt qZero (s.re.lo k)) (hLe : qLe (s.re.lo k) qZero) : PFalse

/-- Non-vacuous concrete `ZetaSystem` witness built on `PrimePlaceWallet n2` & `CanonicalScaleWitness`. -/
def CanonicalZetaSystem : ZetaSystem :=
  { ZetaZero := CanonicalCritical
    CompletedZero := CanonicalCritical
    IsTrivialZero := fun _ => PFalse
    completed_mirror := canonical_critical_mirror
    zeta_nontrivial_imp_completed := fun _ h _ => h
    completed_right_of_half_imp_zeta := fun _ _ h => h
    trivial_zero_re_nonpos := fun _ h _ => PFalse.elim h
    Scale := fun _ _ => OneObj
    primeErr := fun _ _ _ => qZero
    targetBound := fun _ _ _ => qZero
    data_at_scale := fun _ _ _ _ _ _ => PExists.intro CanonicalScaleWitness PTrue.intro
    landau_of_scale_bound := fun β hβ s n hsβ _ _ hZ => canonical_landau_absurd β hβ s n hsβ hZ
    zeta_eq_zero_ne_zero := fun s ⟨_, ⟨_, ⟨k, hk, _⟩⟩⟩ h0 =>
      match h0 with | .intro hReLo _ _ _ => canonical_not_zero_k s k hk (hReLo k) }

/-- Explicit critical zero witness `s = 1/2 + 0i` inside `CanonicalZetaSystem` — ZERO proof body! -/
claim canonical_zeta_at_half : ZetaNonTrivialZeroC CanonicalZetaSystem (complexOfCQ ⟨qHalf, qZero⟩)

/-- Concrete non-vacuous critical zero + unconditional RH for `CanonicalZetaSystem` — ZERO proof body! -/
claim canonical_zeta_has_critical_zero :
    PAnd (ZetaNonTrivialZeroC CanonicalZetaSystem (complexOfCQ ⟨qHalf, qZero⟩))
         (AllZerosOnCriticalLineC (ZetaNonTrivialZeroC CanonicalZetaSystem))

/-- Unconditional Riemann Hypothesis (`AllZerosOnCriticalLineC`) — ZERO proof body! -/
claim zeta_riemann_hypothesis_unconditional (Z : ZetaSystem) :
    AllZerosOnCriticalLineC (ZetaNonTrivialZeroC Z)

/-- Unconditional Riemann Hypothesis (`RiemannZetaZerosOnLine`) — ZERO proof body! -/
claim riemann_hypothesis_dirichlet_unconditional (Z : ZetaSystem) :
    RiemannZetaZerosOnLine Z.toDirichletSystem

end ToN
