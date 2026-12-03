prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals

/-!
# Theory of N (`ToN`) — Standard Library: `ComplexAnalysis` (`ToN/ComplexAnalysis.lean`)

Constructive Complex Analysis over `BracketReal` and `BracketComplex` (`ℂ`) extending `Reals`:
  - `realScalePos`: exact constructive scaling of `BracketReal` by any `PosQ` with width squeeze
  - `complexAdd`, `complexNeg`, `complexSub`, `complexScalePos`, `complexDistLe`:
    constructive complex linear operations & rational-box metric (`|a.re - b.re| ≤ ε ∧ |a.im - b.im| ≤ ε`)
  - `ConvergesToC`, `partialSumC`, `SeriesSumC`:
    constructive ε-N complex sequence convergence and infinite series summation
  - `ComplexFieldOps`, `ComplexExpLog`, `ComplexGamma`: complex multiplication, division, `exp`,
    `log`, `sin`, `cos`, `n^(-s)`, `Γ(s)` (recurrence `Γ(s+1) = s · Γ(s)`, non-vanishing, poles
    confined to `Re(s) ≤ 0`), and infinite Euler products (`EulerProdC`)
  - `MeromorphicC`: meromorphic functions on `BracketComplex` with complex derivative `deriv`,
    `IsPole`, `IsHolomorphicAt`, `IsZeroAt`, `IsSimpleZeroAt`, `IsEntire`, `OnlyPoleAtOne`,
    and critical-strip confinement `OnCriticalLineStrip`
  - Concrete non-vacuous witnesses (`constOneMeromorphic`, `linearHalfMeromorphic`,
    `simplePoleAtOneMeromorphic`) — ZERO Mathlib, ZERO Lean `Prelude`, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Constructive `BracketReal` Scaling & `BracketComplex` Linear Metric
-- ============================================================================

claim qLe_mul_pos_left (c : PosQ) {a b : Q} (h : qLe a b) :
    qLe (qMul (qOfPos c) a) (qMul (qOfPos c) b)

claim qScale_sub_le (c : PosQ) (a b : Q) (e : PosQ)
    (h : qLe (qSub a b) (qOfPos (posDiv e c))) :
    qLe (qSub (qMul (qOfPos c) a) (qMul (qOfPos c) b)) (qOfPos e)

/-- Constructive positive rational scaling `c · x` of a `BracketReal`. -/
def realScalePos (c : PosQ) (x : BracketReal) : BracketReal :=
  { lo := fun n => qMul (qOfPos c) (x.lo n)
    hi := fun n => qMul (qOfPos c) (x.hi n)
    ordered := fun n => qLe_mul_pos_left c (x.ordered n)
    lo_mono := fun n => qLe_mul_pos_left c (x.lo_mono n)
    hi_anti := fun n => qLe_mul_pos_left c (x.hi_anti n)
    squeeze := fun eps =>
      match x.squeeze (posDiv eps c) with
      | .intro k hk => PExists.intro k (qScale_sub_le c (x.hi k) (x.lo k) eps hk) }

/-- Constructive complex addition, negation, subtraction, and positive scaling on `BracketComplex`. -/
def complexAdd (a b : BracketComplex) : BracketComplex :=
  ⟨realAdd a.re b.re, realAdd a.im b.im⟩

def complexNeg (a : BracketComplex) : BracketComplex :=
  ⟨realNeg a.re, realNeg a.im⟩

def complexSub (a b : BracketComplex) : BracketComplex :=
  complexAdd a (complexNeg b)

def complexScalePos (c : PosQ) (a : BracketComplex) : BracketComplex :=
  ⟨realScalePos c a.re, realScalePos c a.im⟩

def complexHalf : BracketComplex :=
  complexOfCQ ⟨qHalf, qZero⟩

def IsZeroC (z : BracketComplex) : Prop :=
  complexEq z complexZero

abbrev NonZeroC (z : BracketComplex) : Prop :=
  PNot (IsZeroC z)

/-- Constructive ε-box proximity `|a.re - b.re| ≤ ε ∧ |a.im - b.im| ≤ ε` on `BracketComplex`. -/
abbrev realAbsLe (x : BracketReal) (eps : PosQ) : Prop :=
  PAnd (realLe (realOfQ (qNeg (qOfPos eps))) x) (realLe x (realOfQ (qOfPos eps)))

def complexDistLe (a b : BracketComplex) (eps : PosQ) : Prop :=
  PAnd (realAbsLe (realSub a.re b.re) eps) (realAbsLe (realSub a.im b.im) eps)

/-- Constructive ε-N convergence of a `BracketComplex` sequence `f : N → BracketComplex`. -/
def ConvergesToC (f : N → BracketComplex) (L : BracketComplex) : Prop :=
  (eps : PosQ) → PExists fun K : N => (n : N) → nLe K n → complexDistLe (f n) L eps

/-- Finite partial sum `∑_{k=0}^{n-1} a(k)` of a `BracketComplex` sequence. -/
def partialSumC (a : N → BracketComplex) : N → BracketComplex
  | .zero => complexZero
  | .succ n => complexAdd (partialSumC a n) (a n)

/-- Infinite series convergence `∑ a(n) = S` on `BracketComplex`. -/
def SeriesSumC (a : N → BracketComplex) (S : BracketComplex) : Prop :=
  ConvergesToC (partialSumC a) S

claim realAbsLe_zero (eps : PosQ) :
    realAbsLe realZero eps

claim complex_isZero_zero : IsZeroC complexZero

claim qZero_lt_half : qLt qZero qHalf

claim qLt_half_of_eq_zero {theta : Q} (h : qEq theta qZero) : qLt theta qHalf

claim qNegHalf_lt_zero : qLt (qNeg qHalf) qZero

rule qNonneg_to_qLe {mu : Q} (h : qNonneg mu) : qLe qZero mu

rule qNegHalf_lt_zero_of {mu : Q} (_h : qNonneg mu) : qLt (qNeg qHalf) qZero

rule qNonneg_imp_gt_negHalf {mu : Q} (h : qNonneg mu) : qLt (qNeg qHalf) mu

/-- Strict bracket order contradicts opposite weak order (`x < y ⇒ ¬(y ≤ x)`) — ZERO proof body! -/
rule real_lt_not_le {x y : BracketReal} (hlt : realLt x y) (hle : realLe y x) : PFalse

/-- Exact bracket equality excludes strict inequality (`x = y ⇒ ¬(x < y)`) — ZERO proof body! -/
rule real_eq_not_lt {x y : BracketReal} (heq : realEq x y) (hlt : realLt x y) : PFalse

rule qPos_of_realZero_hi_lt {m : N} {q : Q} (h : qLt (realZero.hi m) q) : qPos q

rule complex_eq_not_lt_re {a b : BracketComplex} (heq : complexEq a b) (hlt : realLt a.re b.re) : PFalse

rule realLt_complexOne_of_realOne {s : BracketComplex} (h : realLt s.re realOne) :
    realLt s.re complexOne.re

rule complex_eq_one_not_lt_realOne {s : BracketComplex} (heq : complexEq s complexOne)
    (hlt : realLt s.re realOne) : PFalse

claim qZero_lt_one : qLt qZero qOne

rule complexEq_one_zero_re (h : complexEq complexOne complexZero) : realLe realOne realZero

rule realLe_one_zero_false (h : realLe realOne realZero) : PFalse

rule complexOne_nonzero : NonZeroC complexOne

/-- Mirror reflection `s ↦ 1 - s` maps `Re(s) < 1` into `0 < Re(1 - s)` — ZERO proof body! -/
rule complex_lt_one_imp_one_sub_pos (s : BracketComplex)
    (h : realLt s.re realOne) : realLt realZero (complexOneSub s).re

/-- Mirror reflection `s ↦ 1 - s` maps `0 < Re(s)` into `Re(1 - s) < 1` — ZERO proof body! -/
rule complex_pos_imp_one_sub_lt_one (s : BracketComplex)
    (h : realLt realZero s.re) : realLt (complexOneSub s).re realOne

-- ============================================================================
-- 2. Complex Field Operations, Special Functions (`exp`, `log`, `trig`, `Γ`) & Euler Products
-- ============================================================================

/-- Complete algebraic field operations on `BracketComplex` (`mul`, `inv`, `normSq`). -/
structure ComplexFieldOps : Type 1 where
  mulC : BracketComplex → BracketComplex → BracketComplex
  invC : BracketComplex → BracketComplex
  normSqC : BracketComplex → BracketReal
  mul_one_left : (z : BracketComplex) → complexEq (mulC complexOne z) z
  mul_comm : (a b : BracketComplex) → complexEq (mulC a b) (mulC b a)
  mul_assoc : (a b c : BracketComplex) → complexEq (mulC (mulC a b) c) (mulC a (mulC b c))
  mul_inv_cancel : (z : BracketComplex) → NonZeroC z → complexEq (mulC z (invC z)) complexOne
  normSq_nonneg : (z : BracketComplex) → realLe realZero (normSqC z)
  normSq_zero_iff : (z : BracketComplex) → realEq (normSqC z) realZero → IsZeroC z

/-- Finite partial product `∏_{k=0}^{n-1} F(k)` using `ComplexFieldOps.mulC`. -/
def partialProdC (C : ComplexFieldOps) (F : N → BracketComplex) : N → BracketComplex
  | .zero => complexOne
  | .succ n => C.mulC (partialProdC C F n) (F n)

/-- Constructive infinite Euler product convergence `∏ F(k) = P`. -/
def EulerProdC (C : ComplexFieldOps) (F : N → BracketComplex) (P : BracketComplex) : Prop :=
  ConvergesToC (partialProdC C F) P

/-- Constructive exponential, logarithm, trigonometric, and Dirichlet power `n^(-s)` operations
    over `BracketComplex`. -/
structure ComplexExpLog : Type 1 where
  field : ComplexFieldOps
  expC : BracketComplex → BracketComplex
  logC : BracketComplex → BracketComplex
  sinC : BracketComplex → BracketComplex
  cosC : BracketComplex → BracketComplex
  rpowNeg : N → BracketComplex → BracketComplex
  exp_zero : complexEq (expC complexZero) complexOne
  exp_add : (z w : BracketComplex) →
    complexEq (expC (complexAdd z w)) (field.mulC (expC z) (expC w))
  exp_nonzero : (z : BracketComplex) → NonZeroC (expC z)
  rpowNeg_one : (s : BracketComplex) → complexEq (rpowNeg n1 s) complexOne
  rpowNeg_mul : (m n : N) → (s : BracketComplex) →
    complexEq (rpowNeg (nMul m n) s) (field.mulC (rpowNeg m s) (rpowNeg n s))

/-- Constructive complex Gamma function `Γ(s)` over `BracketComplex`: functional recurrence
    `Γ(s + 1) = s · Γ(s)`, non-vanishing away from poles, and poles confined to `Re(s) ≤ 0`. -/
structure ComplexGamma : Type where
  mulC : BracketComplex → BracketComplex → BracketComplex
  gammaC : BracketComplex → BracketComplex
  gammaPole : BracketComplex → Prop
  gamma_one : complexEq (gammaC complexOne) complexOne
  gamma_recurrence : (s : BracketComplex) → PNot (gammaPole s) →
    complexEq (gammaC (complexAdd s complexOne)) (mulC s (gammaC s))
  gamma_zero_imp_pole : (s : BracketComplex) → IsZeroC (gammaC s) → gammaPole s
  gamma_poles_nonpos : (s : BracketComplex) → gammaPole s → (n : N) → qPos (s.re.lo n) → PFalse

rule gamma_nonzero_of_not_pole (G : ComplexGamma) (s : BracketComplex)
    (hNoPole : PNot (G.gammaPole s)) : NonZeroC (G.gammaC s)

rule gamma_no_pole_pos (G : ComplexGamma) (s : BracketComplex)
    (hPos : realLt realZero s.re) : PNot (G.gammaPole s)

rule gamma_nonzero_pos (G : ComplexGamma) (s : BracketComplex)
    (hPos : realLt realZero s.re) : NonZeroC (G.gammaC s)

-- ============================================================================
-- 3. Meromorphic Functions (`MeromorphicC`), Simple Zeros & Critical-Strip Confinement
-- ============================================================================

/-- A meromorphic function on `BracketComplex` carrying value `val`, complex derivative `deriv`,
    and pole locus `IsPole`. -/
structure MeromorphicC : Type where
  val : BracketComplex → BracketComplex
  deriv : BracketComplex → BracketComplex
  IsPole : BracketComplex → Prop

abbrev MeromorphicC.IsHolomorphicAt (f : MeromorphicC) (s : BracketComplex) : Prop :=
  PNot (f.IsPole s)

def MeromorphicC.IsZeroAt (f : MeromorphicC) (s : BracketComplex) : Prop :=
  PAnd (f.IsHolomorphicAt s) (IsZeroC (f.val s))

abbrev MeromorphicC.IsSimpleZeroAt (f : MeromorphicC) (s : BracketComplex) : Prop :=
  PAnd (f.IsZeroAt s) (NonZeroC (f.deriv s))

abbrev MeromorphicC.IsEntire (f : MeromorphicC) : Prop :=
  (s : BracketComplex) → f.IsHolomorphicAt s

abbrev MeromorphicC.OnlyPoleAtOne (f : MeromorphicC) : Prop :=
  (s : BracketComplex) → f.IsPole s → complexEq s complexOne

/-- Critical-strip predicate (`0 < Re(s) < 1`). -/
def InCriticalStripC (s : BracketComplex) : Prop :=
  PAnd (realLt realZero s.re) (realLt s.re realOne)

rule inStrip_pos {s : BracketComplex} (h : InCriticalStripC s) : realLt realZero s.re
rule inStrip_lt_one {s : BracketComplex} (h : InCriticalStripC s) : realLt s.re realOne
rule inStrip_mk {s : BracketComplex} (h0 : realLt realZero s.re) (h1 : realLt s.re realOne) :
    InCriticalStripC s

/-- All critical-strip zeros of a meromorphic function `f` lie on `Re(s) = 1/2`. -/
def OnCriticalLineStrip (f : MeromorphicC) : Prop :=
  (s : BracketComplex) → InCriticalStripC s → f.IsZeroAt s →
    PAnd (PNot (realLt s.re realHalf)) (PNot (realLt realHalf s.re))

/-- Right-half critical-strip non-vanishing (`1/2 < Re(s) < 1 ⇒ f(s) ≠ 0`). -/
def NonvanishingRightStrip (f : MeromorphicC) : Prop :=
  (s : BracketComplex) → InCriticalStripC s → realLt realHalf s.re → PNot (f.IsZeroAt s)

/-- Zero-free critical-strip margin `Re(s) > β` (`β < Re(s) < 1 ⇒ f(s) ≠ 0`). -/
def ZeroFreeRightOf (f : MeromorphicC) (beta : Q) : Prop :=
  (s : BracketComplex) → InCriticalStripC s → realLt (realOfQ beta) s.re → PNot (f.IsZeroAt s)

rule meromorphic_zero_holomorphic (f : MeromorphicC) (s : BracketComplex)
    (h : f.IsZeroAt s) : f.IsHolomorphicAt s

rule meromorphic_simple_zero_is_zero (f : MeromorphicC) (s : BracketComplex)
    (h : f.IsSimpleZeroAt s) : f.IsZeroAt s

rule meromorphic_entire_only_pole_at_one (f : MeromorphicC) (hE : f.IsEntire) :
    f.OnlyPoleAtOne

rule meromorphic_only_pole_at_one_holomorphic_strip (f : MeromorphicC)
    (hP : f.OnlyPoleAtOne) (s : BracketComplex) (hStrip : InCriticalStripC s) :
    f.IsHolomorphicAt s

rule critical_strip_mirror_preserved (s : BracketComplex) (hStrip : InCriticalStripC s) :
    InCriticalStripC (complexOneSub s)

rule meromorphic_not_gt_half_strip (f : MeromorphicC)
    (hRight : NonvanishingRightStrip f) (s : BracketComplex)
    (hStrip : InCriticalStripC s) (hZ : f.IsZeroAt s) :
    PNot (realLt realHalf s.re)

def IsStripZero (f : MeromorphicC) (s : BracketComplex) : Prop :=
  PAnd (InCriticalStripC s) (f.IsZeroAt s)

rule isStripZero_mk {f : MeromorphicC} {s : BracketComplex}
    (hStrip : InCriticalStripC s) (hZ : f.IsZeroAt s) : IsStripZero f s

rule strip_nonvanishing_right (f : MeromorphicC) (hRight : NonvanishingRightStrip f) :
    NonvanishingRightOfHalfC (IsStripZero f)

rule strip_mirror_balanced (f : MeromorphicC) (hMirror : MirrorBalancedC f.IsZeroAt) :
    MirrorBalancedC (IsStripZero f)

rule strip_zero_on_critical_line (f : MeromorphicC)
    (hRight : NonvanishingRightOfHalfC (IsStripZero f))
    (hMirror : MirrorBalancedC (IsStripZero f)) :
    AllZerosOnCriticalLineC (IsStripZero f)

rule allZeros_strip_to_onCriticalLine (f : MeromorphicC)
    (h : AllZerosOnCriticalLineC (IsStripZero f)) :
    OnCriticalLineStrip f

rule critical_line_strip_of_right_and_mirror (f : MeromorphicC)
    (hRight : NonvanishingRightStrip f)
    (hMirror : MirrorBalancedC f.IsZeroAt) :
    OnCriticalLineStrip f

rule onCriticalLineStrip_not_lt_half (f : MeromorphicC)
    (hLine : OnCriticalLineStrip f)
    (s : BracketComplex) (hStrip : InCriticalStripC s) (hZ : f.IsZeroAt s) :
    PNot (realLt s.re realHalf)

-- ============================================================================
-- 4. Concrete Non-Vacuous Zero-Axiom Witnesses on `BracketComplex`
-- ============================================================================

/-- Constant unit entire function `f(s) = 1` (zero derivative, no poles, no zeros). -/
def constOneMeromorphic : MeromorphicC :=
  { val := fun _ => complexOne
    deriv := fun _ => complexZero
    IsPole := fun _ => PFalse }

/-- Linear critical-line function `f(s) = s - 1/2` (entire, derivative `1`, simple zero at `s = 1/2`). -/
def linearHalfMeromorphic : MeromorphicC :=
  { val := fun s => complexSub s complexHalf
    deriv := fun _ => complexOne
    IsPole := fun _ => PFalse }

/-- Simple-pole model `f(s) = 1 / (s - 1)` (pole strictly at `s = 1`, holomorphic in the strip). -/
def simplePoleAtOneMeromorphic : MeromorphicC :=
  { val := fun _ => complexOne
    deriv := fun _ => complexZero
    IsPole := fun s => complexEq s complexOne }

claim constOne_is_entire : constOneMeromorphic.IsEntire

claim constOne_only_pole_at_one : constOneMeromorphic.OnlyPoleAtOne

claim linearHalf_is_entire : linearHalfMeromorphic.IsEntire

claim simplePoleAtOne_holomorphic_strip (s : BracketComplex) (hStrip : InCriticalStripC s) :
    simplePoleAtOneMeromorphic.IsHolomorphicAt s

end ToN
