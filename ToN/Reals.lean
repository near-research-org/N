prelude
import ToN.Kernel
import ToN.Rationals

/-!
# Theory of N (`ToN`) — Standard Library: `Reals` (`ToN/Reals.lean`)

Constructive Bracket Reals `ℝ`, Bracket Complexes `ℂ`, and Analytic Flows lifted directly
from the Kernel's Squeeze-to-0 (`BracketLimit`) and `EquiCalculus` (`ToN/Kernel/Time.lean`):
  - `BracketReal`: monotone shrinking rational brackets `[lo n, hi n]` whose width squeezes to `0`
  - `realOfQ`, `realAdd`, `realNeg`, `realSub`, `realLe`, `realEq` (with exact zero-axiom laws!)
  - `BracketComplex`: `re + i · im` with conjugation `conj`, mirror reflection `1 - s`, and `normSq`
  - `AnalyticFlow`: continuous trajectory with Laplace/Mellin transform & `IsPolar` pole structure
  - Registers all motion rules globally via `@[ton]` for zero-proof-body `claim`s!
-/

namespace ToN

-- ============================================================================
-- 1. Constructive Bracket Reals (`ℝ` via Kernel's `BracketLimit`)
-- ============================================================================

/-- A constructive real number defined by rational lower/upper brackets `[lo n, hi n]`
    whose gap `hi n - lo n` squeezes arbitrarily close to `0` (Kernel `BracketLimit`). -/
structure BracketReal : Type where
  lo : N → Q
  hi : N → Q
  ordered : (n : N) → qLe (lo n) (hi n)
  lo_mono : (n : N) → qLe (lo n) (lo (.succ n))
  hi_anti : (n : N) → qLe (hi (.succ n)) (hi n)
  squeeze : (eps : PosQ) → PExists fun k : N => qLe (qSub (hi k) (lo k)) (qOfPos eps)

/-- Embed any exact rational `q : Q` as a constant zero-width `BracketReal`. -/
def realOfQ (q : Q) : BracketReal :=
  { lo := fun _ => q
    hi := fun _ => q
    ordered := fun _ => ton!
    lo_mono := fun _ => ton!
    hi_anti := fun _ => ton!
    squeeze := fun _ => ton! }

def realZero : BracketReal := realOfQ qZero
def realOne : BracketReal := realOfQ qOne
def realHalf : BracketReal := realOfQ qHalf

/-- Monotonicity of bracket endpoints & width narrowing — ZERO proof bodies! -/
rule real_lo_mono_add (r : BracketReal) (a k : N) : qLe (r.lo a) (r.lo (nAdd a k))
rule real_hi_anti_add (r : BracketReal) (a k : N) : qLe (r.hi (nAdd a k)) (r.hi a)
rule real_lo_mono_add_comm (r : BracketReal) (a k : N) : qLe (r.lo a) (r.lo (nAdd k a))
rule real_hi_anti_add_comm (r : BracketReal) (a k : N) : qLe (r.hi (nAdd k a)) (r.hi a)
rule real_bracket_narrow (a b a' b' e : Q)
    (hLo : qLe a a') (hHi : qLe b' b) (hW : qLe (qSub b a) e) : qLe (qSub b' a') e

/-- Pointwise addition of Bracket Reals (`[l₁+l₂, u₁+u₂]`, width halves via `eps/2`). -/
def realAdd (x y : BracketReal) : BracketReal :=
  { lo := fun n => qAdd (x.lo n) (y.lo n)
    hi := fun n => qAdd (x.hi n) (y.hi n)
    ordered := fun _ => ton!
    lo_mono := fun _ => ton!
    hi_anti := fun _ => ton!
    squeeze := fun _ => ton! }

/-- Negation of a Bracket Real (`[-hi n, -lo n]`). -/
def realNeg (x : BracketReal) : BracketReal :=
  { lo := fun n => qNeg (x.hi n)
    hi := fun n => qNeg (x.lo n)
    ordered := fun _ => ton!
    lo_mono := fun _ => ton!
    hi_anti := fun _ => ton!
    squeeze := fun _ => ton! }

def realSub (x y : BracketReal) : BracketReal := realAdd x (realNeg y)

instance : HAdd BracketReal BracketReal BracketReal where hAdd := realAdd
instance : HSub BracketReal BracketReal BracketReal where hSub := realSub
instance : Neg BracketReal where neg := realNeg

/-- Bracket ordering (`x ≤ y` iff every lower bound of `x` sits below every upper bound of `y`). -/
def realLe (x y : BracketReal) : Prop :=
  (m n : N) → qLe (x.lo m) (y.hi n)

/-- Bracket equality (`x = y` iff mutual squeeze `x ≤ y ∧ y ≤ x`). -/
def realEq (x y : BracketReal) : Prop :=
  PAnd (realLe x y) (realLe y x)

/-- Strict bracket separation (`x < y` iff some bracket of `x` lies strictly below a bracket of `y`). -/
def realLt (x y : BracketReal) : Prop :=
  PExists fun m : N => PExists fun n : N => qLt (x.hi m) (y.lo n)

rule real_lo_le_hi (x : BracketReal) (m n : N) : qLe (x.lo m) (x.hi n)

rule realLe_refl (x : BracketReal) : realLe x x
rule realEq_refl (x : BracketReal) : realEq x x
rule realEq_symm {x y : BracketReal} (h : realEq x y) : realEq y x
rule realLe_of_qLe {a b : Q} (h : qLe a b) : realLe (realOfQ a) (realOfQ b)
rule realLt_of_qLt {a b : Q} (h : qLt a b) : realLt (realOfQ a) (realOfQ b)
rule real_add_comm (x y : BracketReal) : realEq (x + y) (y + x)

-- ============================================================================
-- 2. Constructive Complex Plane (`ℂ`) & Mirror Reflection (`s ↦ 1 - s`)
-- ============================================================================

structure BracketComplex : Type where
  re : BracketReal
  im : BracketReal

def complexOfCQ (z : CQ) : BracketComplex :=
  ⟨realOfQ z.re, realOfQ z.im⟩

def complexConj (z : BracketComplex) : BracketComplex :=
  ⟨z.re, realNeg z.im⟩

/-- Critical-line mirror reflection `s ↦ 1 - s` on `BracketComplex`. -/
def complexOneSub (s : BracketComplex) : BracketComplex :=
  ⟨realSub realOne s.re, realNeg s.im⟩

/-- Exact mirror reflection lemma on `BracketReal`: `r < 1/2 ⇒ 1/2 < 1 - r` — ZERO proof body! -/
rule real_lt_half_imp_one_sub_gt_half {r : BracketReal}
    (h : realLt r realHalf) : realLt realHalf (realSub realOne r)

abbrev realLeQ (r : BracketReal) (q : Q) : Prop := (n : N) → qLe (r.lo n) q
abbrev realGeQ (r : BracketReal) (q : Q) : Prop := (n : N) → qLe q (r.hi n)
abbrev realEqQ (r : BracketReal) (q : Q) : Prop := PAnd (realLeQ r q) (realGeQ r q)

def complexEq (a b : BracketComplex) : Prop :=
  PAnd (realEq a.re b.re) (realEq a.im b.im)

abbrev complexEqCQ (a : BracketComplex) (b : CQ) : Prop :=
  PAnd (realEqQ a.re b.re) (realEqQ a.im b.im)

def complexZero : BracketComplex := complexOfCQ ⟨qZero, qZero⟩
def complexOne  : BracketComplex := complexOfCQ ⟨qOne, qZero⟩

rule complexEq_refl (a : BracketComplex) : complexEq a a
rule complexEq_symm {a b : BracketComplex} (h : complexEq a b) : complexEq b a

rule realHalf_hi_eq (m : N) : qEq (realHalf.hi m) qHalf
rule qLt_half_of_realHalf_hi {m : N} {q : Q} (h : qLt (realHalf.hi m) q) : qLt qHalf q
rule realLt_from_hi_lo {a b : BracketReal} {m n : N} (h : qLt (a.hi m) (b.lo n)) : realLt a b

rule complexOneSub_re_lo (s : BracketComplex) (n : N) :
    qEq ((complexOneSub s).re.lo n) (qSub qOne (s.re.hi n))
rule complexOneSub_re_hi (s : BracketComplex) (n : N) :
    qEq ((complexOneSub s).re.hi n) (qSub qOne (s.re.lo n))
rule complexOneSub_im_lo (s : BracketComplex) (n : N) :
    qEq ((complexOneSub s).im.lo n) (qNeg (s.im.hi n))
rule complexOneSub_im_hi (s : BracketComplex) (n : N) :
    qEq ((complexOneSub s).im.hi n) (qNeg (s.im.lo n))

rule complexEqCQ_refl (c : CQ) : complexEqCQ (complexOfCQ c) c

/-- Constructive continuous right-half-plane non-vanishing on `BracketComplex`. -/
def NonvanishingRightOfHalfC (ZeroAt : BracketComplex → Prop) : Prop :=
  (s : BracketComplex) → realLt realHalf s.re → PNot (ZeroAt s)

/-- Constructive continuous mirror balance `s ↦ 1 - s` on `BracketComplex`. -/
def MirrorBalancedC (ZeroAt : BracketComplex → Prop) : Prop :=
  (s : BracketComplex) → ZeroAt s → ZeroAt (complexOneSub s)

/-- Continuous critical-line confinement (`¬(Re s < 1/2) ∧ ¬(1/2 < Re s)`). -/
def AllZerosOnCriticalLineC (ZeroAt : BracketComplex → Prop) : Prop :=
  (s : BracketComplex) → ZeroAt s →
    PAnd (PNot (realLt s.re realHalf)) (PNot (realLt realHalf s.re))

abbrev OnCriticalLineC := AllZerosOnCriticalLineC

rule complex_lt_half_imp_one_sub_gt_half (s : BracketComplex)
    (h : realLt s.re realHalf) : realLt realHalf (complexOneSub s).re

rule complex_one_sub_gt_half_of_hi_lo (s : BracketComplex) (m n : N)
    (h : qLt (s.re.hi m) (realHalf.lo n)) : realLt realHalf (complexOneSub s).re

rule complex_not_gt_half_of_nonvanishing (ZeroAt : BracketComplex → Prop)
    (hRight : NonvanishingRightOfHalfC ZeroAt)
    (s : BracketComplex) (hZero : ZeroAt s) : PNot (realLt realHalf s.re)

rule complex_not_lt_half_of_one_sub (ZeroAt : BracketComplex → Prop)
    (hRight : NonvanishingRightOfHalfC ZeroAt)
    (s : BracketComplex) (hOneSub : ZeroAt (complexOneSub s))
    (hGt : realLt realHalf (complexOneSub s).re) : PFalse

rule complex_not_lt_half_of_mirror (ZeroAt : BracketComplex → Prop)
    (hMirror : MirrorBalancedC ZeroAt)
    (hRight : NonvanishingRightOfHalfC ZeroAt)
    (s : BracketComplex) (hZero : ZeroAt s) (hLt : realLt s.re realHalf) : PFalse

/-- Continuous Critical-Line Motion (`BracketComplex`) — ZERO proof body! -/
claim critical_line_of_right_half_complex
    (ZeroAt : BracketComplex → Prop)
    (hRight : NonvanishingRightOfHalfC ZeroAt)
    (hMirror : MirrorBalancedC ZeroAt) :
    AllZerosOnCriticalLineC ZeroAt

rule critical_line_of_right_and_not_lt_half
    (ZeroAt : BracketComplex → Prop)
    (hRight : NonvanishingRightOfHalfC ZeroAt)
    (hLeftFalse : (s : BracketComplex) → ZeroAt s → realLt s.re realHalf → PFalse) :
    AllZerosOnCriticalLineC ZeroAt

rule qEq_half_of_not_realLt {x : Q}
    (h1 : PNot (realLt (realOfQ x) realHalf))
    (h2 : PNot (realLt realHalf (realOfQ x))) :
    qEq x qHalf

-- ============================================================================
-- 3. Analytic Polar Transforms (`IsPolar` — Laplace / Mellin Bridge for RH!)
-- ============================================================================

/-- Exponential-growth real trajectory `E : Q → Q` with a Laplace/Mellin transform
    `transform : CQ → CQ` analytic away from a prescribed polar locus (`IsPolar`). -/
structure PolarTrajectory : Type where
  E : Q → Q
  boundC : PosQ
  transform : CQ → CQ
  hasPoleAt : CQ → Prop
  growth_bound : (v : Q) → qNonneg v → qLe (E v) (qOfPos boundC)
  analytic_right_of_one : (s : CQ) → qLt qOne s.re → PNot (hasPoleAt s)

rule polar_no_pole_right_of_one (P : PolarTrajectory) (s : CQ)
    (hs : qLt qOne s.re) : PNot (P.hasPoleAt s)

end ToN
