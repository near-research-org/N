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
rule real_bracket_narrow (a b a' b' e : Q)
    (hLo : qLe a a') (hHi : qLe b' b) (hW : qLe (qSub b a) e) : qLe (qSub b' a') e

/-- Pointwise addition of Bracket Reals (`[l₁+l₂, u₁+u₂]`, width halves via `eps/2`). -/
def realAdd (x y : BracketReal) : BracketReal :=
  { lo := fun n => qAdd (x.lo n) (y.lo n)
    hi := fun n => qAdd (x.hi n) (y.hi n)
    ordered := fun _ => ton!
    lo_mono := fun _ => ton!
    hi_anti := fun _ => ton!
    squeeze := fun eps =>
      match x.squeeze (posMul posHalf eps), y.squeeze (posMul posHalf eps) with
      | .intro kx hx, .intro ky hy =>
        let K := nAdd kx ky
        have _ := real_bracket_narrow _ _ _ _ _ (real_lo_mono_add x kx ky) (real_hi_anti_add x kx ky) hx
        have eK : PEq K (nAdd ky kx) := nAdd_comm kx ky
        have _ := real_bracket_narrow _ _ _ _ _
          (PEq.subst (P := fun t => qLe (y.lo ky) (y.lo t)) eK.symm (real_lo_mono_add y ky kx))
          (PEq.subst (P := fun t => qLe (y.hi t) (y.hi ky)) eK.symm (real_hi_anti_add y ky kx)) hy
        PExists.intro K ton! }

/-- Negation of a Bracket Real (`[-hi n, -lo n]`). -/
def realNeg (x : BracketReal) : BracketReal :=
  { lo := fun n => qNeg (x.hi n)
    hi := fun n => qNeg (x.lo n)
    ordered := fun _ => ton!
    lo_mono := fun _ => ton!
    hi_anti := fun _ => ton!
    squeeze := fun eps =>
      match x.squeeze eps with
      | .intro k hk =>
        have _ := hk
        PExists.intro k ton! }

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

@[ton] theorem real_lo_le_hi (x : BracketReal) (m n : N) : qLe (x.lo m) (x.hi n) :=
  have _ := real_lo_mono_add x m n
  have _ := x.ordered (nAdd m n)
  have _ : qLe (x.hi (nAdd m n)) (x.hi n) :=
    PEq.subst (P := fun t => qLe (x.hi t) (x.hi n)) (nAdd_comm m n).symm (real_hi_anti_add x n m)
  ton!

rule realLe_refl (x : BracketReal) : realLe x x
rule realEq_refl (x : BracketReal) : realEq x x
rule realEq_symm {x y : BracketReal} (h : realEq x y) : realEq y x
rule realLe_of_qLe {a b : Q} (h : qLe a b) : realLe (realOfQ a) (realOfQ b)
rule realLt_of_qLt {a b : Q} (h : qLt a b) : realLt (realOfQ a) (realOfQ b)
@[ton] theorem real_add_comm (x y : BracketReal) : realEq (x + y) (y + x) :=
  PAnd.intro
    (fun m n => have _ := real_lo_le_hi x m n; have _ := real_lo_le_hi y m n; ton!)
    (fun m n => have _ := real_lo_le_hi x m n; have _ := real_lo_le_hi y m n; ton!)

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
