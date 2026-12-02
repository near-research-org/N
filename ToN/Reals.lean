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
    ordered := fun _ => qLe_refl q
    lo_mono := fun _ => qLe_refl q
    hi_anti := fun _ => qLe_refl q
    squeeze := fun eps =>
      PExists.intro .zero
        (qLe_trans (qLe_of_eq (qAdd_neg_self q)) (qNonneg_ofPos eps)) }

def realZero : BracketReal := realOfQ qZero
def realOne : BracketReal := realOfQ qOne
def realHalf : BracketReal := realOfQ qHalf

/-- Pointwise addition of Bracket Reals (`[l₁+l₂, u₁+u₂]`, width halves via `eps/2`). -/
def realAdd (x y : BracketReal) : BracketReal :=
  { lo := fun n => qAdd (x.lo n) (y.lo n)
    hi := fun n => qAdd (x.hi n) (y.hi n)
    ordered := fun n => qLe_add_le (x.ordered n) (y.ordered n)
    lo_mono := fun n => qLe_add_le (x.lo_mono n) (y.lo_mono n)
    hi_anti := fun n => qLe_add_le (x.hi_anti n) (y.hi_anti n)
    squeeze := fun eps =>
      have halfSum : qEq (qAdd (qOfPos (posMul posHalf eps)) (qOfPos (posMul posHalf eps))) (qOfPos eps) :=
        qEq_trans (qAdd_congr (qOfPos_mul posHalf eps) (qOfPos_mul posHalf eps))
          (qEq_trans (qEq_symm (qAdd_mul_r qHalf qHalf (qOfPos eps)))
            (qEq_trans (qMul_congr qHalf_add_qHalf (qEq_refl _)) (qMul_one_left _)))
      have loMonoLe : ∀ (r : BracketReal) (a k : N), qLe (r.lo a) (r.lo (nAdd a k)) := fun r a =>
        let rec goLo : (k : N) → qLe (r.lo a) (r.lo (nAdd a k))
          | .zero => qLe_refl _
          | .succ m => qLe_trans (goLo m) (r.lo_mono (nAdd a m))
        goLo
      have hiAntiLe : ∀ (r : BracketReal) (a k : N), qLe (r.hi (nAdd a k)) (r.hi a) := fun r a =>
        let rec goHi : (k : N) → qLe (r.hi (nAdd a k)) (r.hi a)
          | .zero => qLe_refl _
          | .succ m => qLe_trans (r.hi_anti (nAdd a m)) (goHi m)
        goHi
      match x.squeeze (posMul posHalf eps), y.squeeze (posMul posHalf eps) with
      | .intro kx hx, .intro ky hy =>
        let K := nAdd kx ky
        have hxK : qLe (qSub (x.hi K) (x.lo K)) (qOfPos (posMul posHalf eps)) :=
          qLe_trans (qSub_le_sub (hiAntiLe x kx ky) (loMonoLe x kx ky)) hx
        have hyK : qLe (qSub (y.hi K) (y.lo K)) (qOfPos (posMul posHalf eps)) :=
          have eK : PEq K (nAdd ky kx) := nAdd_comm kx ky
          have hHi := PEq.subst (P := fun t => qLe (y.hi t) (y.hi ky)) eK.symm (hiAntiLe y ky kx)
          have hLo := PEq.subst (P := fun t => qLe (y.lo ky) (y.lo t)) eK.symm (loMonoLe y ky kx)
          qLe_trans (qSub_le_sub hHi hLo) hy
        have eSplit : qEq (qSub (qAdd (x.hi K) (y.hi K)) (qAdd (x.lo K) (y.lo K)))
                          (qAdd (qSub (x.hi K) (x.lo K)) (qSub (y.hi K) (y.lo K))) :=
          qEq_trans (qAdd_congr (qEq_refl _) (qNeg_add _ _)) (qAdd4 _ _ _ _)
        PExists.intro K
          (qLe_trans (qLe_of_eq eSplit) (qLe_trans (qLe_add_le hxK hyK) (qLe_of_eq halfSum))) }

/-- Negation of a Bracket Real (`[-hi n, -lo n]`). -/
def realNeg (x : BracketReal) : BracketReal :=
  { lo := fun n => qNeg (x.hi n)
    hi := fun n => qNeg (x.lo n)
    ordered := fun n => qNeg_le_neg (x.ordered n)
    lo_mono := fun n => qNeg_le_neg (x.hi_anti n)
    hi_anti := fun n => qNeg_le_neg (x.lo_mono n)
    squeeze := fun eps =>
      match x.squeeze eps with
      | .intro k hk =>
        have eW : qEq (qSub (qNeg (x.lo k)) (qNeg (x.hi k))) (qSub (x.hi k) (x.lo k)) :=
          qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg (x.hi k))) (qAdd_comm _ _)
        PExists.intro k (qLe_trans (qLe_of_eq eW) hk) }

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

@[ton] theorem realLe_refl (x : BracketReal) : realLe x x := fun m n =>
  have loMonoLe : ∀ a k : N, qLe (x.lo a) (x.lo (nAdd a k)) := fun a =>
    let rec goLo : (k : N) → qLe (x.lo a) (x.lo (nAdd a k))
      | .zero => qLe_refl _
      | .succ k => qLe_trans (goLo k) (x.lo_mono (nAdd a k))
    goLo
  have hiAntiLe : ∀ a k : N, qLe (x.hi (nAdd a k)) (x.hi a) := fun a =>
    let rec goHi : (k : N) → qLe (x.hi (nAdd a k)) (x.hi a)
      | .zero => qLe_refl _
      | .succ k => qLe_trans (x.hi_anti (nAdd a k)) (goHi k)
    goHi
  have hHi : qLe (x.hi (nAdd m n)) (x.hi n) :=
    PEq.subst (P := fun t => qLe (x.hi t) (x.hi n)) (nAdd_comm m n).symm (hiAntiLe n m)
  qLe_trans (loMonoLe m n) (qLe_trans (x.ordered (nAdd m n)) hHi)

@[ton] theorem realEq_refl (x : BracketReal) : realEq x x :=
  PAnd.intro (realLe_refl x) (realLe_refl x)

@[ton] theorem realEq_symm {x y : BracketReal} (h : realEq x y) : realEq y x :=
  match h with | .intro h1 h2 => PAnd.intro h2 h1

@[ton] theorem realLe_of_qLe {a b : Q} (h : qLe a b) : realLe (realOfQ a) (realOfQ b) :=
  fun _ _ => h

@[ton] theorem realLt_of_qLt {a b : Q} (h : qLt a b) : realLt (realOfQ a) (realOfQ b) :=
  PExists.intro .zero (PExists.intro .zero h)

@[ton] theorem real_add_comm (x y : BracketReal) : realEq (x + y) (y + x) :=
  PAnd.intro
    (fun m n => qLe_trans (qLe_of_eq (qAdd_comm (x.lo m) (y.lo m)))
                  (qLe_add_le (realLe_refl y m n) (realLe_refl x m n)))
    (fun m n => qLe_trans (qLe_of_eq (qAdd_comm (y.lo m) (x.lo m)))
                  (qLe_add_le (realLe_refl x m n) (realLe_refl y m n)))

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

/-- Exact mirror reflection lemma on `BracketReal`: `r < 1/2 ⇒ 1/2 < 1 - r`! -/
@[ton] theorem real_lt_half_imp_one_sub_gt_half {r : BracketReal}
    (h : realLt r realHalf) : realLt realHalf (realSub realOne r) :=
  match h with
  | .intro m (.intro _ hLt) =>
    PExists.intro .zero (PExists.intro m (lt_half_imp_one_sub_gt_half hLt))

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

@[ton] theorem polar_no_pole_right_of_one (P : PolarTrajectory) (s : CQ)
    (hs : qLt qOne s.re) : PNot (P.hasPoleAt s) :=
  P.analytic_right_of_one s hs

end ToN
