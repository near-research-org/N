/-
  N/lang/NCore.lean — Lean 4 Runtime & Auto-Deduction Bridge for the `N` Language

  Sits directly on top of the 9 locked foundational pillars (`FTN.Axioms` .. `FTN.Spin`),
  without modifying `N/FTN/`. Provides clean `N` surface aliases, polymorphic arithmetic
  instances (`+`, `-`, `*`, scalar `*`), human-readable formatting for `eval`, and the
  zero-`sorry`, zero-custom-axiom `ftn_auto` tactic used by the Bend 2 `N` compiler.
-/

import FTN.Spin

set_option autoImplicit false

namespace NCore

open FTN.Halting
open FTN.E
open FTN.Numbers
open FTN.Limits
open FTN.Calculus
open FTN.Spin

-- =====================================================================
-- 1. CORE TYPES (Backed Directly by `N/FTN/`)
-- =====================================================================

abbrev Time   := Rat
abbrev Spin   := QuatQ
abbrev Dual   := DualQ
abbrev BiQuat := BiQuatQ
abbrev Aff    := AffQ

/-- Pure 3D spatial vector predicate (`w = 0` inside `QuatQ`). -/
abbrev Pure3D (v : Spin) : Prop := PureIm v

-- =====================================================================
-- 2. COMPLEMENTARY ARITHMETIC HELPERS ON `DualQ` & `BiQuatQ`
-- =====================================================================

def dAdd (x y : Dual) : Dual := ⟨qAdd x.real y.real, qAdd x.eps y.eps⟩
def dSub (x y : Dual) : Dual := ⟨qSub x.real y.real, qSub x.eps y.eps⟩
def dNeg (x : Dual) : Dual   := ⟨qNeg x.real, qNeg x.eps⟩
def dScale (t : Time) (x : Dual) : Dual := ⟨qScale t x.real, qScale t x.eps⟩

def bqAdd (x y : BiQuat) : BiQuat := ⟨qAdd x.re y.re, qAdd x.im y.im⟩
def bqSub (x y : BiQuat) : BiQuat := ⟨qSub x.re y.re, qSub x.im y.im⟩
def bqNeg (x : BiQuat) : BiQuat   := ⟨qNeg x.re, qNeg x.im⟩
def bqScale (t : Time) (x : BiQuat) : BiQuat := ⟨qScale t x.re, qScale t x.im⟩

def qPow (a : Spin) : Nat → Spin
  | 0 => qOne
  | n + 1 => qMul (qPow a n) a

def dPow (a : Dual) : Nat → Dual
  | 0 => dOne
  | n + 1 => dMul (dPow a n) a

def bqPow (a : BiQuat) : Nat → BiQuat
  | 0 => bqOne
  | n + 1 => bqMul (bqPow a n) a

-- =====================================================================
-- 3. POLYMORPHIC OPERATOR INSTANCES (`+`, `-`, `*`, `^`, SCALING, `OfNat`)
-- =====================================================================

instance : Add Spin where add := qAdd
instance : Sub Spin where sub := qSub
instance : Neg Spin where neg := qNeg
instance : Mul Spin where mul := qMul
instance : HPow Spin Nat Spin where hPow := qPow
instance : HMul Time Spin Spin where hMul := qScale
instance : HMul Spin Time Spin where hMul q t := qScale t q
instance : HMul Nat Spin Spin where hMul n q := qScale (n : Time) q
instance : HMul Spin Nat Spin where hMul q n := qScale (n : Time) q
instance : HMul Int Spin Spin where hMul n q := qScale (n : Time) q
instance : HMul Spin Int Spin where hMul q n := qScale (n : Time) q
instance (n : Nat) : OfNat Spin n where ofNat := ⟨(n : Time), 0, 0, 0⟩

instance : Add Dual where add := dAdd
instance : Sub Dual where sub := dSub
instance : Neg Dual where neg := dNeg
instance : Mul Dual where mul := dMul
instance : HPow Dual Nat Dual where hPow := dPow
instance : HMul Time Dual Dual where hMul := dScale
instance : HMul Dual Time Dual where hMul d t := dScale t d
instance : HMul Nat Dual Dual where hMul n d := dScale (n : Time) d
instance : HMul Dual Nat Dual where hMul d n := dScale (n : Time) d
instance : HMul Int Dual Dual where hMul n d := dScale (n : Time) d
instance : HMul Dual Int Dual where hMul d n := dScale (n : Time) d
instance (n : Nat) : OfNat Dual n where ofNat := ⟨⟨(n : Time), 0, 0, 0⟩, qZero⟩

instance : Add BiQuat where add := bqAdd
instance : Sub BiQuat where sub := bqSub
instance : Neg BiQuat where neg := bqNeg
instance : Mul BiQuat where mul := bqMul
instance : HPow BiQuat Nat BiQuat where hPow := bqPow
instance : HMul Time BiQuat BiQuat where hMul := bqScale
instance : HMul BiQuat Time BiQuat where hMul b t := bqScale t b
instance : HMul Nat BiQuat BiQuat where hMul n b := bqScale (n : Time) b
instance : HMul BiQuat Nat BiQuat where hMul b n := bqScale (n : Time) b
instance : HMul Int BiQuat BiQuat where hMul n b := bqScale (n : Time) b
instance : HMul BiQuat Int BiQuat where hMul b n := bqScale (n : Time) b
instance (n : Nat) : OfNat BiQuat n where ofNat := ⟨⟨(n : Time), 0, 0, 0⟩, qZero⟩

instance : Mul Aff where mul := affMul

-- Targeted operator unfold lemmas (never unfold `Rat`'s `+ - * / ^` so `grind` stays intact)
theorem spin_add_eq (a b : Spin) : a + b = qAdd a b := rfl
theorem spin_sub_eq (a b : Spin) : a - b = qSub a b := rfl
theorem spin_neg_eq (a : Spin) : -a = qNeg a := rfl
theorem spin_mul_eq (a b : Spin) : a * b = qMul a b := rfl
theorem spin_pow_eq (a : Spin) (n : Nat) : a ^ n = qPow a n := rfl
theorem spin_smul_l (t : Time) (a : Spin) : t * a = qScale t a := rfl
theorem spin_smul_r (a : Spin) (t : Time) : a * t = qScale t a := rfl
theorem spin_nsmul_l (n : Nat) (a : Spin) : n * a = qScale (n : Time) a := rfl
theorem spin_nsmul_r (a : Spin) (n : Nat) : a * n = qScale (n : Time) a := rfl
theorem spin_ismul_l (n : Int) (a : Spin) : n * a = qScale (n : Time) a := rfl
theorem spin_ismul_r (a : Spin) (n : Int) : a * n = qScale (n : Time) a := rfl
theorem spin_ofNat_eq (n : Nat) : (OfNat.ofNat n : Spin) = ⟨(n : Time), 0, 0, 0⟩ := rfl

theorem dual_add_eq (a b : Dual) : a + b = dAdd a b := rfl
theorem dual_sub_eq (a b : Dual) : a - b = dSub a b := rfl
theorem dual_neg_eq (a : Dual) : -a = dNeg a := rfl
theorem dual_mul_eq (a b : Dual) : a * b = dMul a b := rfl
theorem dual_pow_eq (a : Dual) (n : Nat) : a ^ n = dPow a n := rfl
theorem dual_smul_l (t : Time) (a : Dual) : t * a = dScale t a := rfl
theorem dual_smul_r (a : Dual) (t : Time) : a * t = dScale t a := rfl
theorem dual_nsmul_l (n : Nat) (a : Dual) : n * a = dScale (n : Time) a := rfl
theorem dual_nsmul_r (a : Dual) (n : Nat) : a * n = dScale (n : Time) a := rfl
theorem dual_ismul_l (n : Int) (a : Dual) : n * a = dScale (n : Time) a := rfl
theorem dual_ismul_r (a : Dual) (n : Int) : a * n = dScale (n : Time) a := rfl
theorem dual_ofNat_eq (n : Nat) : (OfNat.ofNat n : Dual) = ⟨⟨(n : Time), 0, 0, 0⟩, qZero⟩ := rfl

theorem bq_add_eq (a b : BiQuat) : a + b = bqAdd a b := rfl
theorem bq_sub_eq (a b : BiQuat) : a - b = bqSub a b := rfl
theorem bq_neg_eq (a : BiQuat) : -a = bqNeg a := rfl
theorem bq_mul_eq (a b : BiQuat) : a * b = bqMul a b := rfl
theorem bq_pow_eq (a : BiQuat) (n : Nat) : a ^ n = bqPow a n := rfl
theorem bq_smul_l (t : Time) (a : BiQuat) : t * a = bqScale t a := rfl
theorem bq_smul_r (a : BiQuat) (t : Time) : a * t = bqScale t a := rfl
theorem bq_nsmul_l (n : Nat) (a : BiQuat) : n * a = bqScale (n : Time) a := rfl
theorem bq_nsmul_r (a : BiQuat) (n : Nat) : a * n = bqScale (n : Time) a := rfl
theorem bq_ismul_l (n : Int) (a : BiQuat) : n * a = bqScale (n : Time) a := rfl
theorem bq_ismul_r (a : BiQuat) (n : Int) : a * n = bqScale (n : Time) a := rfl
theorem bq_ofNat_eq (n : Nat) : (OfNat.ofNat n : BiQuat) = ⟨⟨(n : Time), 0, 0, 0⟩, qZero⟩ := rfl

theorem aff_mul_eq (a b : Aff) : a * b = affMul a b := rfl

-- =====================================================================
-- 4. CLEAN `N` SURFACE PRIMITIVES (Mapped 1-to-1 to `FTN.*`)
-- =====================================================================

-- Basis constants
abbrev qzero : Spin   := qZero
abbrev qone  : Spin   := qOne
abbrev qi    : Spin   := qI
abbrev qj    : Spin   := qJ
abbrev qk    : Spin   := qK

abbrev dzero : Dual   := dZero
abbrev done  : Dual   := dOne
abbrev tiny  : Dual   := dEps

abbrev bzero : BiQuat := bqZero
abbrev bone  : BiQuat := bqOne
abbrev wave  : BiQuat := bqI

-- Constructors
def q (w x y z : Time) : Spin := ⟨w, x, y, z⟩
def vec (x y z : Time) : Spin := ⟨0, x, y, z⟩
def dual (r e : Spin) : Dual := ⟨r, e⟩
def biquat (r m : Spin) : BiQuat := ⟨r, m⟩

-- Core operations from `FTN.Halting`, `FTN.E`, `FTN.Calculus`, `FTN.Spin`
abbrev flip (a : Spin) : Spin := qConj a
abbrev dflip (a : Dual) : Dual := dConj a
abbrev bflip (a : BiQuat) : BiQuat := bqQConj a

abbrev align (a b : Spin) : Time := qDot a b
abbrev energy (a : Spin) : Time := qNorm2 a
abbrev perp (a b : Spin) : Prop := qDot a b = 0
abbrev agree (a b : Spin) : Time := (1 + qDot a b) / 2

abbrev cross (a b : Spin) : Spin := qCross a b
abbrev twist (a b : Spin) : Spin := qComm a b
abbrev turn (u v : Spin) : Spin := qSpinConj u v

abbrev shift (a : Spin) : Dual := dTrans a
abbrev real (u : Spin) : Dual := dReal u
abbrev frame (u t : Spin) : Dual := rigidFrame u t
abbrev denergy (x : Dual) : Dual := dNorm2 x

abbrev flow (w : Spin) (t : Time) (n : Nat) : Spin := qExpSeries w t n
abbrev qexp (w : Spin) (n : Nat) : Spin := qExp w n

-- =====================================================================
-- 5. READABLE FORMATTING FOR `eval`
-- =====================================================================

private def showTime (t : Time) : String :=
  if t.den == 1 then toString t.num
  else s!"{t.num}/{t.den}"

instance : ToString Spin where
  toString s :=
    if s.w == 0 then
      s!"vec({showTime s.x}, {showTime s.y}, {showTime s.z})"
    else
      s!"q({showTime s.w}, {showTime s.x}, {showTime s.y}, {showTime s.z})"

instance : ToString Dual where
  toString d := s!"dual({d.real}, {d.eps})"

instance : ToString BiQuat where
  toString b := s!"biquat({b.re}, {b.im})"

-- =====================================================================
-- 6. AUTOMATIC DEDUCTION TACTIC (`ftn_auto` — ZERO `sorry`, ZERO CUSTOM AXIOMS)
-- =====================================================================

/-- Expand `NCore` + `FTN` algebraic operators down to `Rat` coordinates. -/
syntax "ftn_unfold" : tactic

macro_rules
  | `(tactic| ftn_unfold) =>
    `(tactic|
      simp +zetaDelta only [
        Pure3D, PureIm,
        spin_add_eq, spin_sub_eq, spin_neg_eq, spin_mul_eq, spin_pow_eq,
        spin_smul_l, spin_smul_r, spin_nsmul_l, spin_nsmul_r, spin_ismul_l, spin_ismul_r,
        spin_ofNat_eq,
        dual_add_eq, dual_sub_eq, dual_neg_eq, dual_mul_eq, dual_pow_eq,
        dual_smul_l, dual_smul_r, dual_nsmul_l, dual_nsmul_r, dual_ismul_l, dual_ismul_r,
        dual_ofNat_eq,
        bq_add_eq, bq_sub_eq, bq_neg_eq, bq_mul_eq, bq_pow_eq,
        bq_smul_l, bq_smul_r, bq_nsmul_l, bq_nsmul_r, bq_ismul_l, bq_ismul_r,
        bq_ofNat_eq,
        aff_mul_eq,
        q, vec, dual, biquat,
        qzero, qone, qi, qj, qk,
        dzero, done, tiny,
        bzero, bone, wave,
        flip, dflip, bflip,
        align, energy, perp, agree,
        cross, twist, turn,
        shift, real, frame, denergy,
        qPow, dPow, bqPow,
        dAdd, dSub, dNeg, dScale,
        bqAdd, bqSub, bqNeg, bqScale,
        qAdd, qSub, qNeg, qMul, qScale, qConj, qDot, qNorm2,
        qZero, qOne, qI, qJ, qK,
        qCross, qComm, qSpinConj,
        dMul, dConj, dNorm2, dZero, dOne, dEps, dTrans, dReal, rigidFrame,
        bqMul, bqQConj, bqZero, bqOne, bqI,
        affMul
      ] at *)

/-- Automatic zero-tactic deduction engine for `N` laws over `FTN`. -/
syntax "ftn_auto" : tactic

macro_rules
  | `(tactic| ftn_auto) =>
    `(tactic|
      first
        | rfl
        | decide
        | grind
        | (ftn_unfold; first
            | rfl
            | decide
            | grind
            | (apply QuatQ.ext <;> grind)
            | (apply DualQ.ext <;> apply QuatQ.ext <;> grind)
            | (apply BiQuatQ.ext <;> apply QuatQ.ext <;> grind)
            | (intro h;
               try (have := congrArg QuatQ.w h; have := congrArg QuatQ.x h;
                    have := congrArg QuatQ.y h; have := congrArg QuatQ.z h);
               try (have := congrArg DualQ.real h; have := congrArg DualQ.eps h);
               try (have := congrArg BiQuatQ.re h; have := congrArg BiQuatQ.im h);
               grind)
            | fail "ftn_auto could not prove this goal (conjecture may be false or missing a `require`/`hint`)"))

end NCore
