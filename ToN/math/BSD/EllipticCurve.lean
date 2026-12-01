import Kernel

/-! Exact rational arithmetic on Weierstrass models. The height interface records
a rational-valued pairing on generator coordinates; numerical point calculations
below certify group operations independently of height or rank hypotheses. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace BSD

structure Weierstrass where
  a₁ : Rat
  a₂ : Rat
  a₃ : Rat
  a₄ : Rat
  a₆ : Rat
  deriving DecidableEq, Repr

@[ton_unfold] def OnCurve (E : Weierstrass) (x y : Rat) : Prop :=
  y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆

@[ton_unfold] def b₂ (E : Weierstrass) : Rat := E.a₁^2 + 4*E.a₂
@[ton_unfold] def b₄ (E : Weierstrass) : Rat := E.a₁*E.a₃ + 2*E.a₄
@[ton_unfold] def b₆ (E : Weierstrass) : Rat := E.a₃^2 + 4*E.a₆
@[ton_unfold] def b₈ (E : Weierstrass) : Rat :=
  E.a₁^2*E.a₆ + 4*E.a₂*E.a₆ - E.a₁*E.a₃*E.a₄ + E.a₂*E.a₃^2 - E.a₄^2
@[ton_unfold] def c₄ (E : Weierstrass) : Rat := b₂ E ^ 2 - 24*b₄ E
@[ton_unfold] def c₆ (E : Weierstrass) : Rat := -(b₂ E ^ 3) + 36*b₂ E*b₄ E - 216*b₆ E
@[ton_unfold] def disc (E : Weierstrass) : Rat :=
  -(b₂ E ^ 2)*b₈ E - 8*b₄ E ^ 3 - 27*b₆ E ^ 2 + 9*b₂ E*b₄ E*b₆ E

structure ShortWeierstrass where
  A : Rat
  B : Rat

@[ton_unfold] def ShortWeierstrass.onCurve (E : ShortWeierstrass) (X Y : Rat) : Prop :=
  Y^2 = X^3 + E.A*X + E.B

@[ton_unfold] def shortModel (E : Weierstrass) : ShortWeierstrass := ⟨-27*c₄ E, -54*c₆ E⟩

law tate_b8 (E : Weierstrass) : 4*b₈ E = b₂ E*b₆ E - b₄ E ^ 2
set_option maxRecDepth 16384 in
law tate_discriminant (E : Weierstrass) : 1728*disc E = c₄ E ^ 3 - c₆ E ^ 2

law general_to_short (E : Weierstrass) (x y : Rat) given (OnCurve E x y) :
  (shortModel E).onCurve (36*x + 3*b₂ E) (108*(2*y + E.a₁*x + E.a₃))

@[ton_unfold] def ecNeg (E : Weierstrass) (x y : Rat) : Rat := -y - E.a₁*x - E.a₃
@[ton_unfold] def chordSlope (x₁ y₁ x₂ y₂ : Rat) : Rat := (y₂-y₁)/(x₂-x₁)
@[ton_unfold] def tangentSlope (E : Weierstrass) (x y : Rat) : Rat :=
  (3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y)/(2*y + E.a₁*x + E.a₃)
@[ton_unfold] def lineSumX (E : Weierstrass) (m x₁ x₂ : Rat) : Rat :=
  m^2 + E.a₁*m - E.a₂ - x₁ - x₂
@[ton_unfold] def lineSumY (E : Weierstrass) (m x₁ y₁ x₃ : Rat) : Rat :=
  ecNeg E x₃ (y₁ + m*(x₃-x₁))
@[ton_unfold] def ecAddX (E : Weierstrass) (x₁ y₁ x₂ y₂ : Rat) : Rat :=
  lineSumX E (chordSlope x₁ y₁ x₂ y₂) x₁ x₂
@[ton_unfold] def ecAddY (E : Weierstrass) (x₁ y₁ x₂ y₂ : Rat) : Rat :=
  lineSumY E (chordSlope x₁ y₁ x₂ y₂) x₁ y₁ (ecAddX E x₁ y₁ x₂ y₂)
@[ton_unfold] def ecDblX (E : Weierstrass) (x y : Rat) : Rat :=
  lineSumX E (tangentSlope E x y) x x
@[ton_unfold] def ecDblY (E : Weierstrass) (x y : Rat) : Rat :=
  lineSumY E (tangentSlope E x y) x y (ecDblX E x y)

law ecNeg_onCurve (E : Weierstrass) (x y : Rat) given (OnCurve E x y) :
  OnCurve E x (ecNeg E x y)
law ecNeg_involutive (E : Weierstrass) (x y : Rat) : ecNeg E x (ecNeg E x y) = y

law ecAdd_onCurve (E : Weierstrass) (x₁ y₁ x₂ y₂ : Rat)
    given (OnCurve E x₁ y₁) (OnCurve E x₂ y₂) (x₂-x₁ ≠ 0) :
  OnCurve E (ecAddX E x₁ y₁ x₂ y₂) (ecAddY E x₁ y₁ x₂ y₂)

law ecDbl_onCurve (E : Weierstrass) (x y : Rat)
    given (OnCurve E x y) (2*y + E.a₁*x + E.a₃ ≠ 0) :
  OnCurve E (ecDblX E x y) (ecDblY E x y)

law ecAdd_comm (E : Weierstrass) (x₁ y₁ x₂ y₂ : Rat) given (x₁ ≠ x₂) :
  ecAddX E x₁ y₁ x₂ y₂ = ecAddX E x₂ y₂ x₁ y₁ ∧
  ecAddY E x₁ y₁ x₂ y₂ = ecAddY E x₂ y₂ x₁ y₁

/-! Adjoin the point at infinity to implement the inverse and vertical-tangent
branches. Iteration starts at infinity, so each benchmark tests the actual sum. -/

inductive ECPoint where
  | infinity
  | affine (x y : Rat)
  deriving DecidableEq, Repr

def pointAdd (E : Weierstrass) : ECPoint → ECPoint → ECPoint
  | .infinity, Q => Q
  | P, .infinity => P
  | .affine x y, .affine u v =>
    if x = u then
      if v = ecNeg E x y then .infinity else .affine (ecDblX E x y) (ecDblY E x y)
    else .affine (ecAddX E x y u v) (ecAddY E x y u v)

def multiple (E : Weierstrass) (P : ECPoint) : Nat → ECPoint
  | 0 => .infinity
  | n+1 => pointAdd E (multiple E P n) P

def E11 : Weierstrass := ⟨0,-1,1,-10,-20⟩
def E37a : Weierstrass := ⟨0,0,1,-1,0⟩
def E389a : Weierstrass := ⟨0,1,1,-2,0⟩

/-- The conductor of 11a1 is 11. Its displayed model has discriminant −11⁵. -/
theorem benchmark_discriminants : disc E11 = -161051 ∧ disc E37a = 37 ∧ disc E389a = 389 := by
  decide +kernel

theorem E11_multiples :
    OnCurve E11 5 5 ∧ multiple E11 (.affine 5 5) 2 = .affine 16 (-61) ∧
    multiple E11 (.affine 5 5) 3 = .affine 16 60 ∧
    multiple E11 (.affine 5 5) 4 = .affine 5 (ecNeg E11 5 5) ∧ ecNeg E11 5 5 = -6 ∧
    multiple E11 (.affine 5 5) 5 = .infinity := by
  let P := ECPoint.affine 5 5
  have step₂ : multiple E11 P 2 = .affine 16 (-61) := by decide +kernel
  have step₃ : multiple E11 P 3 = .affine 16 60 := by
    change pointAdd E11 (multiple E11 P 2) P = _
    rw [step₂]
    decide +kernel
  have step₄ : multiple E11 P 4 = .affine 5 (ecNeg E11 5 5) := by
    change pointAdd E11 (multiple E11 P 3) P = _
    rw [step₃]
    decide +kernel
  have step₅ : multiple E11 P 5 = .infinity := by
    change pointAdd E11 (multiple E11 P 4) P = _
    rw [step₄]
    decide +kernel
  exact ⟨by unfold OnCurve; decide +kernel, step₂, step₃, step₄, by decide +kernel, step₅⟩

theorem E11_exact_order_five :
    multiple E11 (.affine 5 5) 5 = .infinity ∧
      ∀ n, 0 < n → n < 5 → multiple E11 (.affine 5 5) n ≠ .infinity := by
  obtain ⟨_, step₂, step₃, step₄, _, step₅⟩ := E11_multiples
  refine ⟨step₅, ?_⟩
  intro n hn hn'
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · decide +kernel
  · rw [step₂]
    intro h
    cases h
  · rw [step₃]
    intro h
    cases h
  · rw [step₄]
    intro h
    cases h

theorem E37a_multiples :
    OnCurve E37a 0 0 ∧ multiple E37a (.affine 0 0) 2 = .affine 1 0 ∧ OnCurve E37a 1 0 ∧
    multiple E37a (.affine 0 0) 3 = .affine (-1) (-1) ∧ OnCurve E37a (-1) (-1) ∧
    multiple E37a (.affine 0 0) 4 = .affine 2 (-3) ∧ OnCurve E37a 2 (-3) := by
  let P := ECPoint.affine 0 0
  have step₂ : multiple E37a P 2 = .affine 1 0 := by decide +kernel
  have step₃ : multiple E37a P 3 = .affine (-1) (-1) := by
    change pointAdd E37a (multiple E37a P 2) P = _
    rw [step₂]
    decide +kernel
  have step₄ : multiple E37a P 4 = .affine 2 (-3) := by
    change pointAdd E37a (multiple E37a P 3) P = _
    rw [step₃]
    decide +kernel
  exact ⟨by unfold OnCurve; decide +kernel, step₂, by unfold OnCurve; decide +kernel,
    step₃, by unfold OnCurve; decide +kernel, step₄, by unfold OnCurve; decide +kernel⟩

theorem E389a_generators : OnCurve E389a (-1) 1 ∧ OnCurve E389a 0 0 := by
  unfold OnCurve
  decide +kernel

theorem E389a_combinations :
    pointAdd E389a (.affine (-1) 1) (.affine 0 0) = .affine 1 0 ∧ OnCurve E389a 1 0 ∧
    pointAdd E389a (.affine (-1) 1) (.affine 0 (ecNeg E389a 0 0)) = .affine 4 8 ∧
    OnCurve E389a 4 8 ∧
    multiple E389a (.affine (-1) 1) 2 = .affine (10/9) (-35/27) ∧
    OnCurve E389a (10/9) (-35/27) ∧
    multiple E389a (.affine 0 0) 2 = .affine 3 5 ∧ OnCurve E389a 3 5 := by
  unfold OnCurve
  decide +kernel

/-! Affine charts of the 2-isogeny and its dual. Apply the same isogeny on
the target, then use the change of coordinates (X,Y) ↦ (X/4,Y/8). -/

@[ton_unfold] def torsionModel (a b : Rat) : Weierstrass := ⟨0,a,0,b,0⟩
@[ton_unfold] def isogenousModel (a b : Rat) : Weierstrass := torsionModel (-2*a) (a^2-4*b)
@[ton_unfold] def phi (b x y : Rat) : Rat × Rat := (y^2/x^2, y*(b-x^2)/x^2)
@[ton_unfold] def dualPhi (a b x y : Rat) : Rat × Rat :=
  let Q := phi (a^2-4*b) x y
  (Q.1/4, Q.2/8)

law isogeny_onCurve (a b x y : Rat) given (OnCurve (torsionModel a b) x y) (x ≠ 0) :
  OnCurve (isogenousModel a b) (phi b x y).1 (phi b x y).2

law dualIsogeny_onCurve (a b x y : Rat) given (OnCurve (isogenousModel a b) x y) (x ≠ 0) :
  OnCurve (torsionModel a b) (dualPhi a b x y).1 (dualPhi a b x y).2

@[ton_unfold] def descentQuartic (a b d u w : Rat) : Prop :=
  d*w^2 = d^2*u^4 + a*d*u^2 + b

@[ton_unfold] def descentCover (d u w : Rat) : Rat × Rat := (d*u^2, d*u*w)

law descent_cover_onCurve (a b d u w : Rat) given (descentQuartic a b d u w) :
  OnCurve (torsionModel a b) (descentCover d u w).1 (descentCover d u w).2

open Kernel.Operators

/-- Rational-valued model of a symmetric positive definite height pairing.
Bilinearity in the second argument follows from symmetry. -/
structure HeightPairing (r : Nat) where
  pair : Vec r → Vec r → Rat
  symmetric : ∀ u v, pair u v = pair v u
  add_left : ∀ u v z, pair (vecAdd u v) z = pair u z + pair v z
  scale_left : ∀ (s : Rat) u v, pair (vecScale s u) v = s * pair u v
  positive : ∀ u, u ≠ vecZero → 0 < pair u u

def HeightPairing.height {r : Nat} (H : HeightPairing r) (v : Vec r) : Rat := H.pair v v

theorem HeightPairing.parallelogram {r : Nat} (H : HeightPairing r) (u v : Vec r) :
    H.height (vecAdd u v) + H.height (vecSub u v) = 2*H.height u + 2*H.height v := by
  have sub : vecSub u v = vecAdd u (vecScale (-1) v) := by
    funext i
    change u i - v i = u i + (-1)*(v i)
    ton_prove
  have addRight (x y z : Vec r) : H.pair x (vecAdd y z) = H.pair x y + H.pair x z := by
    rw [H.symmetric x, H.add_left, H.symmetric y x, H.symmetric z x]
  have scaleRight (c : Rat) (x y : Vec r) : H.pair x (vecScale c y) = c * H.pair x y := by
    rw [H.symmetric x, H.scale_left, H.symmetric y x]
  simp only [HeightPairing.height, sub, H.add_left, addRight, H.scale_left, scaleRight]
  ton_prove

@[ton_unfold] def reg2 (h11 h12 h22 : Rat) : Rat := h11*h22 - h12*h12

@[ton_unfold] def heightForm (h11 h12 h22 s t : Rat) : Rat :=
  h11*s^2 + 2*h12*s*t + h22*t^2

theorem reg2_nonneg (h11 h12 h22 : Rat)
    (psd : ∀ s t, 0 ≤ heightForm h11 h12 h22 s t) : 0 ≤ reg2 h11 h12 h22 := by
  have diag : 0 ≤ h11 := by
    have q := psd 1 0
    ton_nonneg using [q]
  by_cases h : h11 = 0
  · subst h11
    have q := psd (-(h22+1)) (2*h12)
    have eqn : heightForm 0 h12 h22 (-(h22+1)) (2*h12) = 4 * reg2 0 h12 h22 := by ton_prove
    rw [eqn] at q
    exact Rat.le_of_mul_le_mul_left (c := 4) (by simpa only [Rat.mul_zero] using q) (by decide)
  · have hp : 0 < h11 := Rat.lt_of_le_of_ne diag (Ne.symm h)
    have q := psd (-h12) h11
    have eqn : heightForm h11 h12 h22 (-h12) h11 = h11 * reg2 h11 h12 h22 := by ton_prove
    rw [eqn] at q
    exact Rat.le_of_mul_le_mul_left (c := h11) (by simpa only [Rat.mul_zero] using q) hp

theorem reg2_pos_of_strict (h11 h12 h22 : Rat)
    (pd : ∀ s t, (s ≠ 0 ∨ t ≠ 0) → 0 < heightForm h11 h12 h22 s t) :
    0 < reg2 h11 h12 h22 := by
  have hp : 0 < h11 := by
    have q := pd 1 0 (.inl (by decide +kernel))
    ton_nonneg using [q]
  have q := pd (-h12) h11 (.inr (Rat.ne_of_gt hp))
  have eqn : heightForm h11 h12 h22 (-h12) h11 = h11 * reg2 h11 h12 h22 := by ton_prove
  rw [eqn] at q
  exact (Rat.mul_pos_iff_of_pos_left hp).mp q

#print axioms tate_b8
#print axioms tate_discriminant
#print axioms general_to_short
#print axioms ecNeg_onCurve
#print axioms ecNeg_involutive
#print axioms ecAdd_onCurve
#print axioms ecDbl_onCurve
#print axioms ecAdd_comm
#print axioms benchmark_discriminants
#print axioms E11_multiples
#print axioms E11_exact_order_five
#print axioms E37a_multiples
#print axioms E389a_generators
#print axioms E389a_combinations
#print axioms isogeny_onCurve
#print axioms dualIsogeny_onCurve
#print axioms descent_cover_onCurve
#print axioms HeightPairing.parallelogram
#print axioms reg2_nonneg
#print axioms reg2_pos_of_strict

end BSD
