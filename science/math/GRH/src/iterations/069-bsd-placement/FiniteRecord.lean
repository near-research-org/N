import Kernel
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

open N1

namespace N.BSDLocal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def flowerValue : Flower → ℕ
  | .center children =>
      (children.map fun child => Nat.nth Nat.Prime (flowerValue child - 1)).prod

theorem flowerValue_placement {a b : Flower} (h : Placement a b) :
    flowerValue a = flowerValue b := by
  induction h with
  | refl => rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap before a b after =>
    simp only [flowerValue, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ring
  | inside before after h ih =>
    simp only [flowerValue, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [ih]

noncomputable def lineValue : Shape → ℕ :=
  Quotient.lift flowerValue (fun _ _ => flowerValue_placement)

theorem flowerValue_merge (a b : Flower) :
    flowerValue (a.merge b) = flowerValue a * flowerValue b := by
  cases a
  cases b
  simp [Flower.merge, flowerValue, List.map_append, List.prod_append]

noncomputable def flowerResidue (f : Flower) : ZMod 5 := flowerValue f

theorem flowerResidue_merge (a b : Flower) :
    flowerResidue (a.merge b) = flowerResidue a * flowerResidue b := by
  simp [flowerResidue, flowerValue_merge]

def oneFlower : Flower := .center []
def twoFlower : Flower := .center [oneFlower]
def threeFlower : Flower := .center [twoFlower]
def fourFlower : Flower := .center [oneFlower, oneFlower]
def fiveFlower : Flower := .center [threeFlower]
def sevenFlower : Flower := .center [fourFlower]
def eightFlower : Flower := .center [oneFlower, oneFlower, oneFlower]

theorem first_flower_values :
    flowerValue oneFlower = 1 ∧ flowerValue twoFlower = 2 ∧
    flowerValue threeFlower = 3 ∧ flowerValue fourFlower = 4 ∧
    flowerValue fiveFlower = 5 ∧ flowerValue sevenFlower = 7 ∧
    flowerValue eightFlower = 8 := by
  norm_num [oneFlower, twoFlower, threeFlower, fourFlower, fiveFlower,
    sevenFlower, eightFlower, flowerValue]

theorem seven_next_eight : Claim.holds lineValue (.next sevenFlower eightFlower) := by
  change flowerValue eightFlower = flowerValue sevenFlower + 1
  rw [first_flower_values.2.2.2.2.2.2, first_flower_values.2.2.2.2.2.1]

def curve : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, -1, 0⟩

theorem curve_discriminant : curve.Δ = 4 := by
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

instance : curve.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr (show curve.Δ ≠ 0 by rw [curve_discriminant]; decide)

theorem curve_equation (x y : ZMod 5) :
    curve.toAffine.Equation x y ↔ y ^ 2 + x = x ^ 3 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [curve, WeierstrassCurve.toAffine, zero_mul, add_zero, neg_one_mul]
  constructor <;> intro h <;> linear_combination h

def affinePairs : Finset (ZMod 5 × ZMod 5) :=
  Finset.univ.filter fun xy => xy.2 ^ 2 + xy.1 = xy.1 ^ 3

theorem affine_pairs_exact :
    affinePairs = {(0, 0), (1, 0), (2, 1), (2, 4), (3, 2), (3, 3), (4, 0)} := by
  decide

theorem affine_pairs_card : affinePairs.card = 7 := by decide

noncomputable def curvePointsEquiv : curve.toAffine.Point ≃ WithZero ↥affinePairs :=
  curve.toAffine.pointEquiv.trans <|
    (Equiv.subtypeEquivProp (by ext xy; simp [affinePairs, curve_equation])).optionCongr

theorem curve_points_card : Nat.card curve.toAffine.Point = 8 := by
  rw [Nat.card_congr curvePointsEquiv]
  change Nat.card (Option ↥affinePairs) = 8
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, affine_pairs_card]

theorem curve_points_flower : Nat.card curve.toAffine.Point = flowerValue eightFlower := by
  rw [curve_points_card, first_flower_values.2.2.2.2.2.2]

theorem curve_trace : (5 : ℤ) + 1 - Nat.card curve.toAffine.Point = -2 := by
  rw [curve_points_card]
  norm_num

noncomputable def pointCountPolynomial : Polynomial ℤ :=
  1 - Polynomial.C ((5 : ℤ) + 1 - Nat.card curve.toAffine.Point) * Polynomial.X +
    Polynomial.C 5 * Polynomial.X ^ 2

theorem pointCountPolynomial_eq :
    pointCountPolynomial = 1 + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 5 * Polynomial.X ^ 2 := by
  have h8 : ((Nat.card curve.toAffine.Point : ℤ)) = 8 := by
    rw [curve_points_card]; norm_num
  simp [pointCountPolynomial, h8]

def companion (a q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -q; 1, a]

theorem curve_reciprocal_determinant :
    (1 - (Polynomial.X : Polynomial ℤ) •
      (companion (-2) 5).map (Polynomial.C : ℤ →+* Polynomial ℤ)).det =
        pointCountPolynomial := by
  rw [pointCountPolynomial_eq]
  simp [companion, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

noncomputable def pairEnergy (a q : ℝ) (x y : ℂ) : ℝ :=
  Complex.normSq (x + (↑(a / 2) : ℂ) * y) +
    (q - a ^ 2 / 4) * Complex.normSq y

theorem pairEnergy_pos {a q : ℝ} (h : a ^ 2 < 4 * q)
    {x y : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < pairEnergy a q x y := by
  have hq : 0 < q - a ^ 2 / 4 := by linarith
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    simpa [pairEnergy] using Complex.normSq_pos.mpr hx
  · have hypos : 0 < Complex.normSq y :=
      Complex.normSq_pos.mpr hy
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos hq hypos)

theorem pairEnergy_scale (a q : ℝ) (x y z : ℂ) :
    pairEnergy a q (z * x) (z * y) = Complex.normSq z * pairEnergy a q x y := by
  have he : z * x + (↑(a / 2) : ℂ) * (z * y) =
      z * (x + (↑(a / 2) : ℂ) * y) := by ring
  simp only [pairEnergy, he, Complex.normSq_mul]
  ring

theorem companion_energy (a q : ℝ) (x y : ℂ) :
    pairEnergy a q (-(q : ℂ) * y) (x + (a : ℂ) * y) = q * pairEnergy a q x y := by
  simp only [pairEnergy, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem companion_eigenvalue_normSq {a q : ℝ} (h : a ^ 2 < 4 * q)
    {x y z : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hx : -(q : ℂ) * y = z * x) (hy : x + (a : ℂ) * y = z * y) :
    Complex.normSq z = q := by
  have he := companion_energy a q x y
  rw [hx, hy, pairEnergy_scale] at he
  exact mul_right_cancel₀ (ne_of_gt (pairEnergy_pos h hxy)) he

theorem curve_eigenvalue_normSq {x y z : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hx : -5 * y = z * x) (hy : x - 2 * y = z * y) :
    Complex.normSq z = 5 := by
  apply companion_eigenvalue_normSq (a := -2) (q := 5) (by norm_num) hxy
  · simpa using hx
  · simpa [sub_eq_add_neg] using hy

#print axioms flowerValue_placement
#print axioms flowerResidue_merge
#print axioms seven_next_eight
#print axioms curve_points_card
#print axioms curve_points_flower
#print axioms curve_trace
#print axioms curve_reciprocal_determinant
#print axioms pairEnergy_pos
#print axioms companion_energy
#print axioms companion_eigenvalue_normSq
#print axioms curve_eigenvalue_normSq

end N.BSDLocal
