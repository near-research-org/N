import ProofConstruction.AllSyntax
import ProofConstruction.RationalNormalization
import Mathlib

/-!
The explicit Alpöge–Fable three-variable Jacobian counterexample, checked here
independently and translated compositionally into the existing proof language.

Sources (accessed 2026-11-01):
https://terrytao.wordpress.com/2026/07/21/a-digestion-of-the-jacobian-conjecture-counterexample/
https://github.com/sebmellen/jacobian-counterexample

The polynomial Jacobian is computed with `MvPolynomial.pderiv`. A separate
analytic derivative theorem identifies each entry with the corresponding
complex coordinate derivative. Native constructions take three supplied
construction operands; the mathematical coordinate names are not new glyphs.
The counterexample is an obstruction to a global inverse, not a result about RH.
-/
namespace Frontier.Jacobian
open MvPolynomial ProofConstruction ProofConstruction.AllSyntax
open RHSerialization.Native
noncomputable section

def mapValue {K : Type*} [CommRing K] (v : Fin 3 → K) : Fin 3 → K :=
  ![(1 + v 0 * v 1)^3 * v 2 + (v 1)^2 * (1 + v 0 * v 1) * (4 + 3 * v 0 * v 1),
    v 1 + 3 * v 0 * (1 + v 0 * v 1)^2 * v 2 + 3 * v 0 * (v 1)^2 * (4 + 3 * v 0 * v 1),
    2 * v 0 - 3 * (v 0)^2 * v 1 - (v 0)^3 * v 2]

abbrev Point := Fin 3 → ℂ
def F : Point → Point := mapValue
abbrev Poly := MvPolynomial (Fin 3) ℂ
def polynomials : Fin 3 → Poly := mapValue X
def formalJacobian : Matrix (Fin 3) (Fin 3) Poly :=
  fun i j => pderiv j (polynomials i)

theorem eval_polynomials (v : Point) (i : Fin 3) :
    eval v (polynomials i) = F v i := by
  fin_cases i <;> simp [polynomials, F, mapValue]

private theorem pderiv_numeral (i : Fin 3) (n : ℕ) [Nat.AtLeastTwo n] :
    pderiv i (OfNat.ofNat n : Poly) = 0 := by
  rw [← map_ofNat (C : ℂ →+* Poly) n]
  exact pderiv_C

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem formalJacobian_det : formalJacobian.det = -2 := by
  simp only [formalJacobian, Matrix.det_fin_three, polynomials, mapValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [map_add, map_sub, pderiv_mul, pderiv_pow,
    pderiv_one, pderiv_numeral _ 2, pderiv_numeral _ 3, pderiv_numeral _ 4,
    pderiv_X, Pi.single_apply, Fin.reduceEq,
    reduceIte, Nat.cast_ofNat]
  ring

/-- Actual complex coordinate differentiation of any polynomial agrees with pderiv. -/
theorem hasDerivAt_eval_update (p : Poly) (v : Point) (j : Fin 3) :
    HasDerivAt (fun t : ℂ => eval (Function.update v j t) p)
      (eval v (pderiv j p)) (v j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (v j) a
  | add p q hp hq =>
    convert hp.add hq using 1 <;> simp only [map_add]
    ext t
    rfl
  | mul_X p i hp =>
    by_cases h : i = j
    · subst i
      convert hp.mul (hasDerivAt_id (v j)) using 1 <;>
        simp [eval_mul, eval_X, mul_comm, add_comm]
      ext t
      rfl
    · simpa [pderiv_mul, eval_mul, eval_X, pderiv_X_of_ne h, Function.update_of_ne h,
        mul_comm] using
        hp.mul_const (v i)

def analyticJacobian (v : Point) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => deriv (fun t : ℂ => F (Function.update v j t) i) (v j)

theorem analyticJacobian_eq (v : Point) :
    analyticJacobian v = formalJacobian.map (eval v) := by
  ext i j
  change deriv (fun t : ℂ => F (Function.update v j t) i) (v j) =
    eval v (pderiv j (polynomials i))
  simpa only [eval_polynomials] using (hasDerivAt_eval_update (polynomials i) v j).deriv

theorem analyticJacobian_det (v : Point) : (analyticJacobian v).det = -2 := by
  rw [analyticJacobian_eq]
  change ((eval v).mapMatrix formalJacobian).det = -2
  rw [← (eval v).map_det, formalJacobian_det]
  simp

theorem analyticJacobian_nonzero (v : Point) : (analyticJacobian v).det ≠ 0 := by
  rw [analyticJacobian_det]
  norm_num

def point0 : Point := ![0, 0, -1/4]
def pointA : Point := ![1, -3/2, 13/2]
def pointB : Point := ![-1, 3/2, 13/2]
def commonImage : Point := ![-1/4, 0, 0]

theorem point0_image : F point0 = commonImage := by
  ext i; fin_cases i <;> norm_num [F, mapValue, point0, commonImage]
theorem pointA_image : F pointA = commonImage := by
  ext i; fin_cases i <;> norm_num [F, mapValue, pointA, commonImage]
theorem pointB_image : F pointB = commonImage := by
  ext i; fin_cases i <;> norm_num [F, mapValue, pointB, commonImage]
theorem pointA_ne_pointB : pointA ≠ pointB := by
  intro h
  have h0 := congrFun h 0
  norm_num [pointA, pointB] at h0

theorem not_injective : ¬ Function.Injective F := by
  intro h
  exact pointA_ne_pointB (h (pointA_image.trans pointB_image.symm))

/-- There is no global left inverse of any kind, hence no polynomial inverse. -/
theorem no_global_left_inverse : ¬ ∃ G : Point → Point, Function.LeftInverse G F := by
  rintro ⟨G, hG⟩
  exact not_injective hG.injective

theorem complex_jacobian_counterexample :
    (∀ v, (analyticJacobian v).det = -2) ∧ ¬ Function.Injective F :=
  ⟨analyticJacobian_det, not_injective⟩

/-- Rational constants enter through the previously certified prime-factor reification. -/
def rational (z : ℂ) (q : ℚ) : Construction z :=
  ⟨ofExpr (RationalNormalization.reify q), q,
    legacy_derivation (RationalNormalization.reify_derives q z)⟩

def square {z : ℂ} (a : Construction z) : Construction z := a.spin a
def cube {z : ℂ} (a : Construction z) : Construction z := (square a).spin a
def subtract {z : ℂ} (a b : Construction z) : Construction z :=
  a.wind ((rational z (-1)).spin b)

/-- All arithmetic is composed from existing constructions, including at zero. -/
def buildMap {z : ℂ} (x y w : Construction z) : Fin 3 → Construction z :=
  let u := (rational z 1).wind (x.spin y)
  let c := (rational z 4).wind (((rational z 3).spin x).spin y)
  ![((cube u).spin w).wind (((square y).spin u).spin c),
    (y.wind ((((rational z 3).spin x).spin (square u)).spin w)).wind
      ((((rational z 3).spin x).spin (square y)).spin c),
    subtract (subtract ((rational z 2).spin x) (((rational z 3).spin (square x)).spin y))
      ((cube x).spin w)]

theorem buildMap_value {z : ℂ} (x y w : Construction z) (i : Fin 3) :
    (buildMap x y w i).value = F ![x.value, y.value, w.value] i := by
  fin_cases i <;>
    simp [buildMap, square, cube, subtract, rational, Construction.wind, Construction.spin,
      F, mapValue] <;> ring

theorem buildMap_derives {z : ℂ} (x y w : Construction z) (i : Fin 3) :
    Derives z (buildMap x y w i).term (F ![x.value, y.value, w.value] i) := by
  rw [← buildMap_value]
  exact (buildMap x y w i).proof

def input0 (z : ℂ) : Fin 3 → Construction z :=
  ![rational z 0, rational z 0, rational z (-1/4)]
def inputA (z : ℂ) : Fin 3 → Construction z :=
  ![rational z 1, rational z (-3/2), rational z (13/2)]
def inputB (z : ℂ) : Fin 3 → Construction z :=
  ![rational z (-1), rational z (3/2), rational z (13/2)]
def output (z : ℂ) (a : Fin 3 → Construction z) : Fin 3 → Construction z :=
  buildMap (a 0) (a 1) (a 2)

theorem inputA_values (z : ℂ) : (fun i => (inputA z i).value) = pointA := by
  ext i; fin_cases i <;> norm_num [inputA, rational, pointA]
theorem inputB_values (z : ℂ) : (fun i => (inputB z i).value) = pointB := by
  ext i; fin_cases i <;> norm_num [inputB, rational, pointB]
theorem input0_values (z : ℂ) : (fun i => (input0 z i).value) = point0 := by
  ext i; fin_cases i <;> norm_num [input0, rational, point0]

theorem output_value (z : ℂ) (a : Fin 3 → Construction z) (i : Fin 3) :
    (output z a i).value = F (fun j => (a j).value) i := by
  rw [output, buildMap_value]
  congr 2
  ext j
  fin_cases j <;> rfl

theorem outputA_derives (z : ℂ) (i : Fin 3) :
    Derives z (output z (inputA z) i).term (commonImage i) := by
  have hv := output_value z (inputA z) i
  rw [inputA_values, pointA_image] at hv
  rw [← hv]
  exact (output z (inputA z) i).proof

theorem outputB_derives (z : ℂ) (i : Fin 3) :
    Derives z (output z (inputB z) i).term (commonImage i) := by
  have hv := output_value z (inputB z) i
  rw [inputB_values, pointB_image] at hv
  rw [← hv]
  exact (output z (inputB z) i).proof

theorem output0_derives (z : ℂ) (i : Fin 3) :
    Derives z (output z (input0 z) i).term (commonImage i) := by
  have hv := output_value z (input0 z) i
  rw [input0_values, point0_image] at hv
  rw [← hv]
  exact (output z (input0 z) i).proof

/-- The collisions are equations of native construction trees, coordinate by coordinate. -/
theorem collision_equations (z : ℂ) (i : Fin 3) :
    Equation z (output z (inputA z) i).term (output z (inputB z) i).term :=
  .common (outputA_derives z i) (outputB_derives z i)

theorem three_input_collision_equations (z : ℂ) (i : Fin 3) :
    Equation z (output z (input0 z) i).term (output z (inputA z) i).term ∧
      Equation z (output z (inputA z) i).term (output z (inputB z) i).term :=
  ⟨.common (output0_derives z i) (outputA_derives z i), collision_equations z i⟩

/-- Their first input coordinates cannot be identified as equal constructions. -/
theorem input_constructions_distinct (z : ℂ) :
    ¬ Equation z (inputA z 0).term (inputB z 0).term := by
  intro h
  have hv := h.values_equal (inputA z 0).sound (inputB z 0).sound
  norm_num [inputA, inputB, rational] at hv

#print axioms formalJacobian_det
#print axioms hasDerivAt_eval_update
#print axioms analyticJacobian_det
#print axioms analyticJacobian_nonzero
#print axioms complex_jacobian_counterexample
#print axioms no_global_left_inverse
#print axioms buildMap_derives
#print axioms collision_equations
#print axioms three_input_collision_equations
#print axioms input_constructions_distinct

end
end Frontier.Jacobian
