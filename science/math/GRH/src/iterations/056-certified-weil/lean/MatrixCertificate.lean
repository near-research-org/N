import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

open Finset

namespace WeilCertificate

def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

def squareNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

theorem quad_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (A + B) x = quad A x + quad B x := by
  simp [quad, mul_add, add_mul, sum_add_distrib]

theorem quad_diag {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    quad (fun i j => if i = j then c else 0) x = c * squareNorm x := by
  simp only [quad, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
  unfold squareNorm
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

def ldlt {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ k, L i k * D k * L j k

theorem quad_ldlt {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D x : Fin n → ℝ) :
    quad (ldlt L D) x = ∑ k, D k * (∑ i, x i * L i k) ^ 2 := by
  unfold quad ldlt
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp_rw [pow_two, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

theorem ldlt_nonneg {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (hD : ∀ k, 0 ≤ D k) (x : Fin n → ℝ) :
    0 ≤ quad (ldlt L D) x := by
  rw [quad_ldlt]
  exact sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)

theorem quad_entry_error {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hE : ∀ i j, |E i j| ≤ η) (x : Fin n → ℝ) :
    |quad E x| ≤ (n : ℝ) * η * squareNorm x := by
  have hcauchy : (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * squareNorm x := by
    have h := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (Fin n)))
      (f := fun i => |x i|) (g := fun _ => (1 : ℝ))
    simpa [squareNorm, sq_abs, mul_comm] using h
  calc
    |quad E x| ≤ ∑ i, ∑ j, |x i * E i j * x j| := by
      unfold quad
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, η * |x i| * |x j| := by
      gcongr with i hi j hj
      rw [abs_mul, abs_mul]
      calc
        |x i| * |E i j| * |x j| ≤ |x i| * η * |x j| := by gcongr; exact hE i j
        _ = η * |x i| * |x j| := by ring
    _ = η * (∑ i, |x i|) ^ 2 := by
      rw [pow_two]
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ ≤ η * ((n : ℝ) * squareNorm x) := mul_le_mul_of_nonneg_left hcauchy hη
    _ = (n : ℝ) * η * squareNorm x := by ring

structure LDLData (n : ℕ) where
  lo : Matrix (Fin n) (Fin n) ℚ
  hi : Matrix (Fin n) (Fin n) ℚ
  L : Matrix (Fin n) (Fin n) ℚ
  D : Fin n → ℚ
  shift : ℚ
  error : ℚ

namespace LDLData

def midpoint {n : ℕ} (c : LDLData n) (i j : Fin n) : ℚ := (c.lo i j + c.hi i j) / 2
def radius {n : ℕ} (c : LDLData n) (i j : Fin n) : ℚ := (c.hi i j - c.lo i j) / 2
def factor {n : ℕ} (c : LDLData n) (i j : Fin n) : ℚ := ∑ k, c.L i k * c.D k * c.L j k
def residual {n : ℕ} (c : LDLData n) (i j : Fin n) : ℚ :=
  c.midpoint i j - (if i = j then c.shift else 0) - c.factor i j

def Valid {n : ℕ} (c : LDLData n) : Prop :=
  0 ≤ c.error ∧
  (∀ i, 0 ≤ c.D i) ∧
  (∀ i, c.L i i = 1) ∧
  (∀ t : Fin n × Fin n, t.1 < t.2 → c.L t.1 t.2 = 0) ∧
  (∀ t : Fin n × Fin n, c.lo t.1 t.2 = c.lo t.2 t.1 ∧ c.hi t.1 t.2 = c.hi t.2 t.1) ∧
  (∀ t : Fin n × Fin n, c.lo t.1 t.2 ≤ c.hi t.1 t.2) ∧
  (∀ t : Fin n × Fin n, |c.residual t.1 t.2| + c.radius t.1 t.2 ≤ c.error)

set_option maxSynthPendingDepth 64 in
instance {n : ℕ} (c : LDLData n) : Decidable c.Valid := by
  unfold Valid
  letI : Decidable (0 ≤ c.error) := inferInstance
  letI : Decidable (∀ i, 0 ≤ c.D i) := inferInstance
  letI : Decidable (∀ i, c.L i i = 1) := inferInstance
  letI : Decidable (∀ t : Fin n × Fin n, t.1 < t.2 → c.L t.1 t.2 = 0) := inferInstance
  letI : Decidable (∀ t : Fin n × Fin n, c.lo t.1 t.2 = c.lo t.2 t.1 ∧ c.hi t.1 t.2 = c.hi t.2 t.1) := inferInstance
  letI : Decidable (∀ t : Fin n × Fin n, c.lo t.1 t.2 ≤ c.hi t.1 t.2) := inferInstance
  letI : Decidable (∀ t : Fin n × Fin n, |c.residual t.1 t.2| + c.radius t.1 t.2 ≤ c.error) := inferInstance
  infer_instance

def check {n : ℕ} (c : LDLData n) : Bool := decide c.Valid

theorem check_eq_true_iff {n : ℕ} (c : LDLData n) : c.check = true ↔ c.Valid := by
  exact decide_eq_true_iff

def Encloses {n : ℕ} (c : LDLData n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, (c.lo i j : ℝ) ≤ A i j ∧ A i j ≤ (c.hi i j : ℝ)

theorem factor_cast {n : ℕ} (c : LDLData n) (i j : Fin n) :
    (c.factor i j : ℝ) = ldlt (fun i j => (c.L i j : ℝ)) (fun k => (c.D k : ℝ)) i j := by
  simp [factor, ldlt]

theorem real_entry_error {n : ℕ} (c : LDLData n) (hc : c.Valid)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : c.Encloses A) (i j : Fin n) :
    |A i j - (if i = j then (c.shift : ℝ) else 0) - (c.factor i j : ℝ)| ≤ c.error := by
  have hmid : |A i j - (c.midpoint i j : ℝ)| ≤ (c.radius i j : ℝ) := by
    rw [abs_le]
    dsimp [midpoint, radius]
    push_cast
    obtain ⟨hlo, hhi⟩ := hA i j
    constructor <;> linarith
  have hres : |(c.residual i j : ℝ)| + (c.radius i j : ℝ) ≤ (c.error : ℝ) := by
    exact_mod_cast hc.2.2.2.2.2.2 (i, j)
  calc
    |A i j - (if i = j then (c.shift : ℝ) else 0) - (c.factor i j : ℝ)| =
        |(A i j - (c.midpoint i j : ℝ)) + (c.residual i j : ℝ)| := by
      congr 1
      simp only [residual, Rat.cast_sub, apply_ite, Rat.cast_zero]
      split_ifs <;> ring
    _ ≤ |A i j - (c.midpoint i j : ℝ)| + |(c.residual i j : ℝ)| := abs_add_le _ _
    _ ≤ (c.radius i j : ℝ) + |(c.residual i j : ℝ)| := by gcongr
    _ ≤ c.error := by linarith

theorem sound {n : ℕ} (c : LDLData n) (hc : c.Valid)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : c.Encloses A) (x : Fin n → ℝ) :
    ((c.shift : ℝ) - (n : ℝ) * (c.error : ℝ)) * squareNorm x ≤ quad A x := by
  let H : Matrix (Fin n) (Fin n) ℝ := ldlt (fun i j => (c.L i j : ℝ)) (fun k => (c.D k : ℝ))
  let I : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then (c.shift : ℝ) else 0
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j => A i j - I i j - H i j
  have hE : ∀ i j, |E i j| ≤ (c.error : ℝ) := by
    intro i j
    simpa only [E, I, H, ← factor_cast] using c.real_entry_error hc A hA i j
  have herr := quad_entry_error E (show (0 : ℝ) ≤ c.error by exact_mod_cast hc.1) hE x
  have hH : 0 ≤ quad H x := by
    apply ldlt_nonneg
    intro k
    exact_mod_cast hc.2.1 k
  have hdecomp : A = I + H + E := by
    ext i j
    change A i j = I i j + H i j + (A i j - I i j - H i j)
    ring
  have hq : quad A x = (c.shift : ℝ) * squareNorm x + quad H x + quad E x := by
    rw [hdecomp, quad_add, quad_add]
    exact congrArg (fun t => t + quad H x + quad E x) (quad_diag _ _)
  have hneg := neg_abs_le (quad E x)
  nlinarith

theorem check_sound {n : ℕ} (c : LDLData n) (hc : c.check = true)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : c.Encloses A) (x : Fin n → ℝ) :
    ((c.shift : ℝ) - (n : ℝ) * (c.error : ℝ)) * squareNorm x ≤ quad A x :=
  c.sound ((check_eq_true_iff c).mp hc) A hA x

end LDLData

private def sanityCertificate : LDLData 2 where
  lo i j := if i = j then 3 else 1
  hi i j := if i = j then 3 else 1
  L i j := if i = j then 1 else if j < i then 1 / 2 else 0
  D i := if i = 0 then 2 else 3 / 2
  shift := 1
  error := 0

#guard sanityCertificate.check
#guard !({ sanityCertificate with D := fun _ => 0 } : LDLData 2).check
#guard !({ sanityCertificate with error := -1 } : LDLData 2).check

#print axioms quad_ldlt
#print axioms quad_entry_error
#print axioms LDLData.sound
#print axioms LDLData.check_sound

end WeilCertificate
