import CommutativeMonoids
import Mathlib.Tactic

/-!
Finite compression experiment initiated from native missing-notch identities in the RH
repository's `iterations/022-n-positive-constructions/compression/native/`.
The operators below are an explicit real-amplitude interpretation of finite N rings; the .n
reader verifies the scalar normalization witnesses, not this operator interpretation.
This origin/mean model is a simplified Sonin analogue, not the zeta Weil form.
-/
namespace NPrimeCutoffCompression

open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def inner (f g : α → ℝ) : ℝ := ∑ x, f x * g x
def P (o : α) (f : α → ℝ) (x : α) : ℝ := if x = o then 0 else f x
def v (o : α) (x : α) : ℝ := if x = o then 0 else 1
def total (o : α) (f : α → ℝ) : ℝ := ∑ x, P o f x
def Q (f : α → ℝ) (x : α) : ℝ := f x - (∑ y, f y) / Fintype.card α
def R (o : α) (f : α → ℝ) (x : α) : ℝ :=
  P o f x - v o x * total o f / (Fintype.card α - 1)

lemma sum_v (o : α) : ∑ x, v o x = (Fintype.card α : ℝ) - 1 := by
  have hv (x : α) : v o x = 1 - if x = o then (1 : ℝ) else 0 := by
    by_cases h : x = o <;> simp [v, h]
  simp_rw [hv]
  simp [Finset.sum_sub_distrib]

lemma sum_mul_v (o : α) (f : α → ℝ) : ∑ x, f x * v o x = total o f := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x = o <;> simp [P, v, h]

omit [Fintype α] in
lemma P_idempotent (o : α) (f : α → ℝ) : P o (P o f) = P o f := by
  funext x
  by_cases h : x = o <;> simp [P, h]

lemma PQP_formula (o : α) (f : α → ℝ) (x : α) :
    P o (Q (P o f)) x = P o f x - v o x * total o f / Fintype.card α := by
  by_cases h : x = o <;> simp [P, Q, v, total, h]

lemma R_origin (o : α) (f : α → ℝ) : R o f o = 0 := by simp [R, P, v]

lemma R_sum_zero (o : α) (f : α → ℝ) (hp : 1 < Fintype.card α) :
    ∑ x, R o f x = 0 := by
  have hn : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < Fintype.card α := by exact_mod_cast hp
    linarith
  simp_rw [R]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_v]
  change total o f - ((Fintype.card α : ℝ) - 1) * total o f /
    ((Fintype.card α : ℝ) - 1) = 0
  field_simp
  ring

lemma R_fixes (o : α) (f : α → ℝ) (ho : f o = 0) (hs : ∑ x, f x = 0) :
    R o f = f := by
  have hf : P o f = f := by
    funext x
    by_cases h : x = o <;> simp [P, h, ho]
  have ht : total o f = 0 := by simpa [total, hf] using hs
  funext x
  simp [R, hf, ht]

lemma R_idempotent (o : α) (f : α → ℝ) (hp : 1 < Fintype.card α) :
    R o (R o f) = R o f := R_fixes o _ (R_origin o f) (R_sum_zero o f hp)

lemma inner_R (o : α) (f g : α → ℝ) :
    inner f (R o g) = inner (P o f) (P o g) -
      total o f * total o g / (Fintype.card α - 1) := by
  unfold inner
  simp_rw [R, mul_sub, ← mul_div_assoc, ← mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_mul_v]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x = o <;> simp [P, h]

lemma R_selfAdjoint (o : α) (f g : α → ℝ) : inner f (R o g) = inner g (R o f) := by
  rw [inner_R, inner_R]
  have h : inner (P o f) (P o g) = inner (P o g) (P o f) := by
    unfold inner
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h]
  ring

/-- The true intersection compression has a square energy, without a symmetry assumption
on the cutoff. Both vanishing constraints are built into R. -/
theorem R_energy_nonneg (o : α) (f : α → ℝ) (hp : 1 < Fintype.card α) :
    0 ≤ inner f (R o f) := by
  have h : inner f (R o f) = inner (R o f) (R o f) := by
    conv_lhs => rw [← R_idempotent o f hp]
    exact R_selfAdjoint o f (R o f)
  rw [h]
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg _

/-- Sandwiching two projections is positive but retains a positive rank-one correction.+This is the exact whole-ring / missing-origin normalization difference. -/
theorem PQP_sub_R (o : α) (f : α → ℝ) (hp : 1 < Fintype.card α) (x : α) :
    P o (Q (P o f)) x - R o f x =
      v o x * total o f / ((Fintype.card α : ℝ) * (Fintype.card α - 1)) := by
  have hn : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < Fintype.card α := by exact_mod_cast hp
    linarith
  have hn0 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans Nat.zero_lt_one hp))
  rw [PQP_formula, R]
  field_simp
  ring

theorem correction_energy (o : α) (f : α → ℝ) (hp : 1 < Fintype.card α) :
    inner f (fun x => P o (Q (P o f)) x - R o f x) =
      (total o f) ^ 2 / ((Fintype.card α : ℝ) * (Fintype.card α - 1)) := by
  unfold inner
  simp_rw [PQP_sub_R o f hp, ← mul_div_assoc, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.sum_mul, sum_mul_v, pow_two]

/-- The un-sandwiched product fails for every ring size greater than one. -/
theorem naive_product_general (o : α) (hp : 1 < Fintype.card α) :
    let f : α → ℝ := fun x => if x = o then 2 else 1
    inner f (P o (Q f)) = -((Fintype.card α : ℝ) - 1) / Fintype.card α := by
  intro f
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans Nat.zero_lt_one hp))
  have hsum : ∑ x, f x = (Fintype.card α : ℝ) + 1 := by
    have hf (x : α) : f x = 1 + if x = o then (1 : ℝ) else 0 := by
      dsimp [f]
      split_ifs <;> norm_num
    simp_rw [hf]
    simp [Finset.sum_add_distrib]
  have term (x : α) : f x * P o (Q f) x =
      v o x * (-(1 : ℝ) / Fintype.card α) := by
    by_cases h : x = o
    · simp [P, v, h]
    · simp [P, Q, h, hsum, f, v]
      field_simp
      ring
  unfold inner
  simp_rw [term]
  rw [← Finset.sum_mul, sum_v]
  ring

open FTM.CommutativeMonoids

private instance : Fintype Three where
  elems := {.a, .b, .c}
  complete := by intro x; cases x <;> simp
private instance : DecidableEq Three := Classical.decEq Three
private lemma three_univ : (Finset.univ : Finset Three) = {.a, .b, .c} := by ext x; cases x <;> simp
private lemma three_card : Fintype.card Three = 3 := rfl

def witness3 : Three → ℝ | .a => 2 | .b => 1 | .c => 1

theorem actual_prime_spin : q.spin.forward q.origin = Three.b ∧
    q.spin.backward q.origin = Three.c := ⟨rfl, rfl⟩

theorem three_ring_projection (f : Three → ℝ) :
    R (Three.a) f = fun x => match x with
      | .a => 0 | .b => (f .b - f .c) / 2 | .c => (f .c - f .b) / 2 := by
  funext x
  cases x <;> simp [R, P, v, total, three_card, three_univ] <;> ring

theorem three_ring_energy (f : Three → ℝ) :
    inner f (R (Three.a) f) =
      (f (q.spin.forward q.origin) - f (q.spin.backward q.origin)) ^ 2 / 2 := by
  rw [three_ring_projection]
  rw [actual_prime_spin.1, actual_prime_spin.2]
  simp [inner, three_univ]
  ring

/-- Directly multiplying the two projections is not a positivity mechanism. -/
theorem naive_product_negative : inner witness3 (P (Three.a) (Q witness3)) = -(2 / 3 : ℝ) := by
  norm_num [inner, P, Q, witness3, three_card, three_univ]

theorem true_projection_control : inner witness3 (R (Three.a) witness3) = 0 := by
  rw [three_ring_energy]
  rw [actual_prime_spin.1, actual_prime_spin.2]
  norm_num [witness3]

private instance : Fintype Two where
  elems := {.a, .b}
  complete := by intro x; cases x <;> simp
private instance : DecidableEq Two := Classical.decEq Two
private lemma two_univ : (Finset.univ : Finset Two) = {.a, .b} := by
  ext x; cases x <;> simp
private lemma two_card : Fintype.card Two = 2 := rfl

/-- Independent origin/mean compression at prime two is zero. A tensor construction
containing this local factor therefore cannot supply a nonzero global reservoir. -/
theorem local_two_projection_zero (f : Two → ℝ) : R (Two.a) f = 0 := by
  funext x
  cases x <;> norm_num [R, P, v, total, two_card, two_univ]

theorem local_two_tensor_zero {β : Type*} (f : Two → ℝ) (g : β → ℝ) (x : Two) (y : β) :
    R (Two.a) f x * g y = 0 := by rw [local_two_projection_zero]; simp

#print axioms R_energy_nonneg
#print axioms PQP_sub_R
#print axioms correction_energy
#print axioms naive_product_general
#print axioms actual_prime_spin
#print axioms three_ring_energy
#print axioms naive_product_negative
#print axioms true_projection_control
#print axioms local_two_tensor_zero
end
end NPrimeCutoffCompression
