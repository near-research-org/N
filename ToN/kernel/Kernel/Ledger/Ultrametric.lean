import Kernel.Operators

/-! Multiplicative non-Archimedean norms and their finite-family maximum principle. -/

set_option autoImplicit false

namespace Kernel.Ledger

open Lean.Grind Std Kernel.Operators
universe u v w

attribute [local instance] Max.leftLeaningOfLE Semiring.natCast Ring.intCast

/-- A normalized non-Archimedean absolute value on a field. Normalization and
multiplicativity already force nonzero elements to have positive norm. -/
structure UltrametricNorm (K : Type u) (F : Type v) [Field K] [Scalar F] where
  norm : K → F
  norm_zero : norm 0 = 0
  norm_one : norm 1 = 1
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_mul : ∀ x y, norm (x * y) = norm x * norm y
  norm_add_le_max : ∀ x y, norm (x + y) ≤ max (norm x) (norm y)

attribute [ton_fold] UltrametricNorm.norm_zero UltrametricNorm.norm_one UltrametricNorm.norm_mul
attribute [ton_law] UltrametricNorm.norm_nonneg UltrametricNorm.norm_add_le_max

variable {K : Type u} {F : Type v} [Field K] [Scalar F] (v : UltrametricNorm K F)

namespace UltrametricNorm

@[ton_fold] theorem norm_pow (x : K) (n : Nat) : v.norm (x ^ n) = (v.norm x) ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero, norm_one]
  | succ n ih => simp only [Semiring.pow_succ, norm_mul, ih]

@[ton_fold] theorem norm_inv (x : K) : v.norm x⁻¹ = (v.norm x)⁻¹ := by
  by_cases h : x = 0
  · subst x; simp only [Field.inv_zero, norm_zero]
  · apply Field.eq_inv_of_mul_eq_one
    rw [← v.norm_mul, Field.inv_mul_cancel h, v.norm_one]

@[ton_fold] law norm_div (x y : K) : v.norm (x / y) = v.norm x / v.norm y

/-- Division by a local unit leaves the norm unchanged. -/
@[ton_fold] law norm_div_of_unit (x y : K) (unit : v.norm y = 1) : v.norm (x / y) = v.norm x

@[ton_fold] theorem norm_neg (x : K) : v.norm (-x) = v.norm x := by
  have square : v.norm (-1) * v.norm (-1) = 1 := by
    rw [← v.norm_mul, show (-1 : K) * (-1) = 1 by grind only, v.norm_one]
  have nonneg := v.norm_nonneg (-1)
  have unit : v.norm (-1) = 1 := by
    have zero : (v.norm (-1) - 1) * (v.norm (-1) + 1) = 0 := by grind only
    cases Field.of_mul_eq_zero zero <;> grind only
  rw [Ring.neg_eq_neg_one_mul, v.norm_mul, unit, Semiring.one_mul]

@[ton_fold] theorem norm_eq_zero_iff (x : K) : v.norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hx := congrArg v.norm (Field.mul_inv_cancel hn)
    rw [v.norm_mul, h, Semiring.zero_mul, v.norm_one] at hx
    exact Field.zero_ne_one hx
  · intro h
    rw [h, v.norm_zero]

@[ton_law] theorem norm_pos {x : K} (hx : x ≠ 0) : 0 < v.norm x := by
  have hn : v.norm x ≠ 0 := fun e => hx ((v.norm_eq_zero_iff x).mp e)
  have := v.norm_nonneg x
  grind only

@[ton_law] theorem norm_nat_le_one (n : Nat) : v.norm (n : K) ≤ 1 := by
  induction n with
  | zero => rw [Semiring.natCast_zero, v.norm_zero]; grind only
  | succ n ih =>
    rw [Semiring.natCast_succ]
    apply le_trans (v.norm_add_le_max ..)
    exact max_le_iff.mpr ⟨ih, by rw [v.norm_one]; exact le_refl _⟩

@[ton_law] theorem norm_int_le_one (n : Int) : v.norm (n : K) ≤ 1 := by
  cases n with
  | ofNat n =>
    change v.norm ((n : Int) : K) ≤ 1
    rw [Ring.intCast_natCast]; exact v.norm_nat_le_one n
  | negSucc n =>
    change v.norm ((-((n+1 : Nat) : Int) : Int) : K) ≤ 1
    rw [Ring.intCast_neg, Ring.intCast_natCast, v.norm_neg]
    exact v.norm_nat_le_one _

@[ton_fold] theorem norm_prod (xs : List K) : v.norm xs.prod = (xs.map v.norm).prod := by
  induction xs with
  | nil => exact v.norm_one
  | cons x xs ih => simp only [List.prod_cons, List.map_cons, v.norm_mul, ih]

end UltrametricNorm

variable {I : Type w}

/-- The local norm of a finite sum is at most the largest local norm of its
summands, with the empty family's maximum taken to be zero. -/
@[ton_law] theorem ultrametric_sum_le_max (xs : List I) (f : I → K) :
    v.norm (listSum f xs) ≤ xs.foldr (fun i m => max (v.norm (f i)) m) 0 := by
  induction xs with
  | nil => change v.norm 0 ≤ 0; rw [v.norm_zero]; exact le_refl 0
  | cons i xs ih =>
    apply le_trans (v.norm_add_le_max ..)
    exact max_le_iff.mpr ⟨left_le_max .., le_trans ih (right_le_max ..)⟩

/-- At least one weighted summand pays for the local norm of the whole sum. -/
@[ton_law] theorem ultrametric_pigeonhole_exists (xs : List I) (c f : I → K) (hne : xs ≠ []) :
    ∃ i ∈ xs, v.norm (listSum (fun j => c j * f j) xs) ≤ v.norm (c i) * v.norm (f i) := by
  simp only [← v.norm_mul]
  induction xs with
  | nil => exact (hne rfl).elim
  | cons i xs ih =>
    cases xs with
    | nil => exact ⟨i, List.mem_cons_self .., by simp only [listSum, Semiring.add_zero]; exact le_refl _⟩
    | cons j rest =>
      obtain ⟨k, hk, bound⟩ := ih (List.cons_ne_nil j rest)
      have h := v.norm_add_le_max (c i * f i) (listSum (fun t => c t * f t) (j :: rest))
      rcases le_max.mp h with head | tail
      · exact ⟨i, List.mem_cons_self .., head⟩
      · exact ⟨k, List.mem_cons_of_mem i hk, le_trans tail bound⟩

/-- Without a unit assumption the exact loss from averaging is the local
norm of the family size. The bound also covers characteristic dividing the
size, where field division by zero is defined as zero. -/
@[ton_law] theorem ultrametric_scaled_average_pigeonhole_exists (xs : List I) (c f : I → K)
    (hne : xs ≠ []) :
    ∃ i ∈ xs, v.norm (listSum (fun j => c j * f j) xs / (xs.length : K)) *
      v.norm (xs.length : K) ≤ v.norm (c i) * v.norm (f i) := by
  obtain ⟨i, hi, bound⟩ := ultrametric_pigeonhole_exists v xs c f hne
  refine ⟨i, hi, ?_⟩
  rw [v.norm_div]
  by_cases h : v.norm (xs.length : K) = 0
  · rw [h, Semiring.mul_zero]
    exact le_trans (v.norm_nonneg _) bound
  · rw [Field.div_mul_cancel h]
    exact bound

/-- Dividing by a family size of unit local norm preserves the sum's local
norm. At primes dividing the family size this hypothesis can fail. -/
@[ton_law] theorem ultrametric_average_pigeonhole_exists (xs : List I) (c f : I → K)
    (hne : xs ≠ []) (unit : v.norm (xs.length : K) = 1) :
    ∃ i ∈ xs, v.norm (listSum (fun j => c j * f j) xs / (xs.length : K)) ≤ v.norm (c i * f i) := by
  obtain ⟨i, hi, bound⟩ := ultrametric_pigeonhole_exists v xs c f hne
  refine ⟨i, hi, ?_⟩
  rw [v.norm_div_of_unit _ _ unit, v.norm_mul]
  exact bound

namespace UltrametricNorm

/-- Integrality of every minor over a valuation ring. This includes
rectangular index lists, empty matrices and repeated rows or columns. -/
@[ton_law] theorem minor_le_one {K : Type u} {F : Type v} [Scalar K] [Scalar F]
    (v : UltrametricNorm K F) {I J : Type w} (A : I → J → K)
    (entries : ∀ i j, v.norm (A i j) ≤ 1) (cols : List J) (rows : List I) :
    v.norm (minor A cols rows) ≤ 1 := by
  have signed {x y : K} (hx : v.norm x ≤ 1) (hy : v.norm y ≤ 1) : v.norm (x-y) ≤ 1 := by
    rw [Ring.sub_eq_add_neg]
    apply le_trans (v.norm_add_le_max ..)
    rw [v.norm_neg]
    exact max_le_iff.mpr ⟨hx, hy⟩
  have mul {x y : K} (hx : v.norm x ≤ 1) (hy : v.norm y ≤ 1) : v.norm (x*y) ≤ 1 := by
    rw [v.norm_mul]
    have h := OrderedRing.mul_le_mul_of_nonneg_right hx (v.norm_nonneg y)
    rw [Semiring.one_mul] at h
    exact le_trans h hy
  have expand (c : I → K) (hc : ∀ i, v.norm (c i) ≤ 1) (xs : List I)
      (f : List I → K) (hf : ∀ is, v.norm (f is) ≤ 1) : v.norm (cofactor c f xs) ≤ 1 := by
    induction xs generalizing f with
    | nil => change v.norm 0 ≤ 1; rw [v.norm_zero]; grind only
    | cons i xs ih => exact signed (mul (hc i) (hf xs)) (ih _ fun s => hf (i :: s))
  induction cols generalizing rows with
  | nil =>
    simp only [minor]; split
    · rw [v.norm_one]; exact le_refl _
    · rw [v.norm_zero]; grind only
  | cons j js ih => exact expand _ (fun i => entries i j) rows _ ih

/-- A matrix with integral entries has integral determinant at each local norm. -/
@[ton_law] theorem opDet_le_one {K : Type u} {F : Type v} [Scalar K] [Scalar F]
    (v : UltrametricNorm K F) {k : Nat} (A : OpOver K k) (h : ∀ i j, v.norm (A i j) ≤ 1) :
    v.norm (opDet A) ≤ 1 := v.minor_le_one A h _ _

end UltrametricNorm

end Kernel.Ledger
