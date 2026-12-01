/-
  ToN/kernel/Kernel/Analysis.lean — Core Kernel Module 3:
                                    Finite Sums, Factorials, Exponential Series, Cauchy Continuum,
                                    Continuity, Limits, Derivatives, Constructive FTC, 1D Polynomials,
                                    and 3D Polynomial Quaternion Fields (`∇² = -Δ`)

  Imports `Kernel.Algebra` only. Zero proof placeholders, zero custom axioms, zero external libraries.
-/

import Kernel.Algebra

set_option autoImplicit false

namespace Kernel.Analysis

open Kernel.Algebra
universe u

-- =====================================================================
-- 1. FINITE SUMS, FACTORIALS & EXPONENTIAL SERIES DEFINITIONS
-- =====================================================================

/-- Exact finite sum `∑_{t = 0}^{n - 1} f(t)` over a semiring. -/
@[reducible] def prefixSum {A : Type u} [Lean.Grind.Semiring A] (f : Nat → A) : Nat → A
  | 0     => 0
  | n + 1 => prefixSum f n + f n

/-- The rational prefix sum, with its original numeral inference and recursion equations. -/
def sumFirst (f : Nat → Rat) : Nat → Rat
  | 0     => 0
  | n + 1 => sumFirst f n + f n

theorem sumFirst_eq_prefixSum (f : Nat → Rat) (n : Nat) : sumFirst f n = prefixSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFirst, prefixSum, ih]

theorem prefixSum_add {A : Type u} [Lean.Grind.Semiring A] (f : Nat → A) (a b : Nat) :
    prefixSum f (a+b) = prefixSum f a + prefixSum (fun j => f (a+j)) b := by
  induction b with
  | zero => simp only [prefixSum, Lean.Grind.Semiring.add_zero]
  | succ b ih =>
    rw [show a+b.succ = (a+b)+1 by omega, prefixSum, ih, prefixSum, Lean.Grind.Semiring.add_assoc]

theorem sumFirst_add (f : Nat → Rat) (a b : Nat) :
    sumFirst f (a + b) = sumFirst f a + sumFirst (fun t => f (a + t)) b := by
  simpa only [sumFirst_eq_prefixSum] using prefixSum_add f a b

theorem prefixSum_zero {A : Type u} [Lean.Grind.Semiring A] (n : Nat) :
    prefixSum (fun _ => (0 : A)) n = 0 := by
  induction n with | zero => rfl | succ n ih => rw [prefixSum, ih, Lean.Grind.Semiring.add_zero]

theorem sumFirst_const (c : Rat) (n : Nat) :
    sumFirst (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih =>
      simp only [sumFirst, ih]
      have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
      rw [hcast]
      grind

theorem prefixSum_add_fn {A : Type u} [Lean.Grind.Semiring A] (f g : Nat → A) (n : Nat) :
    prefixSum (fun i => f i+g i) n = prefixSum f n + prefixSum g n := by
  induction n with
  | zero => change 0 = (0 : A) + 0; exact (Lean.Grind.Semiring.add_zero _).symm
  | succ n ih => simp only [prefixSum, ih]; grind only

theorem sumFirst_add_fn (f g : Nat → Rat) (n : Nat) :
    sumFirst (fun t => f t + g t) n = sumFirst f n + sumFirst g n := by
  simpa only [sumFirst_eq_prefixSum] using prefixSum_add_fn f g n

theorem sumFirst_sub_fn (f g : Nat → Rat) (n : Nat) :
    sumFirst (fun t => f t - g t) n = sumFirst f n - sumFirst g n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_neg (f : Nat → Rat) (n : Nat) :
    sumFirst (fun t => -f t) n = -sumFirst f n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem prefixSum_mul_left {A : Type u} [Lean.Grind.Semiring A] (c : A) (f : Nat → A) (n : Nat) :
    prefixSum (fun t => c * f t) n = c * prefixSum f n := by
  induction n with
  | zero => exact (Lean.Grind.Semiring.mul_zero _).symm
  | succ n ih => rw [prefixSum, prefixSum, ih, Lean.Grind.Semiring.left_distrib]

theorem sumFirst_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumFirst (fun t => c * f t) n = c * sumFirst f n := by
  simpa only [sumFirst_eq_prefixSum] using prefixSum_mul_left c f n

theorem prefixSum_mul_right {A : Type u} [Lean.Grind.Semiring A] (f : Nat → A) (c : A) (n : Nat) :
    prefixSum (fun i => f i*c) n = prefixSum f n*c := by
  induction n with
  | zero => exact (Lean.Grind.Semiring.zero_mul _).symm
  | succ n ih => rw [prefixSum, prefixSum, ih, Lean.Grind.Semiring.right_distrib]

theorem sumFirst_mul_right (f : Nat → Rat) (c : Rat) (n : Nat) :
    sumFirst (fun t => f t * c) n = sumFirst f n * c := by
  simpa only [sumFirst_eq_prefixSum] using prefixSum_mul_right f c n

theorem prefixSum_congr {A : Type u} [Lean.Grind.Semiring A] {f g : Nat → A} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : prefixSum f n = prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixSum, prefixSum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumFirst_congr {f g : Nat → Rat} {n : Nat} (h : ∀ t, t < n → f t = g t) :
    sumFirst f n = sumFirst g n := by
  simpa only [sumFirst_eq_prefixSum] using prefixSum_congr h

theorem sumFirst_le_sumFirst {f g : Nat → Rat} {n : Nat} (h : ∀ t, t < n → f t ≤ g t) :
    sumFirst f n ≤ sumFirst g n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih =>
      simp only [sumFirst]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 := h n (by omega)
      grind

theorem sumFirst_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ t, t < n → 0 ≤ f t) :
    0 ≤ sumFirst f n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih =>
      simp only [sumFirst]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 := h n (by omega)
      grind

theorem sumFirst_abs_le_sumFirst {f bound : Nat → Rat} {n : Nat}
    (h : ∀ t, t < n → ratAbs (f t) ≤ bound t) :
    ratAbs (sumFirst f n) ≤ sumFirst bound n := by
  induction n with
  | zero => simp only [sumFirst]; rw [ratAbs_le_iff]; grind
  | succ n ih =>
      simp only [sumFirst]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 := h n (by omega)
      have h3 := ratAbs_tri (sumFirst f n) (f n)
      grind

theorem sumFirst_abs_le {f : Nat → Rat} {B : Rat}
    (hb : ∀ t, ratAbs (f t) ≤ B) (n : Nat) :
    ratAbs (sumFirst f n) ≤ (n : Rat) * B := by
  have h := sumFirst_abs_le_sumFirst (f := f) (bound := fun _ => B) (n := n) (fun t _ => hb t)
  rwa [sumFirst_const] at h

theorem prefixSum_shift {A : Type u} [Lean.Grind.Semiring A] (f : Nat → A) (n : Nat) :
    prefixSum f (n+1) = f 0 + prefixSum (fun i => f (i+1)) n := by
  induction n with
  | zero => change 0 + f 0 = f 0 + 0; grind only
  | succ n ih => change prefixSum f (n+1) + f (n+1) = _; rw [ih, prefixSum, Lean.Grind.Semiring.add_assoc]

/-- Reversing the order of a finite prefix leaves its sum unchanged. -/
theorem prefixSum_reverse {A : Type u} [Lean.Grind.Semiring A] (f : Nat → A) (n : Nat) :
    prefixSum (fun i => f (n-1-i)) n = prefixSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum_shift, prefixSum]
    have reindex : prefixSum (fun i => f (n+1-1-(i+1))) n = prefixSum (fun i => f (n-1-i)) n :=
      prefixSum_congr fun i _ => congrArg f (by omega)
    simp only [Nat.add_sub_cancel] at reindex
    simpa only [Nat.sub_zero, Nat.add_sub_cancel, reindex, ih] using (Lean.Grind.Semiring.add_comm (f n) (prefixSum f n))

theorem sumFirst_shift (f : Nat → Rat) (n : Nat) :
    sumFirst f (n + 1) = f 0 + sumFirst (fun k => f (k + 1)) n := by
  simpa only [sumFirst_eq_prefixSum] using prefixSum_shift f n

/-- Finite reindexing of a triangular Cauchy product by its first coordinate. -/
theorem prefixSum_convolution_rows {A : Type u} [Lean.Grind.Semiring A] (f g : Nat → A) (L : Nat) :
    prefixSum (fun k => prefixSum (fun i => f i * g (k-i)) (k+1)) L =
      prefixSum (fun i => f i * prefixSum g (L-i)) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    let row := fun i => f i * prefixSum g (L-i)
    let edge := fun i => f i * g (L-i)
    have hrow : prefixSum (fun i => f i * prefixSum g (L+1-i)) L =
        prefixSum row L + prefixSum edge L := by
      rw [← prefixSum_add_fn]
      apply prefixSum_congr
      intro i hi
      rw [show L+1-i = (L-i)+1 by omega, prefixSum]
      exact Lean.Grind.Semiring.left_distrib _ _ _
    change prefixSum (fun k => prefixSum (fun i => f i * g (k-i)) (k+1)) L +
      (prefixSum edge L + edge L) = prefixSum (fun i => f i * prefixSum g (L+1-i)) L +
        f L * prefixSum g (L+1-L)
    rw [ih, hrow]
    change prefixSum row L + (prefixSum edge L + f L * g (L-L)) =
      prefixSum row L + prefixSum edge L + f L * prefixSum g (L+1-L)
    rw [Nat.sub_self, show L+1-L = 1 by omega]
    change _ = _ + f L * (0 + g 0)
    grind

def truncate {A : Type u} [Lean.Grind.Semiring A] (f : Nat → A) (K i : Nat) : A := if i < K then f i else 0

theorem prefixSum_truncate {A : Type u} [Lean.Grind.Semiring A] {K n : Nat} (f : Nat → A) (hn : K ≤ n) :
    prefixSum (truncate f K) n = prefixSum f K := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj, prefixSum_add]
  have hleft : prefixSum (truncate f K) K = prefixSum f K :=
    prefixSum_congr fun i hi => ite_eq_left hi
  have hright : prefixSum (fun t => truncate f K (K+t)) j = 0 := by
    rw [show (fun t => truncate f K (K+t)) = (fun _ => 0) from funext (fun t => ite_eq_right (by omega))]
    exact prefixSum_zero j
  rw [hleft, hright, Lean.Grind.Semiring.add_zero]

def truncatedConvolution {A : Type u} [Lean.Grind.Semiring A] (f g : Nat → A) (K k : Nat) : A :=
  prefixSum (fun i => truncate f K i * truncate g K (k-i)) (k+1)

theorem prefixSum_mul_convolution {A : Type u} [Lean.Grind.Semiring A] (f g : Nat → A) (K : Nat) :
    prefixSum f K * prefixSum g K = prefixSum (truncatedConvolution f g K) (K+K) := by
  change _ = prefixSum (fun k => prefixSum (fun i => truncate f K i * truncate g K (k-i)) (k+1)) (K+K)
  rw [prefixSum_convolution_rows]
  have he : prefixSum (fun i => truncate f K i * prefixSum (truncate g K) (K+K-i)) (K+K) =
      prefixSum (fun i => truncate f K i * prefixSum g K) (K+K) := by
    apply prefixSum_congr
    intro i _
    by_cases hi : i < K
    · rw [prefixSum_truncate g (show K ≤ K+K-i by omega)]
    · simp only [truncate, ite_eq_right hi, Lean.Grind.Semiring.zero_mul]
  rw [he, prefixSum_mul_right, prefixSum_truncate f (Nat.le_add_right _ _)]

theorem truncatedConvolution_of_lt {A : Type u} [Lean.Grind.Semiring A] {f g : Nat → A} {K k : Nat} (hk : k < K) :
    truncatedConvolution f g K k = prefixSum (fun i => f i * g (k-i)) (k+1) := by
  apply prefixSum_congr
  intro i hi
  simp only [truncate, ite_eq_left (show i < K by omega), ite_eq_left (show k-i < K by omega)]

theorem sumFirst_swap (f : Nat → Nat → Rat) (m n : Nat) :
    sumFirst (fun i => sumFirst (fun j => f i j) n) m =
    sumFirst (fun j => sumFirst (fun i => f i j) m) n := by
  induction m with
  | zero =>
      simp only [sumFirst]
      have hz : sumFirst (fun _ => (0 : Rat)) n = 0 := by rw [sumFirst_const]; grind
      exact hz.symm
  | succ m ih =>
      simp only [sumFirst, ih, sumFirst_add_fn]


/-- Exact factorial over `Nat`. -/
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_dvd_fact {k n : Nat} (h : k ≤ n) : fact k ∣ fact n := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega
      subst hk; exact Nat.dvd_refl _
  | succ n ih =>
      by_cases hkn : k ≤ n
      · exact Nat.dvd_trans (ih hkn) (Nat.dvd_mul_left (fact n) (n + 1))
      · have hk : k = n + 1 := by omega
        subst hk; exact Nat.dvd_refl _

theorem rat_cast_dvd_int {a b : Nat} (hb : 0 < b) (hdvd : b ∣ a) :
    ∃ m : Nat, (a : Rat) / (b : Rat) = (m : Rat) := by
  rcases hdvd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hb_pos : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hb0 : (b : Rat) ≠ 0 := by grind
  have hcast : (a : Rat) = (b : Rat) * (m : Rat) := by rw [hm, Rat.natCast_mul]
  rw [hcast]; grind


/-- Exact finite quaternion sum `∑_{k = 0}^{n - 1} f(k)`. -/
def qSumFirst (f : Nat → QuatQ) : Nat → QuatQ
  | 0     => qZero
  | n + 1 => qAdd (qSumFirst f n) (f n)

theorem qSumFirst_w (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).w = sumFirst (fun k => (f k).w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_x (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).x = sumFirst (fun k => (f k).x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_y (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).y = sumFirst (fun k => (f k).y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_z (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).z = sumFirst (fun k => (f k).z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_add (f : Nat → QuatQ) (a b : Nat) :
    qSumFirst f (a + b) = qAdd (qSumFirst f a) (qSumFirst (fun t => f (a + t)) b) := by
  ext <;> simp [qAdd, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_add]

theorem qSumFirst_add_fn (f g : Nat → QuatQ) (n : Nat) :
    qSumFirst (fun k => qAdd (f k) (g k)) n = qAdd (qSumFirst f n) (qSumFirst g n) := by
  ext <;> simp [qAdd, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_add_fn]

theorem qSumFirst_congr {f g : Nat → QuatQ} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    qSumFirst f n = qSumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [qSumFirst]
      rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem qSumFirst_shift (f : Nat → QuatQ) (n : Nat) :
    qSumFirst f (n + 1) = qAdd (f 0) (qSumFirst (fun k => f (k + 1)) n) := by
  ext <;> simp [qAdd, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_shift]

theorem qSumFirst_mul_left (a : QuatQ) (f : Nat → QuatQ) (n : Nat) :
    qMul a (qSumFirst f n) = qSumFirst (fun k => qMul a (f k)) n := by
  induction n with
  | zero => simp [qSumFirst, qMul_zero_right]
  | succ n ih => simp only [qSumFirst, qMul_add_right, ih]

theorem qSumFirst_mul_right (f : Nat → QuatQ) (a : QuatQ) (n : Nat) :
    qMul (qSumFirst f n) a = qSumFirst (fun k => qMul (f k) a) n := by
  induction n with
  | zero => simp [qSumFirst, qMul_zero_left]
  | succ n ih => simp only [qSumFirst, qMul_add_left, ih]

theorem qSumFirst_conj (f : Nat → QuatQ) (n : Nat) :
    qConj (qSumFirst f n) = qSumFirst (fun k => qConj (f k)) n := by
  induction n with
  | zero => exact qConj_qZero
  | succ n ih => simp only [qSumFirst, qConj_add, ih]


theorem qSumFirst_zero (n : Nat) : qSumFirst (fun _ => qZero) n = qZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, ih, qAdd_zero_left]

theorem qSumFirst_neg (f : Nat → QuatQ) (n : Nat) :
    qSumFirst (fun k => qNeg (f k)) n = qNeg (qSumFirst f n) := by
  ext <;> simp only [qNeg, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_neg]

theorem qSumFirst_scale (c : Rat) (f : Nat → QuatQ) (n : Nat) :
    qSumFirst (fun k => qScale c (f k)) n = qScale c (qSumFirst f n) := by
  ext <;> simp only [qScale, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_mul_left]

theorem qSumFirst_swap (f : Nat → Nat → QuatQ) (m n : Nat) :
    qSumFirst (fun i => qSumFirst (fun j => f i j) n) m =
    qSumFirst (fun j => qSumFirst (fun i => f i j) m) n := by
  ext <;> simp only [qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z] <;> exact sumFirst_swap _ m n

theorem qSumFirst_pureIm {f : Nat → QuatQ} {n : Nat} (h : ∀ k, k < n → PureIm (f k)) :
    PureIm (qSumFirst f n) := by
  change (qSumFirst f n).w = 0
  rw [qSumFirst_w]
  have hz : sumFirst (fun _ => (0 : Rat)) n = 0 := by rw [sumFirst_const]; grind
  rw [← hz]
  exact sumFirst_congr h

theorem qDot_qSumFirst_left (f : Nat → QuatQ) (b : QuatQ) (n : Nat) :
    qDot (qSumFirst f n) b = sumFirst (fun k => qDot (f k) b) n := by
  induction n with
  | zero => simp only [qSumFirst, sumFirst, qDot_zero_left]
  | succ n ih => simp only [qSumFirst, sumFirst, qDot_add_left, ih]

theorem qDot_qSumFirst_right (a : QuatQ) (f : Nat → QuatQ) (n : Nat) :
    qDot a (qSumFirst f n) = sumFirst (fun k => qDot a (f k)) n := by
  rw [qDot_comm, qDot_qSumFirst_left]
  exact sumFirst_congr (fun k _ => qDot_comm (f k) a)

theorem qCross_qSumFirst_left (f : Nat → QuatQ) (b : QuatQ) (n : Nat) :
    qCross (qSumFirst f n) b = qSumFirst (fun k => qCross (f k) b) n := by
  induction n with
  | zero => simp only [qSumFirst, qCross_zero_left]
  | succ n ih => simp only [qSumFirst, qCross_add_left, ih]

theorem qCross_qSumFirst_right (a : QuatQ) (f : Nat → QuatQ) (n : Nat) :
    qCross a (qSumFirst f n) = qSumFirst (fun k => qCross a (f k)) n := by
  induction n with
  | zero => simp only [qSumFirst, qCross_zero_right]
  | succ n ih => simp only [qSumFirst, qCross_add_right, ih]

/-- Double sum of any antisymmetric `N × N` quaternion matrix vanishes identically. -/
theorem qSumFirst_antisymm_zero {F : Nat → Nat → QuatQ} (N : Nat)
    (hanti : ∀ i j, i < N → j < N → F j i = qNeg (F i j)) :
    qSumFirst (fun i => qSumFirst (fun j => F i j) N) N = qZero := by
  apply qEq_zero_of_eq_neg
  calc
    qSumFirst (fun i => qSumFirst (fun j => F i j) N) N
        = qSumFirst (fun j => qSumFirst (fun i => F i j) N) N := qSumFirst_swap F N N
    _ = qSumFirst (fun j => qSumFirst (fun i => qNeg (F j i)) N) N := by
        apply qSumFirst_congr
        intro j hj
        apply qSumFirst_congr
        intro i hi
        exact hanti j i hj hi
    _ = qSumFirst (fun j => qNeg (qSumFirst (fun i => F j i) N)) N := by
        apply qSumFirst_congr
        intro j _
        exact qSumFirst_neg (fun i => F j i) N
    _ = qNeg (qSumFirst (fun j => qSumFirst (fun i => F j i) N) N) :=
        qSumFirst_neg _ N

/-- A finite sum of nonnegative rationals vanishes iff every summand vanishes. -/
theorem sumFirst_nonneg_eq_zero_iff {f : Nat → Rat} {N : Nat}
    (hnn : ∀ k, k < N → 0 ≤ f k) :
    sumFirst f N = 0 ↔ ∀ k, k < N → f k = 0 := by
  induction N with
  | zero =>
      constructor
      · intro _ k hk; omega
      · intro _; rfl
  | succ n ih =>
      have hnn_n : ∀ k, k < n → 0 ≤ f k := fun k hk => hnn k (by omega)
      have hsum_nn : 0 ≤ sumFirst f n := sumFirst_nonneg hnn_n
      have hlast_nn : 0 ≤ f n := hnn n (by omega)
      constructor
      · intro h0 k hk
        simp only [sumFirst] at h0
        have hs0 : sumFirst f n = 0 := by grind
        have hf0 : f n = 0 := by grind
        by_cases hkn : k = n
        · subst hkn; exact hf0
        · exact (ih hnn_n).mp hs0 k (by omega)
      · intro hall
        simp only [sumFirst]
        have hs0 : sumFirst f n = 0 := (ih hnn_n).mpr (fun k hk => hall k (by omega))
        have hf0 : f n = 0 := hall n (by omega)
        grind

/-- Exact real exponential partial sum `∑_{k=0}^N x^k / k!`. -/
def expSeries (x : Rat) (N : Nat) : Rat :=
  sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)

/-- Exact rational cosine Taylor partial sum `∑_{m=0}^N (-1)^m t^{2m} / (2m)!`. -/
def cosSeries (t : Rat) (N : Nat) : Rat :=
  sumFirst (fun m => (if m % 2 = 0 then (1 : Rat) else -1) * ratPow t (2 * m) / (fact (2 * m) : Rat)) (N + 1)

/-- Exact rational sine Taylor partial sum `∑_{m=0}^N (-1)^m t^{2m+1} / (2m+1)!`. -/
def sinSeries (t : Rat) (N : Nat) : Rat :=
  sumFirst (fun m => (if m % 2 = 0 then (1 : Rat) else -1) * ratPow t (2 * m + 1) / (fact (2 * m + 1) : Rat)) (N + 1)

/-- Axis-aligned spin exponential approximation `cos_N(t)·1 + sin_N(t)·ω`. -/
def qExpSeries (ω : QuatQ) (t : Rat) (N : Nat) : QuatQ :=
  qAdd (qScale (cosSeries t N) qOne) (qScale (sinSeries t N) ω)

/-- **THE ONE UNIFIED UNIT-MOTION OPERATOR ON ALL OF `ℍ`:**
    `qExp Ω N = ∑_{k=0}^N Ω^k / k!`.
    - Along the real axis `Ω = x·1`: gives real scaling `expSeries x N`.
    - Along ANY pure imaginary axis `Ω = t·ω̂` (`ω̂² = -1`): gives pure unit-circle
      rotation `cos_N(t)·1 + sin_N(t)·ω̂` with ZERO explosion (`‖exp(t ω̂)‖² = 1`)! -/
def qExp (Ω : QuatQ) (N : Nat) : QuatQ :=
  qSumFirst (fun k => qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)) (N + 1)

theorem qExp_zero_gen (N : Nat) : qExp qZero N = qOne := by
  induction N with
  | zero =>
      ext <;> simp [qExp, qSumFirst, qPow, fact, qAdd, qScale, qOne, qZero] <;> grind
  | succ N ih =>
      change qAdd (qExp qZero N) (qScale ((1 : Rat) / (fact (N + 1) : Rat)) (qPow qZero (N + 1))) = qOne
      rw [ih]
      have hpow0 : qPow qZero (N + 1) = qZero := by rw [qPow_succ, qMul_zero_right]
      rw [hpow0, qScale_qZero, qAdd_zero_right]

theorem qExp_conj (Ω : QuatQ) (N : Nat) :
    qConj (qExp Ω N) = qExp (qConj Ω) N := by
  unfold qExp
  rw [qSumFirst_conj]
  apply qSumFirst_congr
  intro k _
  rw [qConj_scale, qConj_qPow]

/-- **Real-Axis Lens:** Restricting unit motion `qExp` to the 1D real axis
    `Ω = x · 1` recovers `expSeries x N` identically. -/
theorem qExp_real (x : Rat) (N : Nat) :
    qExp (qScale x qOne) N = qScale (expSeries x N) qOne := by
  unfold qExp expSeries
  ext
  · rw [qSumFirst_w]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).w =
        sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1) := by simp [qScale, qOne]
    rw [hrhs]
    apply sumFirst_congr
    intro k _
    rw [qPow_real]
    simp only [qScale, qOne]; grind
  · rw [qSumFirst_x]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).x = 0 := by
      simp [qScale, qOne]
    rw [hrhs]
    have hz : sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale x qOne) k)).x) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr; intro k _; rw [qPow_real]; simp [qScale, qOne]
    rw [hz, sumFirst_const]; grind
  · rw [qSumFirst_y]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).y = 0 := by
      simp [qScale, qOne]
    rw [hrhs]
    have hz : sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale x qOne) k)).y) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr; intro k _; rw [qPow_real]; simp [qScale, qOne]
    rw [hz, sumFirst_const]; grind
  · rw [qSumFirst_z]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).z = 0 := by
      simp [qScale, qOne]
    rw [hrhs]
    have hz : sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale x qOne) k)).z) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr; intro k _; rw [qPow_real]; simp [qScale, qOne]
    rw [hz, sumFirst_const]; grind


/-- Exact finite sum in `DualQ`. -/
def dSumFirst (f : Nat → DualQ) : Nat → DualQ
  | 0     => dZero
  | n + 1 => dAdd (dSumFirst f n) (f n)

/-- Dual-quaternion exponential partial sum `∑_{k=0}^N q^k / k!`. -/
def dExp (q : DualQ) (N : Nat) : DualQ :=
  dSumFirst (fun k => dScale ((1 : Rat) / (fact k : Rat)) (dPow q k)) (N + 1)

theorem dPow_pureEps_ge_two (Ω : QuatQ) (k : Nat) (hk : 2 ≤ k) :
    dPow ⟨qZero, Ω⟩ k = dZero := by
  match k with
  | 0 => omega
  | 1 => omega
  | 2 =>
      simp only [dPow, dMul, dOne, dZero, qMul_one_left, qMul_zero_left, qMul_zero_right, qAdd_zero_left]
  | k' + 3 =>
      have ih := dPow_pureEps_ge_two Ω (k' + 2) (by omega)
      change dMul (dPow ⟨qZero, Ω⟩ (k' + 2)) ⟨qZero, Ω⟩ = dZero
      rw [ih]
      simp only [dMul, dZero, qMul_zero_left, qAdd_zero_left]

/-- **`qExp` on Pure Infinitesimal `ε·Ω` Terminates at Term 1 as `1 + ε·Ω`:**
    Because `(ε·Ω)² = 0`, EVERY truncation `N ≥ 1` of `dExp ⟨0, Ω⟩ N` equals `⟨1, Ω⟩`! -/
theorem dExp_eps_step (Ω : QuatQ) (N : Nat) (hN : 1 ≤ N) :
    dExp ⟨qZero, Ω⟩ N = ⟨qOne, Ω⟩ := by
  induction N with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          unfold dExp
          change dAdd (dAdd dZero (dScale ((1 : Rat) / (fact 0 : Rat)) (dPow ⟨qZero, Ω⟩ 0)))
                      (dScale ((1 : Rat) / (fact 1 : Rat)) (dPow ⟨qZero, Ω⟩ 1)) = ⟨qOne, Ω⟩
          have hf0 : (1 : Rat) / (fact 0 : Rat) = 1 := by simp [fact]; grind
          have hf1 : (1 : Rat) / (fact 1 : Rat) = 1 := by simp [fact]; grind
          rw [hf0, hf1]
          simp only [dPow, dMul, dAdd, dScale, dOne, dZero,
            qMul_one_left, qMul_zero_right,
            qScale_one, qScale_qZero, qAdd_zero_left, qAdd_zero_right]
      | succ j =>
          change dAdd (dExp ⟨qZero, Ω⟩ (j + 1))
            (dScale ((1 : Rat) / (fact (j + 2) : Rat)) (dPow ⟨qZero, Ω⟩ (j + 2))) = ⟨qOne, Ω⟩
          rw [ih (by omega), dPow_pureEps_ge_two Ω (j + 2) (by omega)]
          simp only [dScale, dZero, dAdd, qScale_qZero, qAdd_zero_right]


-- =====================================================================
-- 2. CAUCHY CONTINUUM (`IsCauchy`, `CauchyEq`, `QCauchy`, `QCauchyEq`)
-- =====================================================================

/-- Constant rational Cauchy sequence representing `q ∈ ℚ ⊂ ℝ`. -/
def constSeq (q : Rat) : Nat → Rat := fun _ => q


/-- Cauchy sequence predicate over `Rat` (zero axioms, zero external libraries). -/
def IsCauchy (seq : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ratAbs (seq m - seq n) ≤ ε

/-- Exact Cauchy real equality `lim (a_n - b_n) = 0`. -/
def CauchyEq (a b : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (a n - b n) ≤ ε

/-- Quaternion Cauchy convergence (all 4 components Cauchy). -/
def QCauchy (seq : Nat → QuatQ) : Prop :=
  IsCauchy (fun n => (seq n).w) ∧ IsCauchy (fun n => (seq n).x) ∧
  IsCauchy (fun n => (seq n).y) ∧ IsCauchy (fun n => (seq n).z)

/-- Quaternion Cauchy equality (all 4 components equivalent). -/
def QCauchyEq (a b : Nat → QuatQ) : Prop :=
  CauchyEq (fun n => (a n).w) (fun n => (b n).w) ∧
  CauchyEq (fun n => (a n).x) (fun n => (b n).x) ∧
  CauchyEq (fun n => (a n).y) (fun n => (b n).y) ∧
  CauchyEq (fun n => (a n).z) (fun n => (b n).z)

theorem isCauchy_const (c : Rat) : IsCauchy (fun _ => c) := by
  intro ε hε; refine ⟨0, fun _ _ _ _ => ?_⟩; rw [ratAbs_le_iff]; grind

theorem cauchyEq_refl (a : Nat → Rat) : CauchyEq a a := by
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩; rw [ratAbs_le_iff]; grind

theorem cauchyEq_symm {a b : Nat → Rat} (h : CauchyEq a b) : CauchyEq b a := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [ratAbs_sub_comm]
  exact hN n hn

theorem cauchyEq_trans {a b c : Nat → Rat} (hab : CauchyEq a b) (hbc : CauchyEq b c) :
    CauchyEq a c := by
  intro ε hε
  rcases hab (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hbc (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a n - c n = (a n - b n) + (b n - c n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a n - b n) (b n - c n)
  grind

theorem cauchyEq_const_eq {c₁ c₂ : Rat} (h : CauchyEq (fun _ => c₁) (fun _ => c₂)) :
    c₁ = c₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : 0 < ratAbs (c₁ - c₂) := by unfold ratAbs; split <;> grind
  rcases h (ratAbs (c₁ - c₂) / 2) (by grind) with ⟨N, hN⟩
  have hb := hN N (Nat.le_refl N)
  grind

theorem cauchyEq_of_cauchy_eq {a b : Nat → Rat} (ha : IsCauchy a) (heq : CauchyEq a b) :
    IsCauchy b := by
  intro ε hε
  rcases ha (ε / 3) (by grind) with ⟨N₁, hN₁⟩
  rcases heq (ε / 3) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
  have h1 := hN₂ m (Nat.le_trans (Nat.le_max_right _ _) hm)
  have h2 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h3 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : b m - b n = (-(a m - b m)) + ((a m - a n) + (a n - b n)) := by grind
  rw [hsp]
  have t1 := ratAbs_tri (-(a m - b m)) ((a m - a n) + (a n - b n))
  have t2 := ratAbs_tri (a m - a n) (a n - b n)
  rw [ratAbs_neg] at t1
  grind

theorem isCauchy_bounded {a : Nat → Rat} (ha : IsCauchy a) :
    ∃ M : Rat, 0 < M ∧ ∀ n : Nat, ratAbs (a n) ≤ M := by
  rcases ha 1 (by grind) with ⟨N, hN⟩
  have hfin : ∀ k : Nat, ∃ B : Rat, 0 < B ∧ ∀ j : Nat, j ≤ k → ratAbs (a j) ≤ B := by
    intro k
    induction k with
    | zero =>
        refine ⟨ratAbs (a 0) + 1, by have := ratAbs_nonneg (a 0); grind, fun j hj => ?_⟩
        have : j = 0 := by omega
        subst this; grind
    | succ k ih =>
        rcases ih with ⟨B, hB, hBk⟩
        refine ⟨B + ratAbs (a (k + 1)), by have := ratAbs_nonneg (a (k + 1)); grind, fun j hj => ?_⟩
        by_cases hjk : j ≤ k
        · have := hBk j hjk; have := ratAbs_nonneg (a (k + 1)); grind
        · have : j = k + 1 := by omega
          subst this; grind
  rcases hfin N with ⟨B, hB, hBN⟩
  refine ⟨B + 1, by grind, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := hBN n hn; grind
  · have h1 := hN n N (by omega) (Nat.le_refl N)
    have h2 := hBN N (Nat.le_refl N)
    have hsp : a n = (a n - a N) + a N := by grind
    rw [hsp]
    have htri := ratAbs_tri (a n - a N) (a N)
    grind

theorem cauchyEq_add {a₁ b₁ a₂ b₂ : Nat → Rat}
    (h1 : CauchyEq a₁ b₁) (h2 : CauchyEq a₂ b₂) :
    CauchyEq (fun n => a₁ n + a₂ n) (fun n => b₁ n + b₂ n) := by
  intro ε hε
  rcases h1 (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases h2 (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a₁ n + a₂ n - (b₁ n + b₂ n) = (a₁ n - b₁ n) + (a₂ n - b₂ n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a₁ n - b₁ n) (a₂ n - b₂ n)
  grind

theorem cauchyEq_sub {a₁ b₁ a₂ b₂ : Nat → Rat}
    (h1 : CauchyEq a₁ b₁) (h2 : CauchyEq a₂ b₂) :
    CauchyEq (fun n => a₁ n - a₂ n) (fun n => b₁ n - b₂ n) := by
  intro ε hε
  rcases h1 (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases h2 (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a₁ n - a₂ n - (b₁ n - b₂ n) = (a₁ n - b₁ n) + (-(a₂ n - b₂ n)) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a₁ n - b₁ n) (-(a₂ n - b₂ n))
  rw [ratAbs_neg] at htri
  grind

theorem cauchyEq_neg {a b : Nat → Rat} (h : CauchyEq a b) :
    CauchyEq (fun n => -a n) (fun n => -b n) := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsp : -a n - -b n = -(a n - b n) := by grind
  rw [hsp, ratAbs_neg]
  exact hN n hn

theorem cauchyEq_mul_const_left (c : Rat) {a b : Nat → Rat} (h : CauchyEq a b) :
    CauchyEq (fun n => c * a n) (fun n => c * b n) := by
  intro ε hε
  let M : Rat := ratAbs c + 1
  have hM : 0 < M := by have := ratAbs_nonneg c; simp only [M]; grind
  rcases h (ε / M) (rat_div_pos hε hM) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsp : c * a n - c * b n = c * (a n - b n) := by grind
  rw [hsp, ratAbs_mul]
  have h1 := hN n hn
  have h2 := rat_mul_le_mul (ratAbs_nonneg c) (ratAbs_nonneg _) (by simp only [M]; grind : ratAbs c ≤ M) h1
  have hne : M ≠ 0 := by grind
  have h3 : M * (ε / M) = ε := by grind
  grind

theorem cauchyEq_mul {a₁ b₁ a₂ b₂ : Nat → Rat}
    (ha₁ : IsCauchy a₁) (hb₂ : IsCauchy b₂)
    (h1 : CauchyEq a₁ b₁) (h2 : CauchyEq a₂ b₂) :
    CauchyEq (fun n => a₁ n * a₂ n) (fun n => b₁ n * b₂ n) := by
  rcases isCauchy_bounded ha₁ with ⟨M₁, hM₁, hbd₁⟩
  rcases isCauchy_bounded hb₂ with ⟨M₂, hM₂, hbd₂⟩
  intro ε hε
  rcases h2 (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨N₁, hN₁⟩
  rcases h1 (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have hsp : a₁ n * a₂ n - b₁ n * b₂ n = a₁ n * (a₂ n - b₂ n) + (a₁ n - b₁ n) * b₂ n := by grind
  rw [hsp]
  have htri := ratAbs_tri (a₁ n * (a₂ n - b₂ n)) ((a₁ n - b₁ n) * b₂ n)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have d2 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d1 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have p1 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) (hbd₁ n) d2
  have p2 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) d1 (hbd₂ n)
  have hne1 : M₁ ≠ 0 := by grind
  have hne2 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind

theorem isCauchy_add {a b : Nat → Rat} (ha : IsCauchy a) (hb : IsCauchy b) :
    IsCauchy (fun n => a n + b n) := by
  intro ε hε
  rcases ha (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hb (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
  have hsp : (a m + b m) - (a n + b n) = (a m - a n) + (b m - b n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a m - a n) (b m - b n)
  have h1 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem isCauchy_mul_const (c : Rat) {a : Nat → Rat} (ha : IsCauchy a) :
    IsCauchy (fun n => c * a n) := by
  intro ε hε
  let M : Rat := ratAbs c + 1
  have hM : 0 < M := by have := ratAbs_nonneg c; simp only [M]; grind
  rcases ha (ε / M) (rat_div_pos hε hM) with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have hsp : c * a m - c * a n = c * (a m - a n) := by grind
  rw [hsp, ratAbs_mul]
  have h1 := hN m n hm hn
  have h2 := rat_mul_le_mul (ratAbs_nonneg c) (ratAbs_nonneg _) (by simp only [M]; grind : ratAbs c ≤ M) h1
  have hne : M ≠ 0 := by grind
  have h3 : M * (ε / M) = ε := by grind
  grind

theorem isCauchy_mul {a b : Nat → Rat} (ha : IsCauchy a) (hb : IsCauchy b) :
    IsCauchy (fun n => a n * b n) := by
  rcases isCauchy_bounded ha with ⟨M₁, hM₁, hbd₁⟩
  rcases isCauchy_bounded hb with ⟨M₂, hM₂, hbd₂⟩
  intro ε hε
  rcases hb (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨N₁, hN₁⟩
  rcases ha (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
  have hsp : a m * b m - a n * b n = a m * (b m - b n) + (a m - a n) * b n := by grind
  rw [hsp]
  have htri := ratAbs_tri (a m * (b m - b n)) ((a m - a n) * b n)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have d2 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d1 := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have p1 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) (hbd₁ m) d2
  have p2 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) d1 (hbd₂ n)
  have hne1 : M₁ ≠ 0 := by grind
  have hne2 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind

theorem qcauchy_const (q : QuatQ) : QCauchy (fun _ => q) :=
  ⟨isCauchy_const q.w, isCauchy_const q.x, isCauchy_const q.y, isCauchy_const q.z⟩

theorem qcauchyEq_refl (a : Nat → QuatQ) : QCauchyEq a a :=
  ⟨cauchyEq_refl _, cauchyEq_refl _, cauchyEq_refl _, cauchyEq_refl _⟩

theorem qcauchyEq_symm {a b : Nat → QuatQ} (h : QCauchyEq a b) : QCauchyEq b a :=
  ⟨cauchyEq_symm h.1, cauchyEq_symm h.2.1, cauchyEq_symm h.2.2.1, cauchyEq_symm h.2.2.2⟩

theorem qcauchyEq_trans {a b c : Nat → QuatQ} (h1 : QCauchyEq a b) (h2 : QCauchyEq b c) :
    QCauchyEq a c :=
  ⟨cauchyEq_trans h1.1 h2.1, cauchyEq_trans h1.2.1 h2.2.1,
   cauchyEq_trans h1.2.2.1 h2.2.2.1, cauchyEq_trans h1.2.2.2 h2.2.2.2⟩

theorem qcauchyEq_conj {a b : Nat → QuatQ} (h : QCauchyEq a b) :
    QCauchyEq (fun n => qConj (a n)) (fun n => qConj (b n)) :=
  ⟨h.1, cauchyEq_neg h.2.1, cauchyEq_neg h.2.2.1, cauchyEq_neg h.2.2.2⟩

theorem qcauchyEq_mul {a₁ b₁ a₂ b₂ : Nat → QuatQ}
    (ha₁ : QCauchy a₁) (hb₂ : QCauchy b₂)
    (h1 : QCauchyEq a₁ b₁) (h2 : QCauchyEq a₂ b₂) :
    QCauchyEq (fun n => qMul (a₁ n) (a₂ n)) (fun n => qMul (b₁ n) (b₂ n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qMul]
    exact cauchyEq_sub (cauchyEq_sub (cauchyEq_sub
      (cauchyEq_mul ha₁.1 hb₂.1 h1.1 h2.1) (cauchyEq_mul ha₁.2.1 hb₂.2.1 h1.2.1 h2.2.1))
      (cauchyEq_mul ha₁.2.2.1 hb₂.2.2.1 h1.2.2.1 h2.2.2.1))
      (cauchyEq_mul ha₁.2.2.2 hb₂.2.2.2 h1.2.2.2 h2.2.2.2)
  · simp only [qMul]
    exact cauchyEq_sub (cauchyEq_add (cauchyEq_add
      (cauchyEq_mul ha₁.1 hb₂.2.1 h1.1 h2.2.1) (cauchyEq_mul ha₁.2.1 hb₂.1 h1.2.1 h2.1))
      (cauchyEq_mul ha₁.2.2.1 hb₂.2.2.2 h1.2.2.1 h2.2.2.2))
      (cauchyEq_mul ha₁.2.2.2 hb₂.2.2.1 h1.2.2.2 h2.2.2.1)
  · simp only [qMul]
    exact cauchyEq_add (cauchyEq_add (cauchyEq_sub
      (cauchyEq_mul ha₁.1 hb₂.2.2.1 h1.1 h2.2.2.1) (cauchyEq_mul ha₁.2.1 hb₂.2.2.2 h1.2.1 h2.2.2.2))
      (cauchyEq_mul ha₁.2.2.1 hb₂.1 h1.2.2.1 h2.1))
      (cauchyEq_mul ha₁.2.2.2 hb₂.2.1 h1.2.2.2 h2.2.1)
  · simp only [qMul]
    exact cauchyEq_add (cauchyEq_sub (cauchyEq_add
      (cauchyEq_mul ha₁.1 hb₂.2.2.2 h1.1 h2.2.2.2) (cauchyEq_mul ha₁.2.1 hb₂.2.2.1 h1.2.1 h2.2.2.1))
      (cauchyEq_mul ha₁.2.2.1 hb₂.2.1 h1.2.2.1 h2.2.1))
      (cauchyEq_mul ha₁.2.2.2 hb₂.1 h1.2.2.2 h2.1)


-- =====================================================================
-- 3. CONTINUITY, LIMITS, DERIVATIVES, 1D POLYNOMIALS & CONSTRUCTIVE FTC
-- =====================================================================

/-- Sequence limit `x n → L` over `Rat`. -/
def SeqTendsTo (x : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x n - L) < ε

/-- 4D Quaternion sequence limit `q n → L` (all four components converge). -/
def QSeqTendsTo (x : Nat → QuatQ) (L : QuatQ) : Prop :=
  SeqTendsTo (fun n => (x n).w) L.w ∧
  SeqTendsTo (fun n => (x n).x) L.x ∧
  SeqTendsTo (fun n => (x n).y) L.y ∧
  SeqTendsTo (fun n => (x n).z) L.z

/-- Exact bridge to `CauchyEq`: `SeqTendsTo x L` iff `x` is Cauchy-equivalent to `constSeq L`. -/
theorem seqTendsTo_iff_cauchyEq (x : Nat → Rat) (L : Rat) :
    SeqTendsTo x L ↔ CauchyEq x (constSeq L) := by
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => by have := hN n hn; simp only [constSeq]; grind⟩
  · intro h ε hε
    rcases h (ε / 2) (by grind) with ⟨N, hN⟩
    exact ⟨N, fun n hn => by have := hN n hn; simp only [constSeq] at this; grind⟩

/-- **Uniqueness of Sequence Limits:** -/
theorem seqTendsTo_unique {x : Nat → Rat} {L₁ L₂ : Rat}
    (h1 : SeqTendsTo x L₁) (h2 : SeqTendsTo x L₂) : L₁ = L₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : (0 : Rat) < ratAbs (L₁ - L₂) := by unfold ratAbs; split <;> grind
  rcases h1 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases h2 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨N₂, hN₂⟩
  let n : Nat := Nat.max N₁ N₂
  have d1 := hN₁ n (Nat.le_max_left _ _)
  have d2 := hN₂ n (Nat.le_max_right _ _)
  have hsp : L₁ - L₂ = (L₁ - x n) + (x n - L₂) := by grind
  have htri := ratAbs_tri (L₁ - x n) (x n - L₂)
  rw [← hsp, ratAbs_sub_comm L₁ (x n)] at htri
  grind

theorem qSeqTendsTo_unique {x : Nat → QuatQ} {L₁ L₂ : QuatQ}
    (h1 : QSeqTendsTo x L₁) (h2 : QSeqTendsTo x L₂) : L₁ = L₂ :=
  QuatQ.ext (seqTendsTo_unique h1.1 h2.1) (seqTendsTo_unique h1.2.1 h2.2.1)
            (seqTendsTo_unique h1.2.2.1 h2.2.2.1) (seqTendsTo_unique h1.2.2.2 h2.2.2.2)

/-- **Every Convergent Sequence Is Cauchy:** -/
theorem seqTendsTo_isCauchy {x : Nat → Rat} {L : Rat} (h : SeqTendsTo x L) :
    IsCauchy x := by
  intro ε hε
  rcases h (ε / 2) (by grind) with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have d1 := hN m hm
  have d2 := hN n hn
  have hsp : x m - x n = (x m - L) + (L - x n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (x m - L) (L - x n)
  rw [ratAbs_sub_comm L (x n)] at htri
  grind

theorem qSeqTendsTo_isQCauchy {x : Nat → QuatQ} {L : QuatQ} (h : QSeqTendsTo x L) :
    QCauchy x :=
  ⟨seqTendsTo_isCauchy h.1, seqTendsTo_isCauchy h.2.1,
   seqTendsTo_isCauchy h.2.2.1, seqTendsTo_isCauchy h.2.2.2⟩

theorem seqTendsTo_const (c : Rat) : SeqTendsTo (fun _ => c) c := by
  intro ε hε
  exact ⟨0, fun _ _ => by unfold ratAbs; split <;> grind⟩

theorem seqTendsTo_add {x y : Nat → Rat} {L₁ L₂ : Rat}
    (hx : SeqTendsTo x L₁) (hy : SeqTendsTo y L₂) :
    SeqTendsTo (fun n => x n + y n) (L₁ + L₂) := by
  intro ε hε
  rcases hx (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hy (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : x n + y n - (L₁ + L₂) = (x n - L₁) + (y n - L₂) := by grind
  rw [hsp]
  have htri := ratAbs_tri (x n - L₁) (y n - L₂)
  grind

theorem seqTendsTo_neg {x : Nat → Rat} {L : Rat} (hx : SeqTendsTo x L) :
    SeqTendsTo (fun n => -x n) (-L) := by
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsp : -x n - -L = -(x n - L) := by grind
  rw [hsp, ratAbs_neg]
  exact hN n hn

theorem seqTendsTo_sub {x y : Nat → Rat} {L₁ L₂ : Rat}
    (hx : SeqTendsTo x L₁) (hy : SeqTendsTo y L₂) :
    SeqTendsTo (fun n => x n - y n) (L₁ - L₂) := by
  have h := seqTendsTo_add hx (seqTendsTo_neg hy)
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have heq : x n - y n - (L₁ - L₂) = x n + -y n - (L₁ + -L₂) := by grind
  rwa [heq]

theorem seqTendsTo_mul {x y : Nat → Rat} {L₁ L₂ : Rat}
    (hx : SeqTendsTo x L₁) (hy : SeqTendsTo y L₂) :
    SeqTendsTo (fun n => x n * y n) (L₁ * L₂) := by
  intro ε hε
  let M₁ : Rat := ratAbs L₁ + 1
  let M₂ : Rat := ratAbs L₂ + 1
  have hM₁ : (0 : Rat) < M₁ := by have := ratAbs_nonneg L₁; simp only [M₁]; grind
  have hM₂ : (0 : Rat) < M₂ := by have := ratAbs_nonneg L₂; simp only [M₂]; grind
  rcases hx 1 (by grind) with ⟨N₀, hN₀⟩
  rcases hy (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨N₁, hN₁⟩
  rcases hx (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₀ (Nat.max N₁ N₂), fun n hn => ?_⟩
  have h0 := hN₀ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  have hbd : ratAbs (x n) ≤ M₁ := by
    have hsp : x n = (x n - L₁) + L₁ := by grind
    have htri := ratAbs_tri (x n - L₁) L₁
    rw [← hsp] at htri
    simp only [M₁]; grind
  have hsp : x n * y n - L₁ * L₂ = x n * (y n - L₂) + (x n - L₁) * L₂ := by grind
  rw [hsp]
  have htri := ratAbs_tri (x n * (y n - L₂)) ((x n - L₁) * L₂)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have p1 : ratAbs (x n) * ratAbs (y n - L₂) < M₁ * (ε / (2 * M₁)) := by
    have hle := Rat.mul_le_mul_of_nonneg_right hbd (ratAbs_nonneg (y n - L₂))
    have hlt := Rat.mul_lt_mul_of_pos_left h1 hM₁
    grind
  have p2 : ratAbs (x n - L₁) * ratAbs L₂ < (ε / (2 * M₂)) * M₂ := by
    have hle := Rat.mul_le_mul_of_nonneg_left (by simp only [M₂]; grind : ratAbs L₂ ≤ M₂)
      (ratAbs_nonneg (x n - L₁))
    have hlt := Rat.mul_lt_mul_of_pos_right h2 hM₂
    grind
  have hM₁0 : M₁ ≠ 0 := by grind
  have hM₂0 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind


/-- Punctured Microscope limit: `f(x) → L` as `x → a` (`x ≠ a`). -/
def LimAt (f : Rat → Rat) (a L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x : Rat, 0 < ratAbs (x - a) → ratAbs (x - a) < δ → ratAbs (f x - L) < ε

/-- Right-hand Microscope limit: `f(x) → L` as `x → a⁺`. -/
def LimAtRight (f : Rat → Rat) (a L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x : Rat, a < x → x < a + δ → ratAbs (f x - L) < ε

/-- Telescope limit: `f(x) → L` as `x → +∞`. -/
def LimAtInf (f : Rat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ M : Rat, 0 < M ∧
      ∀ x : Rat, M < x → ratAbs (f x - L) < ε

theorem limAt_unique {f : Rat → Rat} {a L₁ L₂ : Rat}
    (h1 : LimAt f a L₁) (h2 : LimAt f a L₂) : L₁ = L₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : (0 : Rat) < ratAbs (L₁ - L₂) := by unfold ratAbs; split <;> grind
  rcases h1 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases h2 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  have hδ : (0 : Rat) < δ := by simp only [δ]; split <;> grind
  let x : Rat := a + δ / 2
  have hxa : ratAbs (x - a) = δ / 2 := by
    simp only [x]; unfold ratAbs; split <;> grind
  have d1 := hmod₁ x (by rw [hxa]; grind) (by rw [hxa]; simp only [δ]; split <;> grind)
  have d2 := hmod₂ x (by rw [hxa]; grind) (by rw [hxa]; simp only [δ]; split <;> grind)
  have hsp : L₁ - L₂ = (L₁ - f x) + (f x - L₂) := by grind
  have htri := ratAbs_tri (L₁ - f x) (f x - L₂)
  rw [← hsp, ratAbs_sub_comm L₁ (f x)] at htri
  grind


theorem limAt_const (c a : Rat) : LimAt (fun _ => c) a c :=
  fun _ hε => ⟨1, by grind, fun _ _ _ => by unfold ratAbs; split <;> grind⟩

theorem limAt_id (a : Rat) : LimAt (fun x => x) a a :=
  fun ε hε => ⟨ε, hε, fun _ _ hlt => hlt⟩

theorem limAt_congr {f g : Rat → Rat} {a L : Rat}
    (heq : ∃ η : Rat, 0 < η ∧ ∀ x : Rat, 0 < ratAbs (x - a) → ratAbs (x - a) < η → f x = g x)
    (hf : LimAt f a L) : LimAt g a L := by
  rcases heq with ⟨η, hη, hfg⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hmod⟩
  let δ : Rat := if δ₁ ≤ η then δ₁ else η
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x hpos hlt => ?_⟩
  have hlt1 : ratAbs (x - a) < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
  have hlt2 : ratAbs (x - a) < η := by simp only [δ] at hlt; split at hlt <;> grind
  rw [← hfg x hpos hlt2]
  exact hmod x hpos hlt1

theorem limAt_add {f g : Rat → Rat} {a L₁ L₂ : Rat}
    (hf : LimAt f a L₁) (hg : LimAt g a L₂) :
    LimAt (fun x => f x + g x) a (L₁ + L₂) := by
  intro ε hε
  rcases hf (ε / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases hg (ε / 2) (by grind) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x hpos hlt => ?_⟩
  have d1 := hmod₁ x hpos (by simp only [δ] at hlt; split at hlt <;> grind)
  have d2 := hmod₂ x hpos (by simp only [δ] at hlt; split at hlt <;> grind)
  have hsp : f x + g x - (L₁ + L₂) = (f x - L₁) + (g x - L₂) := by grind
  rw [hsp]
  have htri := ratAbs_tri (f x - L₁) (g x - L₂)
  grind

theorem limAt_mul {f g : Rat → Rat} {a L₁ L₂ : Rat}
    (hf : LimAt f a L₁) (hg : LimAt g a L₂) :
    LimAt (fun x => f x * g x) a (L₁ * L₂) := by
  intro ε hε
  let M₁ : Rat := ratAbs L₁ + 1
  let M₂ : Rat := ratAbs L₂ + 1
  have hM₁ : (0 : Rat) < M₁ := by have := ratAbs_nonneg L₁; simp only [M₁]; grind
  have hM₂ : (0 : Rat) < M₂ := by have := ratAbs_nonneg L₂; simp only [M₂]; grind
  rcases hf 1 (by grind) with ⟨δ₀, hδ₀, hmod₀⟩
  rcases hg (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases hf (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ12 : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  let δ : Rat := if δ₀ ≤ δ12 then δ₀ else δ12
  refine ⟨δ, by simp only [δ, δ12]; split <;> split <;> grind, fun x hpos hlt => ?_⟩
  have hlt0 : ratAbs (x - a) < δ₀ := by simp only [δ, δ12] at hlt; split at hlt <;> grind
  have hlt1 : ratAbs (x - a) < δ₁ := by
    simp only [δ, δ12] at hlt; split at hlt <;> split at hlt <;> grind
  have hlt2 : ratAbs (x - a) < δ₂ := by
    simp only [δ, δ12] at hlt; split at hlt <;> split at hlt <;> grind
  have h0 := hmod₀ x hpos hlt0
  have h1 := hmod₁ x hpos hlt1
  have h2 := hmod₂ x hpos hlt2
  have hbd : ratAbs (f x) ≤ M₁ := by
    have hsp : f x = (f x - L₁) + L₁ := by grind
    have htri := ratAbs_tri (f x - L₁) L₁
    rw [← hsp] at htri
    simp only [M₁]; grind
  have hsp : f x * g x - L₁ * L₂ = f x * (g x - L₂) + (f x - L₁) * L₂ := by grind
  rw [hsp]
  have htri := ratAbs_tri (f x * (g x - L₂)) ((f x - L₁) * L₂)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have p1 : ratAbs (f x) * ratAbs (g x - L₂) < M₁ * (ε / (2 * M₁)) := by
    have hle := Rat.mul_le_mul_of_nonneg_right hbd (ratAbs_nonneg (g x - L₂))
    have hlt' := Rat.mul_lt_mul_of_pos_left h1 hM₁
    grind
  have p2 : ratAbs (f x - L₁) * ratAbs L₂ < (ε / (2 * M₂)) * M₂ := by
    have hle := Rat.mul_le_mul_of_nonneg_left (by simp only [M₂]; grind : ratAbs L₂ ≤ M₂)
      (ratAbs_nonneg (f x - L₁))
    have hlt' := Rat.mul_lt_mul_of_pos_right h2 hM₂
    grind
  have hM₁0 : M₁ ≠ 0 := by grind
  have hM₂0 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind


/-- Pointwise continuity of `f : Rat → Rat` at `a`. -/
def ContinuousAt (f : Rat → Rat) (a : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x : Rat, ratAbs (x - a) < δ → ratAbs (f x - f a) < ε

/-- Global pointwise continuity of `f : Rat → Rat`. -/
def Continuous (f : Rat → Rat) : Prop :=
  ∀ a : Rat, ContinuousAt f a

/-- Global uniform continuity of `f : Rat → Rat`. -/
def UnifContinuous (f : Rat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x y : Rat, ratAbs (x - y) < δ → ratAbs (f x - f y) < ε

/-- Joint pointwise continuity of a binary static operation `op : Rat → Rat → Rat` at `(a, b)`. -/
def ContinuousAt2 (op : Rat → Rat → Rat) (a b : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x y : Rat, ratAbs (x - a) < δ → ratAbs (y - b) < δ →
        ratAbs (op x y - op a b) < ε

def Continuous2 (op : Rat → Rat → Rat) : Prop :=
  ∀ a b : Rat, ContinuousAt2 op a b

/-- Global pointwise continuity of a 4D quaternion trajectory `f : Rat → QuatQ`. -/
def QContinuous (f : Rat → QuatQ) : Prop :=
  Continuous (fun t => (f t).w) ∧
  Continuous (fun t => (f t).x) ∧
  Continuous (fun t => (f t).y) ∧
  Continuous (fun t => (f t).z)

/-- Microscope derivative at `a`: `(f(a + h) - f(a)) / h → f'` as `h → 0` (`h ≠ 0`). -/
def HasDerivAt (f : Rat → Rat) (a f' : Rat) : Prop :=
  LimAt (fun h => (f (a + h) - f a) / h) 0 f'

theorem hasDerivAt_unique {f : Rat → Rat} {a f₁ f₂ : Rat}
    (h1 : HasDerivAt f a f₁) (h2 : HasDerivAt f a f₂) : f₁ = f₂ :=
  limAt_unique h1 h2

theorem hasDerivAt_const (c a : Rat) : HasDerivAt (fun _ => c) a 0 := by
  refine limAt_congr ⟨1, by grind, fun h _ _ => ?_⟩ (limAt_const 0 0)
  grind

theorem hasDerivAt_id (a : Rat) : HasDerivAt (fun x => x) a 1 := by
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ (limAt_const 1 0)
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  grind

theorem hasDerivAt_add {f g : Rat → Rat} {a f' g' : Rat}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := by
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ (limAt_add hf hg)
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  grind

/-- Differentiability at `a` implies continuity at `a` (`f(a + h) → f(a)` as `h → 0`). -/
theorem limAt_zero_of_hasDerivAt {f : Rat → Rat} {a f' : Rat}
    (hf : HasDerivAt f a f') : LimAt (fun h => f (a + h)) 0 (f a) := by
  have hprod : LimAt (fun h => f a + ((f (a + h) - f a) / h) * h) 0 (f a) := by
    have h := limAt_add (limAt_const (f a) 0) (limAt_mul hf (limAt_id 0))
    have hsimp : f a + f' * 0 = f a := by grind
    rwa [hsimp] at h
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ hprod
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  grind

/-- **Limit Leibniz Product Rule:** -/
theorem hasDerivAt_mul {f g : Rat → Rat} {a f' g' : Rat}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') := by
  have hg_cont : LimAt (fun h => g (a + h)) 0 (g a) := limAt_zero_of_hasDerivAt hg
  have hsum := limAt_add (limAt_mul hf hg_cont) (limAt_mul (limAt_const (f a) 0) hg)
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ hsum
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  have hnum : f (a + h) * g (a + h) - f a * g a =
      (f (a + h) - f a) * g (a + h) + f a * (g (a + h) - g a) := by grind
  rw [hnum]
  grind

/-- **Limit Power Rule — `d/dx (x^n) = n · x^(n-1)`:** -/
theorem hasDerivAt_pow (n : Nat) (a : Rat) :
    HasDerivAt (fun x => ratPow x n) a
      (match n with | 0 => 0 | k + 1 => ((k + 1 : Nat) : Rat) * ratPow a k) := by
  induction n with
  | zero =>
      exact hasDerivAt_const 1 a
  | succ k ih =>
      have hmul := hasDerivAt_mul ih (hasDerivAt_id a)
      cases k with
      | zero =>
          have hval : (0 : Rat) * a + ratPow a 0 * 1 = ((1 : Nat) : Rat) * ratPow a 0 := by
            simp only [ratPow]; grind
          rwa [hval] at hmul
      | succ j =>
          have hval : ((j + 1 : Nat) : Rat) * ratPow a j * a + ratPow a (j + 1) * 1 =
              ((j + 1 + 1 : Nat) : Rat) * ratPow a (j + 1) := by
            have hcast : ((j + 1 + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat) + 1 := by
              rw [Rat.natCast_add]; rfl
            rw [hcast, ratPow_succ]
            grind
          rwa [hval] at hmul


/-- Scalar linearity of differentiation (complementing `hasDerivAt_add`). -/
theorem hasDerivAt_scale (c : Rat) {f : Rat → Rat} {a f' : Rat}
    (hf : HasDerivAt f a f') : HasDerivAt (fun x => c * f x) a (c * f') := by
  have h := hasDerivAt_mul (hasDerivAt_const c a) hf
  have hval : 0 * f a + c * f' = c * f' := by grind
  rwa [hval] at h


/-- Evaluate polynomial `[c₀, c₁, ..., c_d]` at `x : Rat` (Horner form). -/
def evalPoly : List Rat → Rat → Rat
  | [],      _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Evaluate the exact same polynomial at dual number `d : DualRat` (`ε² = 0`, zero limits!). -/
def evalPolyDual : List Rat → DualRat → DualRat
  | [],      _ => drZero
  | c :: cs, d => drAdd ⟨c, 0⟩ (drMul d (evalPolyDual cs d))

/-- Formal algebraic derivative of polynomial `[c₀, c₁, c₂, ...]`. -/
def derivPolyAux (k : Nat) : List Rat → List Rat
  | []      => []
  | c :: cs => ((k : Rat) * c) :: derivPolyAux (k + 1) cs

def derivPoly : List Rat → List Rat
  | []      => []
  | _ :: cs => derivPolyAux 1 cs

private theorem evalPoly_derivPolyAux_succ (k : Nat) (cs : List Rat) (a : Rat) :
    evalPoly (derivPolyAux (k + 1) cs) a =
      evalPoly cs a + evalPoly (derivPolyAux k cs) a := by
  induction cs generalizing k with
  | nil => simp only [derivPolyAux, evalPoly]; grind
  | cons c rest ih =>
      simp only [derivPolyAux, evalPoly]
      rw [ih (k + 1)]
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [hcast]
      grind

private theorem evalPoly_derivPolyAux_zero (cs : List Rat) (a : Rat) :
    evalPoly (derivPolyAux 0 cs) a = a * evalPoly (derivPoly cs) a := by
  cases cs with
  | nil => simp only [derivPolyAux, derivPoly, evalPoly]; grind
  | cons c rest =>
      simp only [derivPolyAux, derivPoly, evalPoly]
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [h0]
      grind

/-- Exact Horner recurrence for polynomial differentiation:
    `(c + x · Q(x))' = Q(x) + x · Q'(x)`. -/
theorem evalPoly_derivPoly_cons (c : Rat) (cs : List Rat) (a : Rat) :
    evalPoly (derivPoly (c :: cs)) a = evalPoly cs a + a * evalPoly (derivPoly cs) a := by
  change evalPoly (derivPolyAux 1 cs) a = evalPoly cs a + a * evalPoly (derivPoly cs) a
  rw [evalPoly_derivPolyAux_succ 0 cs a, evalPoly_derivPolyAux_zero cs a]

/-- **Pure Algebraic Zoom Computes Exact Polynomial Derivatives — ZERO Limits!:**
    Evaluating ANY polynomial `P` at `a + ε` (`ε² = 0`) yields `⟨P(a), P'(a)⟩` identically! -/
theorem dual_poly_eq_derivPoly (P : List Rat) (a : Rat) :
    evalPolyDual P ⟨a, 1⟩ = ⟨evalPoly P a, evalPoly (derivPoly P) a⟩ := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalPolyDual, ih, drAdd, drMul, evalPoly]
      rw [evalPoly_derivPoly_cons]
      ext <;> grind

/-- **Microscope Limit Zoom Computes the EXACT Same Polynomial Derivative!:** -/
theorem limit_poly_eq_derivPoly (P : List Rat) (a : Rat) :
    HasDerivAt (evalPoly P) a (evalPoly (derivPoly P) a) := by
  induction P with
  | nil =>
      exact hasDerivAt_const 0 a
  | cons c cs ih =>
      have hstep := hasDerivAt_add (hasDerivAt_const c a) (hasDerivAt_mul (hasDerivAt_id a) ih)
      have hval : (0 : Rat) + (1 * evalPoly cs a + a * evalPoly (derivPoly cs) a) =
          evalPoly (derivPoly (c :: cs)) a := by
        rw [evalPoly_derivPoly_cons]; grind
      rw [hval] at hstep
      exact hstep

/-- **ALGEBRAIC ZOOM = LIMIT ZOOM ON EVERY POLYNOMIAL:**
    Curvature-killing algebra (`ε² = 0`) and microscope limit-zooming (`h → 0`)
    produce the EXACT same derivative for every polynomial `P` at every point `a`! -/
theorem dual_eq_limit_deriv_poly (P : List Rat) (a : Rat) :
    HasDerivAt (evalPoly P) a (evalPolyDual P ⟨a, 1⟩).eps := by
  rw [dual_poly_eq_derivPoly]
  exact limit_poly_eq_derivPoly P a


/-- Iterated polynomial derivative `D^k P`. -/
def iterDerivPoly : Nat → List Rat → List Rat
  | 0,     P => P
  | k + 1, P => derivPoly (iterDerivPoly k P)

/-- Finite operator exponential `exp(hD)(P)(t) = ∑_{k=0}^{P.length} (h^k / k!) · (D^k P)(t)`. -/
def expDerivPoly (P : List Rat) (h t : Rat) : Rat :=
  sumFirst (fun k => (ratPow h k / (fact k : Rat)) * evalPoly (iterDerivPoly k P) t)
    (P.length + 1)

private theorem derivPolyAux_length (k : Nat) (cs : List Rat) :
    (derivPolyAux k cs).length = cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons _ rest ih => simp only [derivPolyAux, List.length_cons, ih]

theorem derivPoly_length (P : List Rat) : (derivPoly P).length = P.length - 1 := by
  cases P with
  | nil => rfl
  | cons _ cs => simp only [derivPoly, derivPolyAux_length, List.length_cons]; omega

theorem iterDerivPoly_length (k : Nat) (P : List Rat) :
    (iterDerivPoly k P).length = P.length - k := by
  induction k with
  | zero => simp [iterDerivPoly]
  | succ m ih =>
      simp only [iterDerivPoly, derivPoly_length, ih]
      omega

theorem iterDerivPoly_eq_nil_of_ge {k : Nat} {P : List Rat} (hk : P.length ≤ k) :
    iterDerivPoly k P = [] := by
  have hlen : (iterDerivPoly k P).length = 0 := by rw [iterDerivPoly_length]; omega
  cases h : iterDerivPoly k P with
  | nil => rfl
  | cons _ _ => rw [h] at hlen; simp at hlen

/-- Exact general Leibniz identity for iterated differentiation of Horner polynomials:
    `D^(m+1)(c + t·Q(t)) = (m + 1) · (D^m Q)(t) + t · (D^(m+1) Q)(t)`. -/
theorem evalPoly_iterDerivPoly_cons (m : Nat) (c : Rat) (cs : List Rat) (t : Rat) :
    evalPoly (iterDerivPoly (m + 1) (c :: cs)) t =
      ((m + 1 : Nat) : Rat) * evalPoly (iterDerivPoly m cs) t +
      t * evalPoly (iterDerivPoly (m + 1) cs) t := by
  induction m generalizing t with
  | zero =>
      simp only [iterDerivPoly]
      rw [evalPoly_derivPoly_cons]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; grind
  | succ k ih =>
      have h1 : HasDerivAt (evalPoly (iterDerivPoly (k + 1) (c :: cs))) t
          (evalPoly (iterDerivPoly (k + 2) (c :: cs)) t) :=
        limit_poly_eq_derivPoly (iterDerivPoly (k + 1) (c :: cs)) t
      have hfun : evalPoly (iterDerivPoly (k + 1) (c :: cs)) =
          fun x => ((k + 1 : Nat) : Rat) * evalPoly (iterDerivPoly k cs) x +
                   x * evalPoly (iterDerivPoly (k + 1) cs) x := by
        funext x; exact ih x
      have hconst_mul : HasDerivAt
          (fun x => ((k + 1 : Nat) : Rat) * evalPoly (iterDerivPoly k cs) x) t
          (0 * evalPoly (iterDerivPoly k cs) t +
           ((k + 1 : Nat) : Rat) * evalPoly (iterDerivPoly (k + 1) cs) t) :=
        hasDerivAt_mul (hasDerivAt_const ((k + 1 : Nat) : Rat) t)
          (limit_poly_eq_derivPoly (iterDerivPoly k cs) t)
      have hx_mul : HasDerivAt
          (fun x => x * evalPoly (iterDerivPoly (k + 1) cs) x) t
          (1 * evalPoly (iterDerivPoly (k + 1) cs) t +
           t * evalPoly (iterDerivPoly (k + 2) cs) t) :=
        hasDerivAt_mul (hasDerivAt_id t)
          (limit_poly_eq_derivPoly (iterDerivPoly (k + 1) cs) t)
      have h2 := hasDerivAt_add hconst_mul hx_mul
      rw [← hfun] at h2
      have heq := hasDerivAt_unique h1 h2
      have hcast : ((k + 1 + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [heq, hcast]
      grind


/-- **Discrete Fundamental Theorem of Calculus — Exact Telescoping!:** -/
theorem sumFirst_telescope (F : Nat → Rat) (N : Nat) :
    sumFirst (fun k => F (k + 1) - F k) N = F N - F 0 := by
  induction N with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_telescope_succ (F : Nat → Rat) (N : Nat) :
    sumFirst (fun k => F (k + 1) - F k) (N + 1) = F (N + 1) - F 0 :=
  sumFirst_telescope F (N + 1)


/-- Left-endpoint Riemann sum of `f` over `[a, b]` using `N + 1` equal slices
    of width `Δt = (b - a) / (N + 1)`. -/
def riemannSum (f : Rat → Rat) (a b : Rat) (N : Nat) : Rat :=
  let dt : Rat := (b - a) / ((N + 1 : Nat) : Rat)
  sumFirst (fun k => f (a + (k : Rat) * dt) * dt) (N + 1)

/-- Continuous Riemann integral `∫_a^b f(t) dt = I` as the exact limit of Riemann sums. -/
def RiemannInt (f : Rat → Rat) (a b I : Rat) : Prop :=
  SeqTendsTo (riemannSum f a b) I

theorem riemannInt_unique {f : Rat → Rat} {a b I₁ I₂ : Rat}
    (h1 : RiemannInt f a b I₁) (h2 : RiemannInt f a b I₂) : I₁ = I₂ :=
  seqTendsTo_unique h1 h2

theorem riemannInt_const (c a b : Rat) : RiemannInt (fun _ => c) a b (c * (b - a)) := by
  have heq : riemannSum (fun _ => c) a b = fun _ => c * (b - a) := by
    funext N
    unfold riemannSum
    rw [sumFirst_const]
    have hpos : (0 : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N)
    have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
    grind
  rw [RiemannInt, heq]
  exact seqTendsTo_const (c * (b - a))

theorem riemannInt_zero (a b : Rat) : RiemannInt (fun _ => 0) a b 0 := by
  have h := riemannInt_const 0 a b
  have hz : (0 : Rat) * (b - a) = 0 := by grind
  rwa [hz] at h

theorem riemannInt_self (f : Rat → Rat) (a : Rat) : RiemannInt f a a 0 := by
  have heq : riemannSum f a a = fun _ => 0 := by
    funext N
    unfold riemannSum
    have hdt : (a - a) / ((N + 1 : Nat) : Rat) = 0 := by grind
    have hcongr :
        sumFirst (fun k => f (a + (k : Rat) * ((a - a) / ((N + 1 : Nat) : Rat))) *
          ((a - a) / ((N + 1 : Nat) : Rat))) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr
      intro k _
      rw [hdt]; grind
    rw [hcongr, sumFirst_const]; grind
  rw [RiemannInt, heq]
  exact seqTendsTo_const 0

theorem riemannInt_add {f g : Rat → Rat} {a b I₁ I₂ : Rat}
    (hf : RiemannInt f a b I₁) (hg : RiemannInt g a b I₂) :
    RiemannInt (fun t => f t + g t) a b (I₁ + I₂) := by
  have heq : riemannSum (fun t => f t + g t) a b =
      fun N => riemannSum f a b N + riemannSum g a b N := by
    funext N
    unfold riemannSum
    rw [← sumFirst_add_fn]
    apply sumFirst_congr
    intro k _; grind
  rw [RiemannInt, heq]
  exact seqTendsTo_add hf hg

theorem riemannInt_scale (c : Rat) {f : Rat → Rat} {a b I : Rat}
    (hf : RiemannInt f a b I) :
    RiemannInt (fun t => c * f t) a b (c * I) := by
  have heq : riemannSum (fun t => c * f t) a b = fun N => c * riemannSum f a b N := by
    funext N
    unfold riemannSum
    rw [← sumFirst_mul_left]
    apply sumFirst_congr
    intro k _; grind
  rw [RiemannInt, heq]
  exact seqTendsTo_mul (seqTendsTo_const c) hf

theorem riemannInt_sub {f g : Rat → Rat} {a b I₁ I₂ : Rat}
    (hf : RiemannInt f a b I₁) (hg : RiemannInt g a b I₂) :
    RiemannInt (fun t => f t - g t) a b (I₁ - I₂) := by
  have heq : riemannSum (fun t => f t - g t) a b =
      fun N => riemannSum f a b N - riemannSum g a b N := by
    funext N
    unfold riemannSum
    rw [← sumFirst_sub_fn]
    apply sumFirst_congr
    intro k _; grind
  rw [RiemannInt, heq]
  exact seqTendsTo_sub hf hg

-- Constructive Fundamental Theorem of Calculus & Conservation Engine:

/-- Uniform differentiability of `f` with derivative `f'` on `[a, b]`:
    a single scale `δ > 0` controls the difference-quotient error uniformly across
    every point `x ∈ [a, b]`. -/
def HasUniformDeriv (f f' : Rat → Rat) (a b : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x h : Rat, a ≤ x → x ≤ b → 0 < ratAbs h → ratAbs h < δ →
        ratAbs ((f (x + h) - f x) / h - f' x) < ε

theorem hasDerivAt_of_hasUniformDeriv {f f' : Rat → Rat} {a b x : Rat}
    (hd : HasUniformDeriv f f' a b) (hax : a ≤ x) (hxb : x ≤ b) :
    HasDerivAt f x (f' x) := by
  intro ε hε
  rcases hd ε hε with ⟨δ, hδ, hmod⟩
  refine ⟨δ, hδ, fun h hpos hlt => ?_⟩
  have hsub : h - 0 = h := by grind
  rw [hsub] at hpos hlt
  exact hmod x h hax hxb hpos hlt

/-- **CONSTRUCTIVE FUNDAMENTAL THEOREM OF CALCULUS — Directly from Telescoping!:**
    If `f` is uniformly differentiable with derivative `f'` on `[a, b]` (`a ≤ b`), then
    the Riemann integral of `f'` over `[a, b]` equals `f b - f a`! -/
theorem ftc_of_uniform_deriv {f f' : Rat → Rat} {a b : Rat}
    (hab : a ≤ b) (hderiv : HasUniformDeriv f f' a b) :
    RiemannInt f' a b (f b - f a) := by
  by_cases heq : a = b
  · subst heq
    have hz : f a - f a = 0 := by grind
    rw [hz]
    exact riemannInt_self f' a
  · have hL : (0 : Rat) < b - a := by grind
    intro ε hε
    let ε' : Rat := ε / (2 * (b - a))
    have hε' : (0 : Rat) < ε' := rat_div_pos hε (by grind)
    rcases hderiv ε' hε' with ⟨δ, hδ, hmod⟩
    rcases archimedean_inv (δ / (b - a)) (rat_div_pos hδ hL) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hn1_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
    have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N)
    have hNle : ((N + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    let dt : Rat := (b - a) / ((n + 1 : Nat) : Rat)
    have hdt_pos : (0 : Rat) < dt := rat_div_pos hL hn1_pos
    have hdt_ne : dt ≠ 0 := by grind
    have hinv_le := rat_inv_le_inv hN1_pos hNle
    have hinv_lt : (1 : Rat) / ((n + 1 : Nat) : Rat) < δ / (b - a) := by grind
    have hdt_lt : dt < δ := by
      have hm := Rat.mul_lt_mul_of_pos_left hinv_lt hL
      have h1 : (b - a) * ((1 : Rat) / ((n + 1 : Nat) : Rat)) = dt := by simp only [dt]; grind
      have h2 : (b - a) * (δ / (b - a)) = δ := by grind
      grind
    let x : Nat → Rat := fun k => a + (k : Rat) * dt
    have hx0 : x 0 = a := by simp only [x]; grind
    have hxn : x (n + 1) = b := by
      simp only [x, dt]
      have hne : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
      grind
    have htel : sumFirst (fun k => f (x (k + 1)) - f (x k)) (n + 1) = f b - f a := by
      rw [sumFirst_telescope_succ (fun k => f (x k)) n, hx0, hxn]
    have hdiff : riemannSum f' a b n - (f b - f a) =
        sumFirst (fun k => f' (x k) * dt - (f (x (k + 1)) - f (x k))) (n + 1) := by
      rw [← htel]
      unfold riemannSum
      rw [← sumFirst_sub_fn]
    rw [hdiff]
    have hterm_bd : ∀ k : Nat, k < n + 1 →
        ratAbs (f' (x k) * dt - (f (x (k + 1)) - f (x k))) ≤ ε' * dt := by
      intro k hk
      have hk_nn : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg (a := k)
      have hk_le : (k : Rat) ≤ ((n + 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      have hax : a ≤ x k := by
        simp only [x]
        have := Rat.mul_nonneg hk_nn (by grind : (0 : Rat) ≤ dt)
        grind
      have hxb : x k ≤ b := by
        simp only [x]
        have hmul := Rat.mul_le_mul_of_nonneg_right hk_le (by grind : (0 : Rat) ≤ dt)
        have hbn : ((n + 1 : Nat) : Rat) * dt = b - a := by
          simp only [dt]
          have hne_n : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
          grind
        grind
      have hdt_abs : ratAbs dt = dt := by unfold ratAbs; split <;> grind
      have hq := hmod (x k) dt hax hxb (by rw [hdt_abs]; exact hdt_pos)
        (by rw [hdt_abs]; exact hdt_lt)
      have hx_succ : x (k + 1) = x k + dt := by
        simp only [x]
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
          rw [Rat.natCast_add]; rfl
        rw [hcast]; grind
      have hrew : f' (x k) * dt - (f (x (k + 1)) - f (x k)) =
          -(((f (x k + dt) - f (x k)) / dt - f' (x k)) * dt) := by
        rw [hx_succ]; grind
      rw [hrew, ratAbs_neg, ratAbs_mul, hdt_abs]
      have hm := Rat.mul_lt_mul_of_pos_right hq hdt_pos
      grind
    have hsum_le := sumFirst_abs_le_sumFirst hterm_bd
    rw [sumFirst_const] at hsum_le
    have htotal : ((n + 1 : Nat) : Rat) * (ε' * dt) = ε / 2 := by
      clear hmod hterm_bd hsum_le htel hdiff hx0 hxn x
      have hne1 : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
      have hne2 : b - a ≠ 0 := by grind
      simp only [ε', dt]
      grind
    rw [htotal] at hsum_le
    exact (fun (u v : Rat) (h1 : u ≤ v / 2) (h2 : 0 < v) => by grind) _ ε hsum_le hε

/-- **ZERO-VELOCITY CONSERVATION ENGINE — 4-Line Corollary of FTC!:**
    If a trajectory has uniformly zero velocity on `[a, b]` (`a ≤ b`), then its end state
    equals its start state (`f b = f a`) identically! -/
theorem const_of_uniform_deriv_zero {f : Rat → Rat} {a b : Rat}
    (hab : a ≤ b) (hderiv : HasUniformDeriv f (fun _ => 0) a b) :
    f b = f a := by
  have h1 : RiemannInt (fun _ => 0) a b (f b - f a) := ftc_of_uniform_deriv hab hderiv
  have h2 : RiemannInt (fun _ => 0) a b 0 := riemannInt_zero a b
  have hsub : f b - f a = 0 := riemannInt_unique h1 h2
  grind


-- =====================================================================
-- 4. 3D MULTIVARIABLE POLYNOMIAL QUATERNION FIELDS & HAMILTON'S NABLA (`∇² = -Δ`)
-- =====================================================================

/-- A 3D monomial `coeff · x^a · y^b · z^c`. -/
structure Mono3 where
  a     : Nat
  b     : Nat
  c     : Nat
  coeff : Rat

/-- 3D multivariable scalar polynomial represented as a finite sum of monomials. -/
abbrev Poly3 := List Mono3

def evalMono3 (m : Mono3) (x y z : Rat) : Rat :=
  m.coeff * ratPow x m.a * ratPow y m.b * ratPow z m.c

def evalPoly3 : Poly3 → Rat → Rat → Rat → Rat
  | [],      _, _, _ => 0
  | m :: ms, x, y, z => evalMono3 m x y z + evalPoly3 ms x y z

def p3Zero : Poly3 := []
def p3Add (p q : Poly3) : Poly3 := p ++ q
def p3Neg (p : Poly3) : Poly3 := p.map (fun m => ⟨m.a, m.b, m.c, -m.coeff⟩)
def p3Sub (p q : Poly3) : Poly3 := p3Add p (p3Neg q)

theorem evalPoly3_zero (x y z : Rat) : evalPoly3 p3Zero x y z = 0 := rfl

theorem evalPoly3_add (p q : Poly3) (x y z : Rat) :
    evalPoly3 (p3Add p q) x y z = evalPoly3 p x y z + evalPoly3 q x y z := by
  induction p with
  | nil => simp only [p3Add, List.nil_append, evalPoly3]; grind
  | cons m ms ih =>
      simp only [p3Add, List.cons_append, evalPoly3] at ih ⊢
      rw [ih]; grind

theorem evalPoly3_neg (p : Poly3) (x y z : Rat) :
    evalPoly3 (p3Neg p) x y z = - evalPoly3 p x y z := by
  induction p with
  | nil => simp only [p3Neg, List.map_nil, evalPoly3]; grind
  | cons m ms ih =>
      simp only [p3Neg, List.map_cons, evalPoly3, evalMono3] at ih ⊢
      rw [ih]; grind

theorem evalPoly3_sub (p q : Poly3) (x y z : Rat) :
    evalPoly3 (p3Sub p q) x y z = evalPoly3 p x y z - evalPoly3 q x y z := by
  rw [p3Sub, evalPoly3_add, evalPoly3_neg]; grind

/-- Exact partial derivatives on 3D monomials and polynomials (`∂_x`, `∂_y`, `∂_z`). -/
def monoDx (m : Mono3) : Mono3 :=
  match m.a with
  | 0     => ⟨0, m.b, m.c, 0⟩
  | k + 1 => ⟨k, m.b, m.c, ((k + 1 : Nat) : Rat) * m.coeff⟩

def monoDy (m : Mono3) : Mono3 :=
  match m.b with
  | 0     => ⟨m.a, 0, m.c, 0⟩
  | k + 1 => ⟨m.a, k, m.c, ((k + 1 : Nat) : Rat) * m.coeff⟩

def monoDz (m : Mono3) : Mono3 :=
  match m.c with
  | 0     => ⟨m.a, m.b, 0, 0⟩
  | k + 1 => ⟨m.a, m.b, k, ((k + 1 : Nat) : Rat) * m.coeff⟩

def pDx (p : Poly3) : Poly3 := p.map monoDx
def pDy (p : Poly3) : Poly3 := p.map monoDy
def pDz (p : Poly3) : Poly3 := p.map monoDz

-- Certify `pDx`, `pDy`, `pDz` ARE the genuine Microscope partial derivatives (`HasDerivAt`)!

theorem evalMono3_hasDerivAt_x (m : Mono3) (x y z : Rat) :
    HasDerivAt (fun t => evalMono3 m t y z) x (evalMono3 (monoDx m) x y z) := by
  have hpow := hasDerivAt_pow m.a x
  have h1 := hasDerivAt_scale m.coeff hpow
  have h2 := hasDerivAt_mul h1 (hasDerivAt_const (ratPow y m.b * ratPow z m.c) x)
  have hfn : (fun t => m.coeff * ratPow t m.a * (ratPow y m.b * ratPow z m.c)) =
      fun t => evalMono3 m t y z := by
    funext t; simp only [evalMono3]; grind
  rw [hfn] at h2
  cases ha : m.a with
  | zero =>
      simp only [ha, monoDx, evalMono3] at h2 ⊢
      have hv : m.coeff * 0 * (ratPow y m.b * ratPow z m.c) +
          m.coeff * ratPow x 0 * 0 =
          0 * ratPow x 0 * ratPow y m.b * ratPow z m.c := by grind
      rwa [hv] at h2
  | succ k =>
      simp only [ha, monoDx, evalMono3] at h2 ⊢
      have hv : m.coeff * (((k + 1 : Nat) : Rat) * ratPow x k) * (ratPow y m.b * ratPow z m.c) +
          m.coeff * ratPow x (k + 1) * 0 =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow x k * ratPow y m.b * ratPow z m.c := by grind
      rwa [hv] at h2

theorem evalMono3_hasDerivAt_y (m : Mono3) (x y z : Rat) :
    HasDerivAt (fun t => evalMono3 m x t z) y (evalMono3 (monoDy m) x y z) := by
  have hpow := hasDerivAt_pow m.b y
  have h1 := hasDerivAt_scale (m.coeff * ratPow x m.a) hpow
  have h2 := hasDerivAt_mul h1 (hasDerivAt_const (ratPow z m.c) y)
  have hfn : (fun t => m.coeff * ratPow x m.a * ratPow t m.b * ratPow z m.c) =
      fun t => evalMono3 m x t z := rfl
  rw [hfn] at h2
  cases hb : m.b with
  | zero =>
      simp only [hb, monoDy, evalMono3] at h2 ⊢
      have hv : m.coeff * ratPow x m.a * 0 * ratPow z m.c +
          m.coeff * ratPow x m.a * ratPow y 0 * 0 =
          0 * ratPow x m.a * ratPow y 0 * ratPow z m.c := by grind
      rwa [hv] at h2
  | succ k =>
      simp only [hb, monoDy, evalMono3] at h2 ⊢
      have hv : m.coeff * ratPow x m.a * (((k + 1 : Nat) : Rat) * ratPow y k) * ratPow z m.c +
          m.coeff * ratPow x m.a * ratPow y (k + 1) * 0 =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow x m.a * ratPow y k * ratPow z m.c := by grind
      rwa [hv] at h2

theorem evalMono3_hasDerivAt_z (m : Mono3) (x y z : Rat) :
    HasDerivAt (fun t => evalMono3 m x y t) z (evalMono3 (monoDz m) x y z) := by
  have hpow := hasDerivAt_pow m.c z
  have h1 := hasDerivAt_scale (m.coeff * ratPow x m.a * ratPow y m.b) hpow
  cases hc : m.c with
  | zero =>
      simp only [hc, monoDz, evalMono3] at h1 ⊢
      have hv : m.coeff * ratPow x m.a * ratPow y m.b * 0 =
          0 * ratPow x m.a * ratPow y m.b * ratPow z 0 := by grind
      rwa [hv] at h1
  | succ k =>
      simp only [hc, monoDz, evalMono3] at h1 ⊢
      have hv : m.coeff * ratPow x m.a * ratPow y m.b * (((k + 1 : Nat) : Rat) * ratPow z k) =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow x m.a * ratPow y m.b * ratPow z k := by grind
      rwa [hv] at h1

theorem evalPoly3_hasDerivAt_x (p : Poly3) (x y z : Rat) :
    HasDerivAt (fun t => evalPoly3 p t y z) x (evalPoly3 (pDx p) x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 x
  | cons m ms ih =>
      simp only [pDx, List.map_cons, evalPoly3]
      exact hasDerivAt_add (evalMono3_hasDerivAt_x m x y z) ih

theorem evalPoly3_hasDerivAt_y (p : Poly3) (x y z : Rat) :
    HasDerivAt (fun t => evalPoly3 p x t z) y (evalPoly3 (pDy p) x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 y
  | cons m ms ih =>
      simp only [pDy, List.map_cons, evalPoly3]
      exact hasDerivAt_add (evalMono3_hasDerivAt_y m x y z) ih

theorem evalPoly3_hasDerivAt_z (p : Poly3) (x y z : Rat) :
    HasDerivAt (fun t => evalPoly3 p x y t) z (evalPoly3 (pDz p) x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 z
  | cons m ms ih =>
      simp only [pDz, List.map_cons, evalPoly3]
      exact hasDerivAt_add (evalMono3_hasDerivAt_z m x y z) ih

-- Linearity of partial derivatives:

theorem pDx_add (p q : Poly3) : pDx (p3Add p q) = p3Add (pDx p) (pDx q) :=
  List.map_append

theorem pDy_add (p q : Poly3) : pDy (p3Add p q) = p3Add (pDy p) (pDy q) :=
  List.map_append

theorem pDz_add (p q : Poly3) : pDz (p3Add p q) = p3Add (pDz p) (pDz q) :=
  List.map_append

theorem evalPoly3_pDx_neg (p : Poly3) (x y z : Rat) :
    evalPoly3 (pDx (p3Neg p)) x y z = - evalPoly3 (pDx p) x y z := by
  induction p with
  | nil => simp only [p3Neg, pDx, List.map_nil, evalPoly3]; grind
  | cons m ms ih =>
      rcases m with ⟨a, b, c, r⟩
      simp only [p3Neg, pDx, List.map_cons, evalPoly3] at ih ⊢
      rw [ih]
      cases a <;> simp only [monoDx, evalMono3] <;> grind

theorem evalPoly3_pDy_neg (p : Poly3) (x y z : Rat) :
    evalPoly3 (pDy (p3Neg p)) x y z = - evalPoly3 (pDy p) x y z := by
  induction p with
  | nil => simp only [p3Neg, pDy, List.map_nil, evalPoly3]; grind
  | cons m ms ih =>
      rcases m with ⟨a, b, c, r⟩
      simp only [p3Neg, pDy, List.map_cons, evalPoly3] at ih ⊢
      rw [ih]
      cases b <;> simp only [monoDy, evalMono3] <;> grind

theorem evalPoly3_pDz_neg (p : Poly3) (x y z : Rat) :
    evalPoly3 (pDz (p3Neg p)) x y z = - evalPoly3 (pDz p) x y z := by
  induction p with
  | nil => simp only [p3Neg, pDz, List.map_nil, evalPoly3]; grind
  | cons m ms ih =>
      rcases m with ⟨a, b, c, r⟩
      simp only [p3Neg, pDz, List.map_cons, evalPoly3] at ih ⊢
      rw [ih]
      cases c <;> simp only [monoDz, evalMono3] <;> grind

theorem evalPoly3_pDx_sub (p q : Poly3) (x y z : Rat) :
    evalPoly3 (pDx (p3Sub p q)) x y z =
      evalPoly3 (pDx p) x y z - evalPoly3 (pDx q) x y z := by
  rw [p3Sub, pDx_add, evalPoly3_add, evalPoly3_pDx_neg]; grind

theorem evalPoly3_pDy_sub (p q : Poly3) (x y z : Rat) :
    evalPoly3 (pDy (p3Sub p q)) x y z =
      evalPoly3 (pDy p) x y z - evalPoly3 (pDy q) x y z := by
  rw [p3Sub, pDy_add, evalPoly3_add, evalPoly3_pDy_neg]; grind

theorem evalPoly3_pDz_sub (p q : Poly3) (x y z : Rat) :
    evalPoly3 (pDz (p3Sub p q)) x y z =
      evalPoly3 (pDz p) x y z - evalPoly3 (pDz q) x y z := by
  rw [p3Sub, pDz_add, evalPoly3_add, evalPoly3_pDz_neg]; grind

-- Clairaut's Symmetry (`∂_x ∂_y = ∂_y ∂_x`, `∂_x ∂_z = ∂_z ∂_x`, `∂_y ∂_z = ∂_z ∂_y`):

theorem evalPoly3_clairaut_xy (p : Poly3) (x y z : Rat) :
    evalPoly3 (pDx (pDy p)) x y z = evalPoly3 (pDy (pDx p)) x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨a, b, c, r⟩
      simp only [pDx, pDy, List.map_cons, evalPoly3] at ih ⊢
      rw [ih]
      cases a <;> cases b <;> simp only [monoDx, monoDy, evalMono3] <;> grind

theorem evalPoly3_clairaut_xz (p : Poly3) (x y z : Rat) :
    evalPoly3 (pDx (pDz p)) x y z = evalPoly3 (pDz (pDx p)) x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨a, b, c, r⟩
      simp only [pDx, pDz, List.map_cons, evalPoly3] at ih ⊢
      rw [ih]
      cases a <;> cases c <;> simp only [monoDx, monoDz, evalMono3] <;> grind

theorem evalPoly3_clairaut_yz (p : Poly3) (x y z : Rat) :
    evalPoly3 (pDy (pDz p)) x y z = evalPoly3 (pDz (pDy p)) x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨a, b, c, r⟩
      simp only [pDy, pDz, List.map_cons, evalPoly3] at ih ⊢
      rw [ih]
      cases b <;> cases c <;> simp only [monoDy, monoDz, evalMono3] <;> grind

-- Quaternion-Valued 3D Polynomial Fields & Hamilton's Nabla Operator `∇`:

/-- A 3D polynomial quaternion field `F(x, y, z) = (fw, fx, fy, fz)`. -/
@[ext]
structure QField3 where
  fw : Poly3
  fx : Poly3
  fy : Poly3
  fz : Poly3

def evalQField3 (F : QField3) (x y z : Rat) : QuatQ :=
  ⟨evalPoly3 F.fw x y z, evalPoly3 F.fx x y z, evalPoly3 F.fy x y z, evalPoly3 F.fz x y z⟩

def qfDx (F : QField3) : QField3 := ⟨pDx F.fw, pDx F.fx, pDx F.fy, pDx F.fz⟩
def qfDy (F : QField3) : QField3 := ⟨pDy F.fw, pDy F.fx, pDy F.fy, pDy F.fz⟩
def qfDz (F : QField3) : QField3 := ⟨pDz F.fw, pDz F.fx, pDz F.fy, pDz F.fz⟩

/-- Embed a 3D scalar polynomial field `φ` into `QField3`. -/
def scalarField3 (φ : Poly3) : QField3 := ⟨φ, p3Zero, p3Zero, p3Zero⟩

/-- Classical 3D divergence `div F = ∂_x F_x + ∂_y F_y + ∂_z F_z`. -/
def div3 (F : QField3) : Poly3 :=
  p3Add (pDx F.fx) (p3Add (pDy F.fy) (pDz F.fz))

/-- Classical 3D curl `curl F = (0, ∂_y F_z - ∂_z F_y, ∂_z F_x - ∂_x F_z, ∂_x F_y - ∂_y F_x)`. -/
def curl3 (F : QField3) : QField3 :=
  ⟨p3Zero,
   p3Sub (pDy F.fz) (pDz F.fy),
   p3Sub (pDz F.fx) (pDx F.fz),
   p3Sub (pDx F.fy) (pDy F.fx)⟩

/-- Classical 3D gradient `grad φ = (0, ∂_x φ, ∂_y φ, ∂_z φ)`. -/
def grad3 (φ : Poly3) : QField3 :=
  ⟨p3Zero, pDx φ, pDy φ, pDz φ⟩

/-- 3D scalar Laplacian `Δ φ = ∂_xx φ + ∂_yy φ + ∂_zz φ`. -/
def laplacianScalar (φ : Poly3) : Poly3 :=
  p3Add (pDx (pDx φ)) (p3Add (pDy (pDy φ)) (pDz (pDz φ)))

/-- Componentwise 3D Laplacian `Δ F = (Δ F_w, Δ F_x, Δ F_y, Δ F_z)`. -/
def laplacian (F : QField3) : QField3 :=
  ⟨laplacianScalar F.fw, laplacianScalar F.fx, laplacianScalar F.fy, laplacianScalar F.fz⟩

/-- **Hamilton's 3D Quaternion Nabla Operator `∇ = i ∂_x + j ∂_y + k ∂_z`:**
    Acting on `F = (fw, fx, fy, fz)` yields `(-div F, grad fw + curl F)` in ONE operator! -/
def nabla (F : QField3) : QField3 :=
  ⟨p3Neg (div3 F),
   p3Add (pDx F.fw) (p3Sub (pDy F.fz) (pDz F.fy)),
   p3Add (pDy F.fw) (p3Sub (pDz F.fx) (pDx F.fz)),
   p3Add (pDz F.fw) (p3Sub (pDx F.fy) (pDy F.fx))⟩

/-- Pointwise certification that `nabla F` IS literally `i · ∂_x F + j · ∂_y F + k · ∂_z F`! -/
theorem evalQField3_nabla (F : QField3) (x y z : Rat) :
    evalQField3 (nabla F) x y z =
      qAdd (qMul qI (evalQField3 (qfDx F) x y z))
        (qAdd (qMul qJ (evalQField3 (qfDy F) x y z))
              (qMul qK (evalQField3 (qfDz F) x y z))) := by
  ext <;>
    simp only [evalQField3, nabla, div3, qfDx, qfDy, qfDz,
               evalPoly3_neg, evalPoly3_add, evalPoly3_sub,
               qAdd, qMul, qI, qJ, qK] <;>
    grind

/-- **Hamilton's `∇` Unifies `grad`, `div`, and `curl` into ONE Operator!:** -/
theorem nabla_scalar_eq_grad (φ : Poly3) (x y z : Rat) :
    evalQField3 (nabla (scalarField3 φ)) x y z = evalQField3 (grad3 φ) x y z := by
  ext <;>
    simp only [evalQField3, nabla, scalarField3, grad3, div3, p3Zero, pDx, pDy, pDz,
               List.map_nil, evalPoly3_neg, evalPoly3_add, evalPoly3_sub, evalPoly3] <;>
    grind

theorem nabla_pureVec_eq_neg_div_add_curl {F : QField3} (hF : F.fw = p3Zero) (x y z : Rat) :
    (evalQField3 (nabla F) x y z).w = - evalPoly3 (div3 F) x y z ∧
    qIm (evalQField3 (nabla F) x y z) = evalQField3 (curl3 F) x y z := by
  refine ⟨?_, ?_⟩
  · simp only [evalQField3, nabla, evalPoly3_neg]
  · ext <;>
      simp only [qIm, evalQField3, nabla, curl3, hF, p3Zero, pDx, pDy, pDz,
                 List.map_nil, evalPoly3_add, evalPoly3] <;>
      grind

/-- **HAMILTON'S CROWN JEWEL IDENTITY — `∇² = -Δ`!:**
    For EVERY 3D polynomial quaternion field `F` and EVERY point `(x, y, z)`:
    `∇(∇ F)(x, y, z) = - Δ F(x, y, z)`!
    All cross-partials cancel by Clairaut's symmetry, while `i² = j² = k² = -1` produces `-Δ`. -/
theorem nabla_sq_eq_neg_laplacian (F : QField3) (x y z : Rat) :
    evalQField3 (nabla (nabla F)) x y z = qNeg (evalQField3 (laplacian F) x y z) := by
  have cxy_w := evalPoly3_clairaut_xy F.fw x y z
  have cxz_w := evalPoly3_clairaut_xz F.fw x y z
  have cyz_w := evalPoly3_clairaut_yz F.fw x y z
  have cxy_x := evalPoly3_clairaut_xy F.fx x y z
  have cxz_x := evalPoly3_clairaut_xz F.fx x y z
  have cyz_x := evalPoly3_clairaut_yz F.fx x y z
  have cxy_y := evalPoly3_clairaut_xy F.fy x y z
  have cxz_y := evalPoly3_clairaut_xz F.fy x y z
  have cyz_y := evalPoly3_clairaut_yz F.fy x y z
  have cxy_z := evalPoly3_clairaut_xy F.fz x y z
  have cxz_z := evalPoly3_clairaut_xz F.fz x y z
  have cyz_z := evalPoly3_clairaut_yz F.fz x y z
  ext
  · simp only [evalQField3, nabla, div3, laplacian, laplacianScalar, qNeg,
               pDx_add, pDy_add, pDz_add,
               evalPoly3_neg, evalPoly3_add, evalPoly3_sub,
               evalPoly3_pDx_sub, evalPoly3_pDy_sub, evalPoly3_pDz_sub]
    grind
  · simp only [evalQField3, nabla, div3, laplacian, laplacianScalar, qNeg,
               pDx_add, pDy_add, pDz_add,
               evalPoly3_neg, evalPoly3_add, evalPoly3_sub,
               evalPoly3_pDx_neg, evalPoly3_pDy_sub, evalPoly3_pDz_sub]
    grind
  · simp only [evalQField3, nabla, div3, laplacian, laplacianScalar, qNeg,
               pDx_add, pDy_add, pDz_add,
               evalPoly3_neg, evalPoly3_add, evalPoly3_sub,
               evalPoly3_pDy_neg, evalPoly3_pDz_sub, evalPoly3_pDx_sub]
    grind
  · simp only [evalQField3, nabla, div3, laplacian, laplacianScalar, qNeg,
               pDx_add, pDy_add, pDz_add,
               evalPoly3_neg, evalPoly3_add, evalPoly3_sub,
               evalPoly3_pDz_neg, evalPoly3_pDx_sub, evalPoly3_pDy_sub]
    grind

/-- **`div (curl F) = 0` — Direct 3-Line Corollary of `∇² = -Δ`!:**
    For EVERY 3D polynomial vector field `F`, the scalar part of `∇²(0, F_x, F_y, F_z)`
    equals `- div (curl F)` on the LHS and `- Δ(0) = 0` on the RHS! -/
theorem div_curl_zero (F : QField3) (x y z : Rat) :
    evalPoly3 (div3 (curl3 F)) x y z = 0 := by
  let Fv : QField3 := ⟨p3Zero, F.fx, F.fy, F.fz⟩
  have hsq := congrArg QuatQ.w (nabla_sq_eq_neg_laplacian Fv x y z)
  have hrhs : (qNeg (evalQField3 (laplacian Fv) x y z)).w = 0 := by
    simp only [qNeg, evalQField3, laplacian, laplacianScalar, Fv, p3Zero,
               pDx, pDy, pDz, List.map_nil, evalPoly3_add, evalPoly3]; grind
  have hlhs : (evalQField3 (nabla (nabla Fv)) x y z).w = - evalPoly3 (div3 (curl3 F)) x y z := by
    simp only [evalQField3, nabla, div3, curl3, Fv,
               pDx_add, pDy_add, pDz_add, evalPoly3_neg, evalPoly3_add]
    simp only [p3Zero, pDx, pDy, pDz, List.map_nil, evalPoly3]
    grind
  rw [hlhs, hrhs] at hsq
  grind

/-- **`curl (grad φ) = 0` — Direct 3-Line Corollary of `∇² = -Δ`!:**
    For EVERY 3D polynomial scalar field `φ`, the pure-vector part of `∇²(φ, 0, 0, 0)`
    equals `curl (grad φ)` on the LHS and `qIm (-Δ φ, 0, 0, 0) = 0` on the RHS! -/
theorem curl_grad_zero (φ : Poly3) (x y z : Rat) :
    evalQField3 (curl3 (grad3 φ)) x y z = qZero := by
  have hsq := congrArg qIm (nabla_sq_eq_neg_laplacian (scalarField3 φ) x y z)
  have hrhs : qIm (qNeg (evalQField3 (laplacian (scalarField3 φ)) x y z)) = qZero := by
    ext <;>
      simp only [qIm, qNeg, evalQField3, laplacian, laplacianScalar, scalarField3,
                 p3Zero, pDx, pDy, pDz, List.map_nil, evalPoly3_add, evalPoly3, qZero] <;>
      grind
  have hlhs : qIm (evalQField3 (nabla (nabla (scalarField3 φ))) x y z) =
      evalQField3 (curl3 (grad3 φ)) x y z := by
    ext
    · rfl
    · simp only [qIm, evalQField3, nabla, curl3, grad3, scalarField3, div3,
                 pDx_add, pDy_add, pDz_add, evalPoly3_add, evalPoly3_sub,
                 evalPoly3_pDx_neg, evalPoly3_pDy_sub, evalPoly3_pDz_sub]
      simp only [p3Zero, pDx, pDy, pDz, List.map_nil, evalPoly3]
      grind
    · simp only [qIm, evalQField3, nabla, curl3, grad3, scalarField3, div3,
                 pDx_add, pDy_add, pDz_add, evalPoly3_add, evalPoly3_sub,
                 evalPoly3_pDy_neg, evalPoly3_pDz_sub, evalPoly3_pDx_sub]
      simp only [p3Zero, pDx, pDy, pDz, List.map_nil, evalPoly3]
      grind
    · simp only [qIm, evalQField3, nabla, curl3, grad3, scalarField3, div3,
                 pDx_add, pDy_add, pDz_add, evalPoly3_add, evalPoly3_sub,
                 evalPoly3_pDz_neg, evalPoly3_pDx_sub, evalPoly3_pDy_sub]
      simp only [p3Zero, pDx, pDy, pDz, List.map_nil, evalPoly3]
      grind
  rw [hlhs, hrhs] at hsq
  exact hsq

/-- **`div (grad φ) = Δ φ` — Direct 3-Line Corollary of `∇² = -Δ`!:** -/
theorem laplacian_scalar_eq_div_grad (φ : Poly3) (x y z : Rat) :
    evalPoly3 (div3 (grad3 φ)) x y z = evalPoly3 (laplacianScalar φ) x y z := by
  have hsq := congrArg QuatQ.w (nabla_sq_eq_neg_laplacian (scalarField3 φ) x y z)
  have hlhs : (evalQField3 (nabla (nabla (scalarField3 φ))) x y z).w =
      - evalPoly3 (div3 (grad3 φ)) x y z := by
    simp only [evalQField3, nabla, div3, grad3, scalarField3,
               pDx_add, pDy_add, pDz_add, evalPoly3_neg, evalPoly3_add,
               evalPoly3_pDx_sub, evalPoly3_pDy_sub, evalPoly3_pDz_sub]
    simp only [p3Zero, pDx, pDy, pDz, List.map_nil, evalPoly3]
    grind
  have hrhs : (qNeg (evalQField3 (laplacian (scalarField3 φ)) x y z)).w =
      - evalPoly3 (laplacianScalar φ) x y z := rfl
  rw [hlhs, hrhs] at hsq
  grind



-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms qSumFirst_swap
#print axioms qSumFirst_antisymm_zero
#print axioms sumFirst_nonneg_eq_zero_iff
#print axioms qExp_real
#print axioms dExp_eps_step
#print axioms seqTendsTo_iff_cauchyEq
#print axioms seqTendsTo_unique
#print axioms seqTendsTo_isCauchy
#print axioms seqTendsTo_const
#print axioms seqTendsTo_add
#print axioms seqTendsTo_neg
#print axioms seqTendsTo_sub
#print axioms seqTendsTo_mul
#print axioms limAt_unique
#print axioms limAt_const
#print axioms limAt_id
#print axioms limAt_add
#print axioms limAt_mul
#print axioms hasDerivAt_unique
#print axioms hasDerivAt_const
#print axioms hasDerivAt_id
#print axioms hasDerivAt_add
#print axioms hasDerivAt_mul
#print axioms hasDerivAt_pow
#print axioms hasDerivAt_scale
#print axioms dual_poly_eq_derivPoly
#print axioms limit_poly_eq_derivPoly
#print axioms dual_eq_limit_deriv_poly
#print axioms evalPoly_iterDerivPoly_cons
#print axioms prefixSum_reverse
#print axioms sumFirst_telescope
#print axioms sumFirst_telescope_succ
#print axioms riemannInt_unique
#print axioms riemannInt_const
#print axioms riemannInt_zero
#print axioms riemannInt_self
#print axioms riemannInt_add
#print axioms riemannInt_scale
#print axioms riemannInt_sub
#print axioms ftc_of_uniform_deriv
#print axioms const_of_uniform_deriv_zero
#print axioms evalPoly3_hasDerivAt_x
#print axioms evalPoly3_hasDerivAt_y
#print axioms evalPoly3_hasDerivAt_z
#print axioms evalPoly3_clairaut_xy
#print axioms evalPoly3_clairaut_xz
#print axioms evalPoly3_clairaut_yz
#print axioms evalQField3_nabla
#print axioms nabla_scalar_eq_grad
#print axioms nabla_pureVec_eq_neg_div_add_curl
#print axioms nabla_sq_eq_neg_laplacian
#print axioms div_curl_zero
#print axioms curl_grad_zero
#print axioms laplacian_scalar_eq_div_grad

end Kernel.Analysis
