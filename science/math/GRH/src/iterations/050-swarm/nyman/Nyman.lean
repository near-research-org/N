import SquaresUnmatched
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! # The Nyman–Beurling door: exact floor identities

`⌊n/k⌋` is where composition (`k`) meets the chain (cutoff `n`).  A combination
`∑ a k ⌊n/k⌋` of these cutoffs is the walk of the *fold* `a * 1`
(`floor_comp_eq_fold_walk`).  So:

* Möbius coefficients turn the cutoffs into the indicator of the chain:
  `∑_{k ≤ N} μ k ⌊n/k⌋ = 1` for `1 ≤ n ≤ N` (`moebius_floor_eq_one`);
* they are the only coefficients that do (`floor_comp_one_forces_moebius`);
* Liouville coefficients give the square scale instead: `∑_{k ≤ N} λ k ⌊n/k⌋ = ⌊√n⌋`
  (`liouville_floor_eq_sqrt`, from the fold of 041);
* in fractional parts (the Nyman–Beurling functions), the sharp Möbius combination
  misses the indicator by exactly `m_N / x` on `(1/(N+1), ∞)`, where
  `m_N = ∑_{k ≤ N} μ k / k` (`moebius_fract`, `sharp_moebius_error`).
-/

open ArithmeticFunction Finset

/-- A combination of chain cutoffs is the walk of the fold of its coefficients. -/
theorem floor_comp_eq_fold_walk (a : ℕ → ℤ) {N n : ℕ} (h : n ≤ N) :
    ∑ k ∈ Icc 1 N, a k * ((n / k : ℕ) : ℤ) = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, a d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega)]
    have hdiv : ∀ k ∈ Icc 1 N, a k * (((n + 1) / k : ℕ) : ℤ)
        = a k * ((n / k : ℕ) : ℤ) + if k ∣ n + 1 then a k else 0 := by
      intro k _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hdiv, Finset.sum_add_distrib, ← Finset.sum_filter]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hk⟩; exact ⟨hk, by omega⟩
    · rintro ⟨hk, _⟩
      have := Nat.le_of_dvd (by omega) hk
      have := Nat.pos_of_dvd_of_pos hk (by omega)
      exact ⟨⟨by omega, by omega⟩, hk⟩

theorem sum_divisors_moebius (m : ℕ) :
    ∑ d ∈ m.divisors, moebius d = if m = 1 then 1 else 0 := by
  have := congrArg (fun f => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

/-- Möbius compositions of the cutoffs give the chain's indicator, exactly. -/
theorem moebius_floor_eq_one {N n : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) :
    ∑ k ∈ Icc 1 N, moebius k * ((n / k : ℕ) : ℤ) = 1 := by
  rw [floor_comp_eq_fold_walk _ h]
  simp_rw [sum_divisors_moebius]
  rw [Finset.sum_ite_eq']
  simp [h1]

/-- ... and below the first cutoff they vanish. -/
theorem floor_comp_zero (a : ℕ → ℤ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, a k * ((0 / k : ℕ) : ℤ) = 0 := by simp

/-- The fold walk of `a` determines `a` below the cutoff: the walk is `1` on the
chain `1..N` only when `a = μ` there. -/
theorem floor_comp_one_forces_moebius (a : ℕ → ℤ) (N : ℕ)
    (h : ∀ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N, a k * ((n / k : ℕ) : ℤ) = 1) :
    ∀ k ∈ Icc 1 N, a k = moebius k := by
  -- the fold of `a` is the blank on 1..N
  have hfold : ∀ n > 0, n ∈ {n : ℕ | n ≠ 0 ∧ n ≤ N} →
      ∑ d ∈ n.divisors, a d = if n = 1 then 1 else 0 := by
    intro n hn hnN
    simp only [Set.mem_setOf_eq] at hnN
    have hnN := hnN.2
    have hn' := h n (by simp; omega)
    rw [floor_comp_eq_fold_walk a hnN] at hn'
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)] at hn'
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp at hn' ⊢; simpa using hn'
    · have hprev := h j (by simp; omega)
      rw [floor_comp_eq_fold_walk a (by omega)] at hprev
      rw [hprev] at hn'
      rw [if_neg (by omega)]; omega
  have hmu : ∀ n > 0, n ∈ {n : ℕ | n ≠ 0 ∧ n ≤ N} →
      ∑ d ∈ n.divisors, moebius d = if n = 1 then (1 : ℤ) else 0 :=
    fun n _ _ => sum_divisors_moebius n
  have hs : ∀ m n : ℕ, m ∣ n → n ∈ {n : ℕ | n ≠ 0 ∧ n ≤ N} → m ∈ {n : ℕ | n ≠ 0 ∧ n ≤ N} := by
    intro m n hmn hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    have h0 : 0 < n := Nat.pos_of_ne_zero hn.1
    exact ⟨(Nat.pos_of_dvd_of_pos hmn h0).ne', le_trans (Nat.le_of_dvd h0 hmn) hn.2⟩
  have ha := (sum_eq_iff_sum_smul_moebius_eq_on _ hs).mp hfold
  have hm := (sum_eq_iff_sum_smul_moebius_eq_on _ hs).mp hmu
  intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [← ha k (by omega) (by simp only [Set.mem_setOf_eq]; omega),
    ← hm k (by omega) (by simp only [Set.mem_setOf_eq]; omega)]

/-- Liouville compositions of the cutoffs give the square scale (the fold, 041). -/
theorem liouville_floor_eq_sqrt {N n : ℕ} (h : n ≤ N) :
    ∑ k ∈ Icc 1 N, liouville k * ((n / k : ℕ) : ℤ) = Nat.sqrt n := by
  rw [floor_comp_eq_fold_walk _ h, folded_walk_eq_sqrt]

/-- Real cutoffs: `∑_{k ≤ N} μ k ⌊y/k⌋ = [1 ≤ y]` for `0 ≤ y < N + 1`. -/
theorem moebius_floor_real (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < N + 1) :
    ∑ k ∈ Icc 1 N, (moebius k : ℝ) * (⌊y / k⌋₊ : ℝ) = if 1 ≤ y then 1 else 0 := by
  have hnN : ⌊y⌋₊ ≤ N := by
    have := Nat.floor_lt hy0 |>.mpr (by exact_mod_cast (show y < ((N + 1 : ℕ) : ℝ) by push_cast; exact hy))
    omega
  have key : ∑ k ∈ Icc 1 N, (moebius k : ℝ) * (⌊y / k⌋₊ : ℝ)
      = ((∑ k ∈ Icc 1 N, moebius k * ((⌊y⌋₊ / k : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, Int.cast_natCast, Nat.floor_div_natCast]
  rw [key]
  by_cases h1 : 1 ≤ y
  · rw [if_pos h1, moebius_floor_eq_one (Nat.le_floor (by exact_mod_cast h1)) hnN]; simp
  · rw [if_neg h1]
    have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [this]; simp

/-- Fractional parts: `∑_{k ≤ N} μ k {y/k} = y · m_N − [1 ≤ y]` for `0 ≤ y < N + 1`. -/
theorem moebius_fract (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < N + 1) :
    ∑ k ∈ Icc 1 N, (moebius k : ℝ) * Int.fract (y / k)
      = y * ∑ k ∈ Icc 1 N, (moebius k : ℝ) / k - if 1 ≤ y then 1 else 0 := by
  rw [← moebius_floor_real N hy0 hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 ≤ y / k := div_nonneg hy0 (Nat.cast_nonneg k)
  rw [← Int.self_sub_floor, ← natCast_floor_eq_intCast_floor hk]
  ring

/-- The sharp Möbius approximant `f_N(x) = −∑_{k ≤ N} μ k {1/(kx)}` misses the
indicator of `(0,1]` by exactly `m_N / x` for every `x > 1/(N+1)`. -/
theorem sharp_moebius_error (N : ℕ) {x : ℝ} (hx : 1 / (N + 1) < x) :
    (if x ≤ 1 then (1 : ℝ) else 0) + ∑ k ∈ Icc 1 N, (moebius k : ℝ) * Int.fract (1 / (k * x))
      = (∑ k ∈ Icc 1 N, (moebius k : ℝ) / k) / x := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have hy : 1 / x < N + 1 := by
    rw [div_lt_iff₀ hx0]; rw [div_lt_iff₀ hN] at hx; linarith
  have h := moebius_fract N (y := 1 / x) (by positivity) hy
  have e1 : ∀ k : ℕ, 1 / x / (k : ℝ) = 1 / (k * x) := fun k => by
    rw [div_div, mul_comm]
  simp_rw [e1] at h
  rw [h]
  have e2 : (1 ≤ 1 / x) ↔ x ≤ 1 := by rw [le_div_iff₀ hx0]; simp
  by_cases hx1 : x ≤ 1
  · rw [if_pos hx1, if_pos (e2.mpr hx1)]; field_simp; ring
  · rw [if_neg hx1, if_neg (fun h' => hx1 (e2.mp h'))]; field_simp; ring

#print axioms floor_comp_eq_fold_walk
#print axioms moebius_floor_eq_one
#print axioms floor_comp_one_forces_moebius
#print axioms liouville_floor_eq_sqrt
#print axioms moebius_floor_real
#print axioms moebius_fract
#print axioms sharp_moebius_error

/-! ## General coefficients, any cutoff: drift minus the truncated fold walk -/

/-- For any coefficients and any `n` (also beyond the cutoff), a combination of
chain cutoffs is the walk of the fold truncated at `N`. -/
theorem floor_comp_eq_trunc_fold_walk {R : Type*} [CommRing R] (a : ℕ → R) (N n : ℕ) :
    ∑ k ∈ Icc 1 N, a k * ((n / k : ℕ) : R)
      = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors.filter (· ≤ N), a d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hdiv : ∀ k ∈ Icc 1 N, a k * (((n + 1) / k : ℕ) : R)
        = a k * ((n / k : ℕ) : R) + if k ∣ n + 1 then a k else 0 := by
      intro k _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hdiv, Finset.sum_add_distrib, ← Finset.sum_filter]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hkN⟩, hk⟩; exact ⟨⟨hk, by omega⟩, hkN⟩
    · rintro ⟨⟨hk, _⟩, hkN⟩
      have := Nat.pos_of_dvd_of_pos hk (by omega)
      exact ⟨⟨by omega, hkN⟩, hk⟩

/-- The Nyman–Beurling combination, exactly: for `y ≥ 0` and any real coefficients,
`∑_{k ≤ N} a k {y/k} = y · ∑ a k / k − W(⌊y⌋)`, where `W` is the walk of the fold of
`a` truncated at `N`.  (Drift minus fold walk.) -/
theorem fract_comp_eq_drift_sub_fold (N : ℕ) (a : ℕ → ℝ) {y : ℝ} (hy0 : 0 ≤ y) :
    ∑ k ∈ Icc 1 N, a k * Int.fract (y / k)
      = y * ∑ k ∈ Icc 1 N, a k / k
        - ∑ m ∈ Icc 1 ⌊y⌋₊, ∑ d ∈ m.divisors.filter (· ≤ N), a d := by
  rw [← floor_comp_eq_trunc_fold_walk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 ≤ y / k := div_nonneg hy0 (Nat.cast_nonneg k)
  rw [← Int.self_sub_floor, ← natCast_floor_eq_intCast_floor hk, Nat.floor_div_natCast]
  ring

#print axioms floor_comp_eq_trunc_fold_walk
#print axioms fract_comp_eq_drift_sub_fold
