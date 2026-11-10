import Stacking

/-! **N's first exact positivity on pairs: the fold, as an average of ring configurations.**

For a finite set of words, put one ring per glyph and turn each ring to 0 or a half-turn
(a configuration ε). The configuration gives each word the sign χ_ε(m) = Π_p ε_p^(v_p m).
Averaging over all configurations,

  avg_ε χ_ε(m) χ_ε(n) = [m·n is see-through] = fold(m·n),

so every quadratic form on the fold kernel is an average of squares:

  Σ_{m,n} a_m a_n fold(m·n) = avg_ε (Σ_m a_m χ_ε(m))² ≥ 0.

This is Bochner's theorem for the see-through subgroup of the glyph-ratio group, the
trivial case of the positivity Weil's criterion asks for. -/

open ArithmeticFunction Finset

namespace N.Hodge

/-- The sign of a word under a half-turn configuration of the rings on glyph set P. -/
noncomputable def chi (P : Finset ℕ) (ε : P → Bool) (m : ℕ) : ℝ :=
  ∏ p : P, (if ε p then (-1 : ℝ) else 1) ^ (m.factorization p)

theorem sum_bool_pow (e : ℕ) :
    ∑ b : Bool, (if b then (-1 : ℝ) else 1) ^ e = if Even e then 2 else 0 := by
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd e with h | h
  · simp [h, Even.neg_one_pow h]; norm_num
  · simp [Nat.not_even_iff_odd.mpr h, Odd.neg_one_pow h]

/-- Averaging the product of two signs over all configurations detects see-through products. -/
theorem sum_chi_mul (P : Finset ℕ) (m n : ℕ) :
    ∑ ε : P → Bool, chi P ε m * chi P ε n =
      ∏ p : P, (if Even (m.factorization p + n.factorization p) then (2 : ℝ) else 0) := by
  simp only [chi, ← Finset.prod_mul_distrib, ← pow_add]
  rw [← Fintype.prod_sum (fun (p : P) (b : Bool) => (if b then (-1 : ℝ) else 1) ^
    (m.factorization p + n.factorization p))]
  exact Finset.prod_congr rfl fun p _ => sum_bool_pow _

theorem prod_indicator (P : Finset ℕ) (e : P → ℕ) :
    (∏ p : P, (if Even (e p) then (2 : ℝ) else 0)) =
      if ∀ p, Even (e p) then (2 : ℝ) ^ Fintype.card P else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl fun p _ => if_pos (h p)]; simp
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

/-- On words built from the glyphs in P, "all exponents of m·n even" is "m·n see-through". -/
theorem even_all_iff_square (P : Finset ℕ) (hPp : ∀ p ∈ P, p.Prime) (m n : ℕ) (hm : m ≠ 0)
    (hn : n ≠ 0) (hP : ∀ p, p.Prime → p ∣ m * n → p ∈ P) :
    (∀ p : P, Even (m.factorization p + n.factorization p)) ↔ IsSquare (m * n) := by
  rw [Nat.isSquare_iff_even_factorization (n := m * n)]
  constructor
  · intro h p hp
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    by_cases hdiv : p ∣ m * n
    · exact h ⟨p, hP p hp hdiv⟩
    · have h0 : (m * n).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdiv
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at h0
      rw [h0]; exact ⟨0, rfl⟩
  · intro h p
    have := h p (hPp p p.2)
    rwa [Nat.factorization_mul hm hn, Finsupp.add_apply] at this

/-- **The fold kernel is positive: Σ a_m a_n fold(mn) is an average of squares over the
half-turn configurations of the glyph rings.** -/
theorem fold_pairing_nonneg (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0) (a : ℕ → ℝ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, a m * a n * ∑ d ∈ (m * n).divisors, (liouville d : ℝ) := by
  set P : Finset ℕ := S.biUnion (fun m => m.primeFactors)
  have hPp : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hm
  -- fold(mn) = avg over configurations of χ(m)χ(n)
  have key : ∀ m ∈ S, ∀ n ∈ S, ∑ d ∈ (m * n).divisors, (liouville d : ℝ) =
      (2 : ℝ)⁻¹ ^ Fintype.card P * ∑ ε : P → Bool, chi P ε m * chi P ε n := by
    intro m hm n hn
    have hm0 := hS m hm; have hn0 := hS n hn
    have hfold := directions_pair_off (m * n) (mul_ne_zero hm0 hn0)
    have hcast : ∑ d ∈ (m * n).divisors, (liouville d : ℝ) =
        ((∑ d ∈ (m * n).divisors, liouville d : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, hfold, sum_chi_mul, prod_indicator]
    have hP : ∀ p, p.Prime → p ∣ m * n → p ∈ P := by
      intro p hp hdiv
      rcases (Nat.Prime.dvd_mul hp).mp hdiv with h | h
      · exact Finset.mem_biUnion.mpr ⟨m, hm, Nat.mem_primeFactors.mpr ⟨hp, h, hm0⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨n, hn, Nat.mem_primeFactors.mpr ⟨hp, h, hn0⟩⟩
    have hiff := even_all_iff_square P hPp m n hm0 hn0 hP
    by_cases hsq : IsSquare (m * n)
    · rw [if_pos hsq, if_pos (hiff.mpr hsq)]; push_cast
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    · rw [if_neg hsq, if_neg (fun h => hsq (hiff.mp h))]; simp
  calc (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ Fintype.card P * ∑ ε : P → Bool, (∑ m ∈ S, a m * chi P ε m) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ m ∈ S, ∑ n ∈ S, a m * a n * ∑ d ∈ (m * n).divisors, (liouville d : ℝ) := by
        rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => by rw [key m hm n hn]]
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        refine Finset.sum_congr rfl fun ε _ => ?_
        ring

#print axioms fold_pairing_nonneg

end N.Hodge
