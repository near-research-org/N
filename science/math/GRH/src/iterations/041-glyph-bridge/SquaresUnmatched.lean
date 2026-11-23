import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Inside every word's divisors, the directions pair off, except for squares,
the see-through words. Summing direction over the divisors of `n` gives 1 when
`n` is a square and 0 otherwise. -/

open ArithmeticFunction

theorem sum_range_neg_one_pow (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (Even.add_one h)
      simp [h, this, pow_succ, Even.neg_one_pow h]
    · have : Even (k + 1) := Odd.add_one h
      have hk : ¬ Even k := Nat.not_even_iff_odd.mpr h
      simp [hk, this, pow_succ, Odd.neg_one_pow h]

theorem directions_pair_off (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  have hmul : (liouville * (zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  have hpk : ∀ p k : ℕ, p.Prime →
      (liouville * (zeta : ArithmeticFunction ℤ)) (p ^ k) = if Even k then 1 else 0 := by
    intro p k hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have : ∀ j ∈ Finset.range (k + 1), liouville (p ^ j) = (-1 : ℤ) ^ j := by
      intro j _
      rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    rw [Finset.sum_congr rfl this, sum_range_neg_one_pow]
  rw [← coe_mul_zeta_apply, IsMultiplicative.multiplicative_factorization _ hmul hn, Finsupp.prod]
  rw [Finset.prod_congr rfl (fun p hp => hpk p _ (Nat.prime_of_mem_primeFactors
        (by simpa using hp)))]
  by_cases hsq : IsSquare n
  · rw [if_pos hsq]
    apply Finset.prod_eq_one
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    rw [if_pos ((Nat.isSquare_iff_even_factorization).mp hsq p hpp)]
  · rw [if_neg hsq]
    obtain ⟨p, hpp, hodd⟩ : ∃ p, p.Prime ∧ ¬ Even (n.factorization p) := by
      by_contra h
      push_neg at h
      exact hsq ((Nat.isSquare_iff_even_factorization).mpr h)
    apply Finset.prod_eq_zero (i := p)
    · rw [Finsupp.mem_support_iff]
      intro h0
      rw [h0] at hodd
      exact hodd (by decide)
    · rw [if_neg hodd]

/-- Summed up to N: the folded walk counts exactly the squares up to N. -/
theorem folded_walk_counts_squares (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, liouville d =
      ((Finset.Icc 1 N).filter IsSquare).card := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by simp at hn; omega
  rw [directions_pair_off n hn0]
  split_ifs <;> simp

theorem card_squares_le (N : ℕ) :
    ((Finset.Icc 1 N).filter IsSquare).card = Nat.sqrt N := by
  have h : (Finset.Icc 1 N).filter IsSquare = (Finset.Icc 1 (Nat.sqrt N)).image (fun k => k * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨r, rfl⟩⟩
      refine ⟨r, ⟨?_, Nat.le_sqrt.mpr h2⟩, rfl⟩
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; omega
      · omega
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity), Nat.le_sqrt.mp hk2⟩, ⟨k, rfl⟩⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => Nat.mul_self_inj.mp hab), Nat.card_Icc]
  omega

/-- The folded walk up to N is exactly ⌊√N⌋: only the see-through words go unmatched. -/
theorem folded_walk_eq_sqrt (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, liouville d = Nat.sqrt N := by
  rw [folded_walk_counts_squares, card_squares_le]

#print axioms folded_walk_eq_sqrt
#print axioms directions_pair_off
#print axioms folded_walk_counts_squares
