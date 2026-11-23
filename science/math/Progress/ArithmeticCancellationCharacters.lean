import ArithmeticTwistedLedger

/-!
Character averaging supplies exact cancellation for the actual FTN sequence,
without an independence hypothesis. It leaves precisely the pairs in the same
invertible residue class. Before the first residue collision, total signed
correlation across characters is zero. This average statement is not a bound
on every individual character at arbitrarily large reaches.
-/
namespace Benchmarks.Twisted
open Finset
variable {q : ℕ} [NeZero q]

theorem character_pair_kernel (a b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b) =
      if a = b ∧ IsUnit a then (q.totient : ℂ) else 0 := by
  classical
  by_cases ha : IsUnit a
  · have hinv : ∀ χ : DirichletCharacter ℂ q, star (χ a) = χ a⁻¹ := by
      intro χ
      obtain ⟨u, rfl⟩ := ha
      rw [MulChar.star_apply', MulChar.inv_apply]
      simp
    simp_rw [hinv]
    simpa [ha] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
  · simp [MulChar.map_nonunit _ ha, ha]

theorem coefficient_pair_average (j k : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      (star (coefficient χ j) * coefficient χ k).re) =
      if (j : ZMod q) = (k : ZMod q) ∧ IsUnit (j : ZMod q) then
        (q.totient : ℝ) * (ArithmeticFunction.moebius j : ℤ) *
          (ArithmeticFunction.moebius k : ℤ) else 0 := by
  classical
  have hc : (∑ χ : DirichletCharacter ℂ q,
      star (coefficient χ j) * coefficient χ k) =
      (∑ χ : DirichletCharacter ℂ q, star (χ (j : ZMod q)) * χ (k : ZMod q)) *
        ((ArithmeticFunction.moebius j : ℤ) : ℂ) *
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [coefficient, star_mul, star_intCast]
    ring
  have hr := congrArg Complex.re hc
  rw [character_pair_kernel] at hr
  by_cases h : (j : ZMod q) = (k : ZMod q) ∧ IsUnit (j : ZMod q)
  · rw [if_pos h] at hr ⊢
    simpa [Complex.re_sum, Complex.mul_re] using hr
  · rw [if_neg h] at hr ⊢
    simpa [Complex.re_sum, Complex.mul_re] using hr

/-- All surviving terms are same-residue correlations. -/
theorem correlation_average_residue_pairs (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, correlation χ n) =
      ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 (k - 1),
        if (j : ZMod q) = (k : ZMod q) ∧ IsUnit (j : ZMod q) then
          (q.totient : ℝ) * (ArithmeticFunction.moebius j : ℤ) *
            (ArithmeticFunction.moebius k : ℤ) else 0 := by
  classical
  simp only [correlation, force, star_sum, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact coefficient_pair_average j k

/-- Exact phase cancellation before distinct positive ticks can share a residue.
This is an average over all characters, not a per-character RH estimate. -/
theorem correlation_average_zero_before_modulus (n : ℕ) (hn : n < q) :
    (∑ χ : DirichletCharacter ℂ q, correlation χ n) = 0 := by
  classical
  rw [correlation_average_residue_pairs]
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro j hj
  have hk' := Finset.mem_Icc.mp hk
  have hj' := Finset.mem_Icc.mp hj
  have hjq : j < q := by omega
  have hkq : k < q := by omega
  have hne : (j : ZMod q) ≠ (k : ZMod q) := by
    intro he
    have hh := (ZMod.natCast_eq_natCast_iff' j k q).mp he
    rw [Nat.mod_eq_of_lt hjq, Nat.mod_eq_of_lt hkq] at hh
    omega
  simp [hne]

/-- Zero average does not make each character's signed correlation nonpositive:
one legitimate FTN phase reading at modulus three reinforces immediately. -/
theorem positive_individual_correlation_despite_zero_average :
    ∃ χ : DirichletCharacter ℂ 3, correlation χ 2 = 1 := by
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (n := 3) (a := (2 : ZMod 3)) (by decide)
  have hs : χ (2 : ZMod 3) * χ 2 = 1 := by
    rw [← map_mul]
    rw [show (2 : ZMod 3) * 2 = 1 by decide, map_one]
  have hf : (χ (2 : ZMod 3) - 1) * (χ 2 + 1) = 0 := by
    linear_combination hs
  have hneg : χ (2 : ZMod 3) = -1 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (hχ (sub_eq_zero.mp h))
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨χ, ?_⟩
  have hmu := ArithmeticFunction.moebius_apply_prime (p := 2) (by norm_num)
  norm_num [correlation, force, coefficient, Finset.sum_Icc_succ_top, hmu, hneg]

/-- Exact mean-square cancellation across the full character family. -/
theorem phase_average_square_before_modulus (n : ℕ) (hn : n < q) :
    (∑ χ : DirichletCharacter ℂ q, ‖force χ n‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ q, diagonal χ n := by
  classical
  simp_rw [character_square_ledger]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    correlation_average_zero_before_modulus n hn]
  ring

/-- The family mean square is at most n. The modulus must exceed the reach;
this does not establish a bound for one fixed character at all reaches. -/
theorem phase_average_square_bound_before_modulus (n : ℕ) (hn : n < q) :
    (∑ χ : DirichletCharacter ℂ q, ‖force χ n‖ ^ 2) ≤
      (q.totient : ℝ) * n := by
  classical
  rw [phase_average_square_before_modulus n hn]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, (n : ℝ) := by
      exact Finset.sum_le_sum fun χ _ => diagonal_le χ n
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.character_pair_kernel
#print axioms Benchmarks.Twisted.coefficient_pair_average
#print axioms Benchmarks.Twisted.correlation_average_residue_pairs
#print axioms Benchmarks.Twisted.correlation_average_zero_before_modulus
#print axioms Benchmarks.Twisted.positive_individual_correlation_despite_zero_average
#print axioms Benchmarks.Twisted.phase_average_square_bound_before_modulus
