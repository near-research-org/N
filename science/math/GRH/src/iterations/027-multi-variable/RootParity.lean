import Mathlib.Data.Nat.Factorization.Basic

/-! The N proof that `→τp ≅ →NτN′` never holds: count the ring `τp` on both sides
of `τp τN′ τN′ ≅ τN τN`. The left side has it an odd number of times, the right
side an even number of times. -/

theorem root_prime_never (p : ℕ) (hp : p.Prime) (N N' : ℕ) (hN' : N' ≠ 0) :
    N * N ≠ p * (N' * N') := by
  intro h
  have hN : N ≠ 0 := by
    rintro rfl
    simp [hp.ne_zero, hN'] at h
  have hl := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hN hN, Nat.factorization_mul hp.ne_zero (mul_ne_zero hN' hN'),
    Nat.factorization_mul hN' hN', Finsupp.add_apply, hp.factorization_self] at hl
  omega

#print axioms root_prime_never
