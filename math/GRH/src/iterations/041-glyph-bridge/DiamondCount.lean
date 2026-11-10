import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The information a k-fold repeat passes across the chain depends only on how many
◆ (factors of 2) are in k: every odd glyph p of the next word after `x^k` satisfies
`2^(◆-count of k + 1) ∣ p − 1`. -/

theorem next_glyph_diamonds (p x k : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hk : 0 < k)
    (h : p ∣ x ^ k + 1) : 2 ^ (k.factorization 2 + 1) ∣ p - 1 := by
  have hx : ((x : ZMod p)) ^ k = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at this
    linear_combination this
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne'] at hx
    have : (1 : ZMod p) = 0 := by linear_combination hx
    exact one_ne_zero this
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2
    exact hp2 this
  set o := orderOf (x : ZMod p) with ho
  have ho1 : o ∣ 2 * k := orderOf_dvd_of_pow_eq_one (by rw [pow_mul', hx]; norm_num)
  have ho2 : ¬ o ∣ k := fun hd => hneg (hx ▸ orderOf_dvd_iff_pow_eq_one.mp hd)
  have ho3 : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have ho0 : o ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at ho1; omega
  suffices hs : 2 ^ (k.factorization 2 + 1) ∣ o from dvd_trans hs ho3
  rw [Nat.prime_two.pow_dvd_iff_le_factorization ho0]
  by_contra hlt
  push_neg at hlt
  apply ho2
  rw [← Nat.factorization_le_iff_dvd ho0 hk.ne']
  intro q
  have hfac := (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr ho1 q
  rw [Nat.factorization_mul (by norm_num) hk.ne'] at hfac
  simp only [Finsupp.add_apply] at hfac
  by_cases hq : q = 2
  · subst hq; omega
  · have : (Nat.factorization 2) q = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two]
      simp [Finsupp.single_apply, Ne.symm hq]
    omega

#print axioms next_glyph_diamonds
