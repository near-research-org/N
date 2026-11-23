import Mathlib.Tactic

/-! Harmonic analysis enters N as periodicity laws of the chain: a glyph's word-multiples
recur with the glyph's own period. These are the old rings τp, restated as laws of 𝒩. -/

theorem dvd_of_lt_two_mul {p x : ℕ} (hp : 0 < p) (hx : x < 2 * p) :
    p ∣ x ↔ x = 0 ∨ x = p := by
  constructor
  · rintro ⟨k, rfl⟩
    have hk : k < 2 := by
      by_contra h
      push_neg at h
      nlinarith
    interval_cases k <;> simp
  · rintro (rfl | rfl) <;> simp

/-- **Period law.** Among any p consecutive words, exactly one is a multiple of p. -/
theorem period_law (p n : ℕ) (hp : 0 < p) :
    ((Finset.range p).filter (fun i => p ∣ n + i)).card = 1 := by
  have key : ∀ i < p, (p ∣ n + i ↔ i = (p - n % p) % p) := by
    intro i hi
    have hr := Nat.mod_lt n hp
    have hn := Nat.div_add_mod n p
    have hshift : p ∣ n + i ↔ p ∣ n % p + i := by
      conv_lhs => rw [← hn]
      rw [add_assoc, Nat.dvd_add_right (dvd_mul_right p _)]
    rw [hshift, dvd_of_lt_two_mul hp (by omega)]
    rcases Nat.eq_zero_or_pos (n % p) with h0 | h0
    · rw [h0, Nat.sub_zero, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : p - n % p < p)]; omega
  rw [Finset.card_eq_one]
  refine ⟨(p - n % p) % p, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hd⟩
    exact (key i hi).mp hd
  · rintro rfl
    exact ⟨Nat.mod_lt _ hp, (key _ (Nat.mod_lt _ hp)).mpr rfl⟩

/-- **◆-alternation.** A word contains ◆ exactly when the next word does not. -/
theorem diamond_alternation (n : ℕ) : 2 ∣ n ↔ ¬ 2 ∣ n + 1 := by
  omega

/-- **Period law for powers.** Multiples of a k-fold repeat p^k recur with period p^k. -/
theorem period_law_pow (p k n : ℕ) (hp : 0 < p) :
    ((Finset.range (p ^ k)).filter (fun i => p ^ k ∣ n + i)).card = 1 :=
  period_law (p ^ k) n (pow_pos hp k)

#print axioms period_law
#print axioms diamond_alternation
