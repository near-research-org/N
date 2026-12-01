import Kernel.Tactic

/-! Congruences for the translate of the element of order two in an even residue ring. -/
namespace Kernel.Ledger

/-- The half modulus is the unique nonzero residue killed by doubling. -/
@[ton_law] theorem half_class_iff {n d : Nat} (positive : 0 < n) (evenMod : 2 ∣ n) :
    (d % n = (n / 2 - 1) % n) ↔ (n ∣ 2 * (d + 1) ∧ ¬ n ∣ d + 1) := by
  have even : n = 2 * (n / 2) := by omega
  have half : 0 < n / 2 := by omega
  have small := Nat.mod_lt d positive
  have reduce (k : Nat) : n ∣ k * (d + 1) ↔ n ∣ k * (d % n + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, ← Nat.mul_mod_mod k (d + 1),
      ← Nat.mod_add_mod d n 1, Nat.mul_mod_mod]
  have one : n ∣ d + 1 ↔ n ∣ d % n + 1 := by simpa using reduce 1
  rw [Nat.mod_eq_of_lt (show n / 2 - 1 < n by omega), reduce 2, one]
  constructor
  · intro residue
    rw [show d % n + 1 = n / 2 by omega, ← even]
    refine ⟨Nat.dvd_refl n, fun h => ?_⟩
    have := Nat.le_of_dvd half h
    omega
  · rintro ⟨doubleDvd, singleNonDvd⟩
    have hd : n / 2 ∣ d % n + 1 :=
      (Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)).mp (even ▸ doubleDvd)
    have ne : d % n + 1 ≠ n := fun eq => singleNonDvd (by simpa only [eq] using Nat.dvd_refl n)
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega

/-- Subtracting one from an even half modulus yields a square root of unity. -/
@[ton_law] theorem half_class_square {a n : Nat} (ha : 0 < a) (he : 2 ∣ a) (hn : n = 2 * a) :
    (a - 1) ^ 2 % n = 1 % n := by
  obtain ⟨b, rfl⟩ := he
  have hb : 1 ≤ b := by omega
  have eq : (2 * b - 1) ^ 2 = 1 + n * (b - 1) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_pow, Int.natCast_sub ha, Int.natCast_sub hb, Int.natCast_add,
      Int.natCast_mul, hn]
    grind only
  rw [eq, Nat.add_mul_mod_self_left]

/-- The translated class reduces to minus one at each even divisor of the half modulus,
    and is coprime to the full modulus. -/
@[ton_law] theorem half_class_unit {n d k : Nat} (positive : 0 < n) (hk : 0 < k)
    (parity : 2 ∣ k) (divisible : 2 * k ∣ n) (congr : d % n = (n / 2 - 1) % n) :
    d % k = k - 1 ∧ n.Coprime d := by
  obtain ⟨q, multiple⟩ := divisible
  have hkn : k ∣ n := Nat.dvd_trans (Nat.dvd_mul_left k 2) ⟨q, multiple⟩
  have heven : 2 ∣ n := Nat.dvd_trans parity hkn
  have hhalf : n / 2 = k * q := by
    rw [multiple, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have positiveHalf : 0 < k * q := by omega
  have hq : 0 < q := Nat.pos_of_mul_pos_left positiveHalf
  have residue := congrArg (· % k) congr
  simp only [Nat.mod_mod_of_dvd _ hkn, hhalf] at residue
  have minus : (k * q - 1) % k = k - 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    rw [Nat.mul_succ, Nat.add_sub_assoc (by omega), Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hd := residue.trans minus
  have hdFactor := (half_class_iff positive heven).mp congr
  have hdodd : d % 2 = 1 := by
    have hres := congrArg (· % 2) hd
    rw [Nat.mod_mod_of_dvd _ parity] at hres
    omega
  refine ⟨hd, Nat.Coprime.coprime_dvd_left hdFactor.1 (Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩)⟩
  · rw [Nat.Coprime, Nat.gcd_rec, hdodd, Nat.gcd_one_left]
  · simp [Nat.Coprime, Nat.add_comm d 1]

end Kernel.Ledger
