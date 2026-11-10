import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic

/-! Parity, full-turn half. Sieves count numbers by which glyphs divide them. Counting
direction among the multiples of any word d returns only d's direction times the walk
at a smaller scale: divisibility data sees parity only through the walk itself. -/

open ArithmeticFunction

theorem sieve_sees_only_the_walk (d N : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), liouville n =
      liouville d * ∑ m ∈ Finset.Icc 1 (N / d), liouville m := by
  have himg : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h1
      · omega
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d m⟩
      have := (Nat.le_div_iff_mul_le hd).mp hm2
      linarith
  rw [himg, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact liouville_apply_mul d m

#print axioms sieve_sees_only_the_walk
