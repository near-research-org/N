import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

/-! √2 exists on infinitely many prime rings.

N proof: let `L` be the full cycle of every gear up to `N` (the lcm of `1..N`).
Every prime gear lining up with `2·(2L)² − 1` is past `N`, and on it `√2 = 1/(2L)`. -/

theorem root_two_beyond (N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ IsSquare (2 : ZMod p) := by
  set L := (Finset.Icc 1 N).lcm id with hL
  have hL0 : L ≠ 0 := by
    rw [hL, Ne, Finset.lcm_eq_zero_iff]
    simp
  set q := 2 * ((2 * L) * (2 * L)) - 1 with hq
  have hq1 : q ≠ 1 := by
    have : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
    have : 8 ≤ 2 * ((2 * L) * (2 * L)) := by nlinarith
    omega
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
  haveI := Fact.mk hp
  -- in ZMod p, 2·(2L)² = 1
  have hrel : (2 : ZMod p) * ((2 * L : ℕ) * (2 * L : ℕ)) = 1 := by
    have h1 : 1 ≤ 2 * ((2 * L) * (2 * L)) := by
      have : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      nlinarith
    have hz : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
    rw [hq, Nat.cast_sub h1] at hz
    push_cast at hz ⊢
    linear_combination hz
  have h2L : ((2 * L : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hrel
    exact zero_ne_one hrel
  refine ⟨p, hp, ?_, ⟨((2 * L : ℕ) : ZMod p)⁻¹, ?_⟩⟩
  · by_contra hle
    push Not at hle
    have hpL : p ∣ L := by
      have hmem : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩
      exact Finset.dvd_lcm hmem
    apply h2L
    rw [ZMod.natCast_eq_zero_iff]
    exact Dvd.dvd.mul_left hpL 2
  · field_simp
    linear_combination hrel

#print axioms root_two_beyond
