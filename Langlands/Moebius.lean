module

public import N
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius cancellation by round trips

A tick exchanges opposite signs. Values with sign zero may stay fixed.
`minimum_leftovers` gives the exact minimum. `pairing_iff` turns any bound
on the sum into a bound on leftovers and conversely.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace N.Moebius

/-- A tick stays in the pool and reverses the sign. Two ticks recover the input. -/
@[expose] public def Paired (pool : Finset ℕ) : Prop :=
  ∃ tick : ℕ → ℕ, RoundTrip tick tick Eq ∧
    ∀ k ∈ pool, tick k ∈ pool ∧ μ (tick k) = -μ k

/-- Reindexing along the round trip negates the sum without changing it. -/
public theorem Paired.sum_zero {pool : Finset ℕ} (paired : Paired pool) :
    ∑ k ∈ pool, μ k = 0 := by
  obtain ⟨tick, cycle, signs⟩ := paired
  have closed : ∀ k ∈ pool, tick k ∈ pool := fun k hk ↦ (signs k hk).1
  have cancel : ∑ k ∈ pool, -μ k = ∑ k ∈ pool, μ k :=
    sum_nbij' tick tick closed closed (fun k _ ↦ cycle k) (fun k _ ↦ cycle k)
      (fun k hk ↦ (signs k hk).2.symm)
  rwa [sum_neg_distrib, neg_eq_self] at cancel

/-- Each leftover contributes at most one to the magnitude of the sum. -/
public theorem lower_bound {pool left : Finset ℕ} (sub : left ⊆ pool)
    (paired : Paired (pool \ left)) : (∑ k ∈ pool, μ k).natAbs ≤ left.card := by
  rw [← sum_sdiff sub, paired.sum_zero, zero_add]
  have bound := (abs_sum_le_sum_abs (fun k ↦ μ k) left).trans
    (sum_le_card_nsmul _ _ 1 (fun _ _ ↦ ArithmeticFunction.abs_moebius_le_one))
  rw [← Int.natCast_natAbs, nsmul_eq_mul, mul_one] at bound
  exact_mod_cast bound

-- Extend an existing round trip by a disjoint two-cycle.
private theorem Paired.insert_pair {pool : Finset ℕ} (paired : Paired pool)
    {a b : ℕ} (ha : a ∉ pool) (hb : b ∉ pool) (pos : μ a = 1) (neg : μ b = -1) :
    Paired (insert a (insert b pool)) := by
  obtain ⟨tick, cycle, signs⟩ := paired
  let step := fun k ↦ if k ∈ pool then tick k else Equiv.swap a b k
  have back : ∀ k, tick (tick k) = k := cycle
  refine ⟨step, fun k ↦ ?_, ?_⟩
  · by_cases hk : k ∈ pool
    · simp [step, hk, (signs k hk).1, back]
    rcases eq_or_ne k a with rfl | ka
    · simp [step, ha, hb]
    rcases eq_or_ne k b with rfl | kb
    · simp [step, ha, hb]
    simp [step, hk, Equiv.swap_apply_of_ne_of_ne ka kb]
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp [step, ha, pos, neg]
    rcases mem_insert.mp hk with rfl | hk
    · simp [step, hb, pos, neg]
    simp [step, hk, (signs k hk).1, (signs k hk).2]

-- When only one nonzero sign remains, fix every zero and leave that sign out.
private theorem one_sign (pool : Finset ℕ) (sign : ℤ) (unit : sign.natAbs = 1)
    (same : ∀ k ∈ pool, μ k ≠ 0 → μ k = sign) :
    ∃ left ⊆ pool, Paired (pool \ left) ∧ left.card = (∑ k ∈ pool, μ k).natAbs := by
  let left := pool.filter (fun k ↦ μ k ≠ 0)
  refine ⟨left, filter_subset _ _, ⟨id, fun _ ↦ rfl, ?_⟩, ?_⟩
  · intro k hk
    have zero : μ k = 0 := by
      have ⟨mem, outside⟩ := mem_sdiff.mp hk
      simpa [left, mem] using outside
    exact ⟨hk, by simp [zero]⟩
  · have total : ∑ k ∈ pool, μ k = ∑ _k ∈ left, sign := by
      rw [← sum_filter_of_ne (p := fun k ↦ μ k ≠ 0) (fun _ _ h ↦ h)]
      exact sum_congr rfl fun k hk ↦
        same k (mem_filter.mp hk).1 (mem_filter.mp hk).2
    rw [total, sum_const, nsmul_eq_mul, Int.natAbs_mul, unit, mul_one, Int.natAbs_natCast]

/-- Remove opposite signs in pairs until the lower bound is attained. -/
public theorem optimal_pairing (pool : Finset ℕ) :
    ∃ left ⊆ pool, Paired (pool \ left) ∧ left.card = (∑ k ∈ pool, μ k).natAbs := by
  induction pool using Finset.strongInductionOn with
  | _ pool ih =>
    -- If either sign is absent, all nonzero terms have the other sign.
    obtain noPos | ⟨a, ha, pos⟩ := (Decidable.em (∃ a ∈ pool, μ a = 1)).symm
    · exact one_sign pool (-1) rfl fun k hk h ↦
        (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp h).resolve_left
          (fun pos ↦ noPos ⟨k, hk, pos⟩)
    obtain noNeg | ⟨b, hb, neg⟩ := (Decidable.em (∃ b ∈ pool, μ b = -1)).symm
    · exact one_sign pool 1 rfl fun k hk h ↦
        (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp h).resolve_right
          (fun neg ↦ noNeg ⟨k, hk, neg⟩)
    -- Remove a pair, solve the smaller problem, then restore the pair as a cycle.
    have hb' : b ∈ pool.erase a := mem_erase.mpr ⟨by grind, hb⟩
    have smaller := Finset.ssubset_of_subset_of_ssubset (erase_subset b _) (erase_ssubset ha)
    obtain ⟨left, sub, pairs, count⟩ := ih _ smaller
    refine ⟨left, sub.trans smaller.subset, ?_, ?_⟩
    · have rebuild : pool \ left = insert a (insert b ((pool.erase a).erase b \ left)) := by
        ext k
        grind
      rw [rebuild]
      exact pairs.insert_pair (by simp) (by simp) pos neg
    · rw [sum_erase_eq_sub hb', sum_erase_eq_sub ha, pos, neg] at count
      simpa using count

/-- The magnitude of the Möbius sum is the least attainable number of leftovers. -/
public theorem minimum_leftovers (pool : Finset ℕ) :
    IsLeast {count : ℕ | ∃ left ⊆ pool, Paired (pool \ left) ∧ left.card = count}
      (∑ k ∈ pool, μ k).natAbs := by
  refine ⟨optimal_pairing pool, ?_⟩
  rintro _ ⟨left, sub, paired, rfl⟩
  exact lower_bound sub paired

/-- A bound on the sum is equivalent to the same budget for unpaired elements. -/
public theorem pairing_iff (pool : Finset ℕ) (budget : ℕ) :
    (∃ left ⊆ pool, Paired (pool \ left) ∧ left.card ≤ budget) ↔
      (∑ k ∈ pool, μ k).natAbs ≤ budget := by
  constructor
  · rintro ⟨left, sub, paired, size⟩
    exact (lower_bound sub paired).trans size
  · intro bound
    obtain ⟨left, sub, paired, count⟩ := optimal_pairing pool
    exact ⟨left, sub, paired, count.le.trans bound⟩

/-- A pool admits a complete round trip exactly when its signed sum is zero. -/
public theorem paired_iff_sum_zero (pool : Finset ℕ) :
    Paired pool ↔ ∑ k ∈ pool, μ k = 0 := by
  refine ⟨Paired.sum_zero, fun zero ↦ ?_⟩
  obtain ⟨left, _, paired, count⟩ := optimal_pairing pool
  rw [zero, Int.natAbs_zero, card_eq_zero] at count
  simpa [count] using paired

end N.Moebius
