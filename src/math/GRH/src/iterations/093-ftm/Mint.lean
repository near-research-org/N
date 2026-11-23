import Mathlib

/-! # 093 — The mint, Lean-checked

The whole-universe identity (085, N1-kernel-checked; FTM Theorem 1's ledger form):
ask the universe a question of any reach N ≥ 1 — sum every rolled divisor arrow of
everything within reach — and the books total exactly one:

    ∑_{d ≤ N} μ(d) · ⌊N/d⌋ = 1.

The only free verita is the first. This file is the Lean cross-check of the same
statement, against the pinned Mathlib. It proves an identity about the mint; it
proves nothing about zeros. -/

namespace FTMMint

open Finset ArithmeticFunction

/-- `⌊N/d⌋` counts the multiples of `d` within reach `N`. -/
theorem floor_counts (N d : ℕ) :
    ((N / d : ℕ) : ℤ) = (#{n ∈ Ioc 0 N | d ∣ n} : ℤ) := by
  exact_mod_cast congrArg (Nat.cast (R := ℤ)) (Nat.Ioc_filter_dvd_card_eq_div N d).symm

/-- Within reach, a tick's in-reach divisors are exactly its divisors. -/
theorem reach_divisors {N n : ℕ} (hn : n ∈ Ioc 0 N) :
    {d ∈ Ioc 0 N | d ∣ n} = n.divisors := by
  obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
  ext d
  simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, hpos.ne'⟩
  · rintro ⟨hd, _⟩
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact ⟨⟨hdpos, le_trans (Nat.le_of_dvd hpos hd) hle⟩, hd⟩

/-- The divisor arrows of a tick cancel unless the tick is home. -/
theorem tick_books (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg (DFunLike.coe) moebius_mul_coe_zeta) n
  rw [coe_mul_zeta_apply] at h
  simpa [one_apply] using h

/-- **The whole-universe identity (the mint).** For every reach `N ≥ 1`:
`∑_{d ≤ N} μ(d)·⌊N/d⌋ = 1`. Everything cancels except the first verita. -/
theorem whole_universe (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (moebius d : ℤ) * ((N / d : ℕ) : ℤ) = 1 := by
  calc ∑ d ∈ Ioc 0 N, (moebius d : ℤ) * ((N / d : ℕ) : ℤ)
      = ∑ d ∈ Ioc 0 N, ∑ n ∈ {n ∈ Ioc 0 N | d ∣ n}, (moebius d : ℤ) := by
        refine sum_congr rfl fun d _ => ?_
        rw [floor_counts, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, if d ∣ n then (moebius d : ℤ) else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_filter]
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then (moebius d : ℤ) else 0 := sum_comm
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ {d ∈ Ioc 0 N | d ∣ n}, (moebius d : ℤ) := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_filter]
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, (moebius d : ℤ) := by
        refine sum_congr rfl fun n hn => ?_
        rw [reach_divisors hn]
    _ = ∑ n ∈ Ioc 0 N, if n = 1 then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun n _ => tick_books n
    _ = 1 := by
        rw [sum_ite_eq' (Ioc 0 N) 1 (fun _ => (1 : ℤ))]
        simp [mem_Ioc, hN]

#print axioms whole_universe

end FTMMint
