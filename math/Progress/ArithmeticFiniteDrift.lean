import FTN

/-!
Exact drift of a finite clock prefix under the actual local-arrow rule.
This diagnoses the quantifiers in a proposed birth-by-birth invariant: a
fixed prefix has positive linear drift when its reach grows. It is not a
counterexample to RH, whose prefix grows with the reach.
-/
namespace Benchmarks.Arithmetic
open Finset
open Filter Topology

def clockPeriod (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 2
def clockWeight (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p - 1) ^ 2

/-- A complete common clock period has exactly this positive signed excess.
The proof uses FTN's birth update; no statistical independence is assumed. -/
theorem tally_complete_periods (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ) :
    N.tally S (k * clockPeriod S) = (k * clockWeight S : ℕ) := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp [clockPeriod, clockWeight, N.tally, N.classArrow]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hs : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp0 : 0 < p := hp.pos
    have h1 : clockPeriod (insert p S) = p ^ 2 * clockPeriod S := by
      simp [clockPeriod, hpS]
    have h2 : clockWeight (insert p S) = (p - 1) ^ 2 * clockWeight S := by
      simp [clockWeight, hpS]
    rw [h1, N.birth_update hs hp hpS]
    have d1 : k * (p ^ 2 * clockPeriod S) / p = (k * p) * clockPeriod S := by
      have e : k * (p ^ 2 * clockPeriod S) = ((k * p) * clockPeriod S) * p := by ring
      rw [e, Nat.mul_div_left _ hp0]
    have d2 : k * (p ^ 2 * clockPeriod S) / p ^ 2 = k * clockPeriod S := by
      have e : k * (p ^ 2 * clockPeriod S) = (k * clockPeriod S) * p ^ 2 := by ring
      rw [e, Nat.mul_div_left _ (pow_pos hp0 _)]
    rw [d1, d2]
    rw [show k * (p ^ 2 * clockPeriod S) = (k * p ^ 2) * clockPeriod S by ring]
    rw [ih hs, ih hs, ih hs, h2]
    have hp1 : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub hp1]
    ring

theorem clockPeriod_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < clockPeriod S := by
  exact Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem clockWeight_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < clockWeight S := by
  exact Finset.prod_pos fun p hp => pow_pos (Nat.sub_pos_of_lt (hS p hp).one_lt) _

/-- No fixed finite clock prefix has a square-root-sized tally at every reach.
This includes arbitrarily large finite reaches; it makes no claim that the
actual growing-birth run violates a bound. -/
theorem no_fixed_prefix_square_root_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, (N.tally S n : ℝ) ^ 2 ≤ C * (n : ℝ) := by
  rintro ⟨C, hC⟩
  have hW : (0 : ℝ) < clockWeight S := by exact_mod_cast clockWeight_pos S hS
  have hW2 : (0 : ℝ) < (clockWeight S : ℝ) ^ 2 := sq_pos_of_pos hW
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (C * (clockPeriod S : ℝ) /
    (clockWeight S : ℝ) ^ 2))
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hlt : C * (clockPeriod S : ℝ) < (k : ℝ) * (clockWeight S : ℝ) ^ 2 := by
    exact (div_lt_iff₀ hW2).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hmul := mul_lt_mul_of_pos_left hlt hk0
  have hbound := hC (k * clockPeriod S)
  rw [tally_complete_periods S hS k] at hbound
  push_cast at hbound
  nlinarith

/-- More generally, every exponent strictly below one fails for a fixed prefix.
This rules out transferring an RH-strength estimate from fixed finite clocks
without tracking how the birth prefix grows with the reach. -/
theorem no_fixed_prefix_sublinear_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {α : ℝ} (hα : α < 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, |(N.tally S n : ℝ)| ≤ C * (n : ℝ) ^ α := by
  rintro ⟨C, hC⟩
  have hW : (0 : ℝ) < clockWeight S := by exact_mod_cast clockWeight_pos S hS
  have ht : Tendsto (fun k : ℕ => (C * (clockPeriod S : ℝ) ^ α) *
      (k : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, neg_sub, mul_zero] using tendsto_const_nhds.mul hh
  have hle : ∀ᶠ k : ℕ in atTop, (clockWeight S : ℝ) ≤
      (C * (clockPeriod S : ℝ) ^ α) * (k : ℝ) ^ (α - 1) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hb := hC (k * clockPeriod S)
    rw [tally_complete_periods S hS k] at hb
    push_cast at hb
    rw [abs_of_nonneg (by positivity), Real.mul_rpow (le_of_lt hk0) (Nat.cast_nonneg _)] at hb
    have he : (k : ℝ) ^ α = (k : ℝ) * (k : ℝ) ^ (α - 1) := by
      rw [Real.rpow_sub hk0, Real.rpow_one]
      field_simp
    rw [he] at hb
    nlinarith
  exact (not_le_of_gt hW) (ge_of_tendsto ht hle)

/-- Even a genuine next birth can increase the uncorrected squared tally.
Thus a monotonicity proof must retain the mixed terms of birth_update. -/
theorem birth_at_five_increases_square :
    N.tally (N.bornBy 5) 5 ^ 2 > N.tally (N.bornBy 4) 5 ^ 2 := by
  decide

end Benchmarks.Arithmetic

#print axioms Benchmarks.Arithmetic.tally_complete_periods
#print axioms Benchmarks.Arithmetic.clockPeriod_pos
#print axioms Benchmarks.Arithmetic.clockWeight_pos
#print axioms Benchmarks.Arithmetic.no_fixed_prefix_square_root_bound
#print axioms Benchmarks.Arithmetic.no_fixed_prefix_sublinear_bound
#print axioms Benchmarks.Arithmetic.birth_at_five_increases_square
