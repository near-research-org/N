import FTNMultiplicity

/-!
A sharper removal of short composition cycles from the existing RH remainder.
The two retained returns lie in the same interval, so their gcd-reduced factors
are balanced. Counting by the larger factor, rather than bounding every divisor
set separately, controls all periods below B squared by 4*T*B.

This narrows the existing finite projection inequality. It does not identify
that projection sum with the user's native integral of a composition.
-/

namespace N
open Finset

private def orderedFactorTriples (T L : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Icc 1 L).sigma fun a => (Icc 1 a).product (Icc 1 (T / a))

private theorem orderedFactorTriples_card_le (T L : ℕ) :
    (orderedFactorTriples T L).card ≤ L * T := by
  unfold orderedFactorTriples
  rw [Finset.card_sigma]
  calc
    _ = ∑ a ∈ Icc 1 L, a * (T / a) := by simp
    _ ≤ ∑ _a ∈ Icc 1 L, T := by
      apply Finset.sum_le_sum
      intro a _
      exact Nat.mul_div_le T a
    _ = L * T := by simp

private def encodeFactorPair (pair : Σ _ : ℕ, ℕ) : Bool × (Σ _ : ℕ, ℕ × ℕ) :=
  let g := pair.1.gcd pair.2
  let a := pair.1 / g
  let b := pair.2 / g
  if a ≤ b then (true, ⟨b, (a, g)⟩) else (false, ⟨a, (b, g)⟩)

private def decodeFactorPair (data : Bool × (Σ _ : ℕ, ℕ × ℕ)) : Σ _ : ℕ, ℕ :=
  if data.1 then ⟨data.2.2.2 * data.2.2.1, data.2.2.2 * data.2.1⟩
  else ⟨data.2.2.2 * data.2.1, data.2.2.2 * data.2.2.1⟩

private theorem decode_encode_factor_pair (pair : Σ _ : ℕ, ℕ) :
    decodeFactorPair (encodeFactorPair pair) = pair := by
  rcases pair with ⟨n, m⟩
  have hn : n.gcd m * (n / n.gcd m) = n := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hm : n.gcd m * (m / n.gcd m) = m := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  unfold encodeFactorPair
  dsimp only
  split <;> simp [decodeFactorPair, hn, hm]

private theorem encode_factor_pair_injective : Function.Injective encodeFactorPair := by
  intro p q h
  simpa only [decode_encode_factor_pair] using congrArg decodeFactorPair h

/-- Balanced short composition cycles have only linearly many factor choices
per normalized length, including all their common constituents. -/
theorem short_cycle_pair_count_le (T B : ℕ) :
    ((residualPairs T).filter fun pair => exclusivePeriod pair.1 pair.2 < B ^ 2).card
      ≤ 4 * T * B := by
  let S := (residualPairs T).filter fun pair => exclusivePeriod pair.1 pair.2 < B ^ 2
  let target := (Finset.univ : Finset Bool).product (orderedFactorTriples T (2 * B))
  have hmaps : ∀ pair ∈ S, encodeFactorPair pair ∈ target := by
    intro pair hpair
    rcases pair with ⟨n, m⟩
    obtain ⟨hpair, hshort⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hn, hm⟩ := Finset.mem_sigma.mp hpair
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
    dsimp only at hn hm hne hshort
    let g := n.gcd m
    let a := n / g
    let b := m / g
    have hnp := projectionWindow_pos hn
    have hmp := projectionWindow_pos hm
    have hg : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (Nat.ne_of_gt hmp))
    have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hnp (Nat.gcd_dvd_left n m)) hg
    have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hmp (Nat.gcd_dvd_right n m)) hg
    have hga : g * a = n := by
      simpa [a, g, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    have hgb : g * b = m := by
      simpa [b, g, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hab : a * b < B ^ 2 := by
      simpa only [exclusivePeriod_eq_div_gcd_mul (Finset.mem_filter.mp hn).2.2
        (Finset.mem_filter.mp hm).2.2] using hshort
    have ha2b : a < 2 * b := by
      apply (Nat.mul_lt_mul_left hg).mp
      calc
        g * a = n := hga
        _ < 2 * m := by omega
        _ = g * (2 * b) := by rw [← hgb]; ring
    have hb2a : b < 2 * a := by
      apply (Nat.mul_lt_mul_left hg).mp
      calc
        g * b = m := hgb
        _ < 2 * n := by omega
        _ = g * (2 * a) := by rw [← hga]; ring
    have haB : a ≤ 2 * B := by
      by_contra h
      have hB : B < b := by omega
      nlinarith
    have hbB : b ≤ 2 * B := by
      by_contra h
      have hB : B < a := by omega
      nlinarith
    have hgaT : g ≤ T / a := (Nat.le_div_iff_mul_le ha).mpr (by nlinarith [hnI.2])
    have hgbT : g ≤ T / b := (Nat.le_div_iff_mul_le hb).mpr (by nlinarith [hmI.2])
    change encodeFactorPair ⟨n, m⟩ ∈ target
    unfold encodeFactorPair
    change (if a ≤ b then (true, ⟨b, (a, g)⟩) else (false, ⟨a, (b, g)⟩)) ∈ target
    split
    case isTrue hle =>
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb, hbB⟩, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨ha, hle⟩, Finset.mem_Icc.mpr ⟨hg, hgbT⟩⟩⟩⟩
    case isFalse hle =>
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha, haB⟩, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hb, Nat.le_of_not_ge hle⟩,
            Finset.mem_Icc.mpr ⟨hg, hgaT⟩⟩⟩⟩
  calc
    S.card ≤ target.card := Finset.card_le_card_of_injOn encodeFactorPair hmaps
      encode_factor_pair_injective.injOn
    _ = 2 * (orderedFactorTriples T (2 * B)).card := by simp [target]
    _ ≤ 2 * ((2 * B) * T) := Nat.mul_le_mul_left 2 (orderedFactorTriples_card_le T (2 * B))
    _ = 4 * T * B := by ring

/-- Restricting the grouped sum is exactly restricting the original pairs. -/
theorem short_cycle_sum_eq_pairs (T K : ℕ) :
    (∑ r ∈ residualPeriods T ∩ range K,
      (periodMultiplicity T r : ℝ) * (spin r : ℝ)) =
    ∑ pair ∈ (residualPairs T).filter (fun pair => exclusivePeriod pair.1 pair.2 < K),
      (spin (exclusivePeriod pair.1 pair.2) : ℝ) := by
  have hset : residualPeriods T ∩ range K = (residualPeriods T).filter (fun r => r < K) := by
    ext r
    simp
  rw [hset, Finset.sum_filter, Finset.sum_filter]
  have h := Finset.sum_comp (s := residualPairs T)
    (fun r => if r < K then (spin r : ℝ) else 0)
    (fun pair => exclusivePeriod pair.1 pair.2)
  simpa only [residualPeriods, periodMultiplicity, nsmul_eq_mul, mul_ite, mul_zero] using h.symm

/-- The absolute contribution of every cycle shorter than B squared is at
most 4*T*B. No cancellation among those cycles is assumed. -/
theorem abs_short_square_contribution_le (T B : ℕ) :
    |∑ r ∈ residualPeriods T ∩ range (B ^ 2),
      (periodMultiplicity T r : ℝ) * (spin r : ℝ)| ≤ 4 * (T : ℝ) * B := by
  have hs (r : ℕ) : |(spin r : ℝ)| ≤ 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num [spin, births]
    · rw [spin_eq_moebius r hr]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  rw [short_cycle_sum_eq_pairs]
  calc
    _ ≤ ∑ pair ∈ (residualPairs T).filter (fun pair => exclusivePeriod pair.1 pair.2 < B ^ 2),
        |(spin (exclusivePeriod pair.1 pair.2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pair ∈ (residualPairs T).filter (fun pair => exclusivePeriod pair.1 pair.2 < B ^ 2),
        (1 : ℝ) := Finset.sum_le_sum (fun pair _ => hs _)
    _ = (((residualPairs T).filter (fun pair => exclusivePeriod pair.1 pair.2 < B ^ 2)).card : ℝ) := by simp
    _ ≤ 4 * (T : ℝ) * B := by exact_mod_cast short_cycle_pair_count_le T B

/-- An exact stronger error estimate for the same existing remainder. -/
theorem abs_crossProjection_sub_square_remainder_le (T B : ℕ) :
    |crossProjection T - largeCycleRemainder (B ^ 2) T| ≤ 4 * (T : ℝ) * B := by
  rw [crossProjection_eq_grouped_periods, largeCycleRemainder,
    ← Finset.sum_inter_add_sum_sdiff (residualPeriods T) (range (B ^ 2)), add_sub_cancel_right]
  exact abs_short_square_contribution_le T B

end N

#print axioms N.short_cycle_pair_count_le
#print axioms N.short_cycle_sum_eq_pairs
#print axioms N.abs_short_square_contribution_le
#print axioms N.abs_crossProjection_sub_square_remainder_le
