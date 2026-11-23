import FTNPairReduction

/-!
The multiplicity of a remaining composition cycle is determined by its
coprime factor splits and a common constituent. These are exact finite
identities for the current RH remainder. No counting sum is renamed as a
native angular integral, and no growth estimate is assumed.
-/

namespace N
open Finset
open scoped symmDiff

/-- Delete the common prime constituents by dividing by the gcd. -/
theorem exclusivePeriod_eq_div_gcd_mul {n m : ℕ}
    (hn : Squarefree n) (hm : Squarefree m) :
    exclusivePeriod n m = (n / n.gcd m) * (m / n.gcd m) := by
  have hd : Disjoint (n.primeFactors \ m.primeFactors)
      (m.primeFactors \ n.primeFactors) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hnq := hn.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n m))
  have hmq := hm.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n))
  rw [exclusivePeriod, exclusivePrimes, Finset.symmDiff_def, Finset.prod_union hd]
  rw [← Nat.primeFactors_div_gcd hn hm.ne_zero,
    ← Nat.primeFactors_div_gcd hm hn.ne_zero,
    Nat.prod_primeFactors_of_squarefree hnq,
    Nat.prod_primeFactors_of_squarefree hmq, Nat.gcd_comm m n]

/-- Remaining cycles admit a balanced split into two nontrivial coprime
constituent groups. This restricts the support at every endpoint. -/
theorem residualPeriods_balanced {T r : ℕ} (hr : r ∈ residualPeriods T) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧
      r = a * b ∧ a < 2 * b ∧ b < 2 * a := by
  obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hn, hm⟩ := Finset.mem_sigma.mp hpair
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
  rcases pair with ⟨n, m⟩
  dsimp only at hn hm hne
  let g := n.gcd m
  let a := n / g
  let b := m / g
  have hnpos := projectionWindow_pos hn
  have hmpos := projectionWindow_pos hm
  have hns : Squarefree n := (Finset.mem_filter.mp hn).2.2
  have hms : Squarefree m := (Finset.mem_filter.mp hm).2.2
  have hg : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hms.ne_zero)
  have hga : g * a = n := by
    simpa [g, a, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hgb : g * b = m := by
    simpa [g, b, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hnpos (Nat.gcd_dvd_left n m)) hg
  have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd hmpos (Nat.gcd_dvd_right n m)) hg
  have ha : 1 < a := by
    by_contra h
    have ha1 : a = 1 := by omega
    have hng : n = g := by simpa [ha1] using hga.symm
    exact projectionWindow_not_dvd hn hm hne.symm
      (hng.symm ▸ Nat.gcd_dvd_right n m)
  have hb : 1 < b := by
    by_contra h
    have hb1 : b = 1 := by omega
    have hmg : m = g := by simpa [hb1] using hgb.symm
    exact projectionWindow_not_dvd hm hn hne
      (hmg.symm ▸ Nat.gcd_dvd_left n m)
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hnm : n < 2 * m := by omega
  have hmn : m < 2 * n := by omega
  have hab : a < 2 * b := by
    apply (Nat.mul_lt_mul_left hg).mp
    calc
      g * a = n := hga
      _ < 2 * m := hnm
      _ = g * (2 * b) := by rw [← hgb]; ring
  have hba : b < 2 * a := by
    apply (Nat.mul_lt_mul_left hg).mp
    calc
      g * b = m := hgb
      _ < 2 * n := hmn
      _ = g * (2 * a) := by rw [← hga]; ring
  exact ⟨a, b, ha, hb, hcop, exclusivePeriod_eq_div_gcd_mul hns hms, hab, hba⟩

/-- A factor split of r, with a common factor that puts both reconstructed
returns in the already-proved retained set. -/
noncomputable def factorWindow (T r : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (r.divisorsAntidiagonal.product (Finset.Icc 1 T)).filter fun data =>
    data.1.1.Coprime data.1.2 ∧ data.1.1 ≠ data.1.2 ∧
      data.2 * data.1.1 ∈ projectionWindow T ∧
      data.2 * data.1.2 ∈ projectionWindow T

private def splitResidualPair (pair : Σ _ : ℕ, ℕ) : (ℕ × ℕ) × ℕ :=
  ((pair.1 / pair.1.gcd pair.2, pair.2 / pair.1.gcd pair.2), pair.1.gcd pair.2)

private def joinResidualPair (data : (ℕ × ℕ) × ℕ) : Σ _ : ℕ, ℕ :=
  ⟨data.2 * data.1.1, data.2 * data.1.2⟩

private theorem join_split_residual (pair : Σ _ : ℕ, ℕ) :
    joinResidualPair (splitResidualPair pair) = pair := by
  rcases pair with ⟨n, m⟩
  have hn : n.gcd m * (n / n.gcd m) = n := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hm : n.gcd m * (m / n.gcd m) = m := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  simp only [joinResidualPair, splitResidualPair, hn, hm]

private theorem split_join_residual (data : (ℕ × ℕ) × ℕ)
    (hg : 0 < data.2) (hcop : data.1.1.Coprime data.1.2) :
    splitResidualPair (joinResidualPair data) = data := by
  rcases data with ⟨⟨a, b⟩, g⟩
  have hc : (g * a).gcd (g * b) = g := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  simp only [joinResidualPair, splitResidualPair, hc,
    Nat.mul_div_cancel_left _ hg]

private theorem split_residual_mem {T r : ℕ} (pair : Σ _ : ℕ, ℕ)
    (hp : pair ∈ (residualPairs T).filter
      (fun pair => exclusivePeriod pair.1 pair.2 = r)) :
    splitResidualPair pair ∈ factorWindow T r := by
  rcases pair with ⟨n, m⟩
  obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hn, hm⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
  dsimp only at hn hm hne hr
  have hns : Squarefree n := (Finset.mem_filter.mp hn).2.2
  have hms : Squarefree m := (Finset.mem_filter.mp hm).2.2
  have hg : 0 < n.gcd m := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hms.ne_zero)
  have hng : n.gcd m * (n / n.gcd m) = n := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hmg : n.gcd m * (m / n.gcd m) = m := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have hgT : n.gcd m ≤ T :=
    (Nat.le_of_dvd (projectionWindow_pos hn) (Nat.gcd_dvd_left n m)).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  have hab : n / n.gcd m ≠ m / n.gcd m := by
    intro h
    apply hne
    calc
      m = n.gcd m * (m / n.gcd m) := hmg.symm
      _ = n.gcd m * (n / n.gcd m) := by rw [h]
      _ = n := hng
  have hr0 : r ≠ 0 := hr ▸ (exclusivePeriod_squarefree n m).ne_zero
  have hrprod : (n / n.gcd m) * (m / n.gcd m) = r :=
    (exclusivePeriod_eq_div_gcd_mul hns hms).symm.trans hr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hrprod, hr0⟩,
      Finset.mem_Icc.mpr ⟨hg, hgT⟩⟩, ?_⟩
  change (n / n.gcd m).Coprime (m / n.gcd m) ∧
    n / n.gcd m ≠ m / n.gcd m ∧
      n.gcd m * (n / n.gcd m) ∈ projectionWindow T ∧
      n.gcd m * (m / n.gcd m) ∈ projectionWindow T
  rw [hng, hmg]
  exact ⟨Nat.coprime_div_gcd_div_gcd hg, hab, hn, hm⟩

private theorem join_residual_mem {T r : ℕ} (data : (ℕ × ℕ) × ℕ)
    (hd : data ∈ factorWindow T r) :
    joinResidualPair data ∈ (residualPairs T).filter
      (fun pair => exclusivePeriod pair.1 pair.2 = r) := by
  rcases data with ⟨⟨a, b⟩, g⟩
  obtain ⟨hprod, hcop, hne, hn, hm⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr, hgI⟩ := Finset.mem_product.mp hprod
  have hg : 0 < g := (Finset.mem_Icc.mp hgI).1
  have hc : (g * a).gcd (g * b) = g := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  have hne' : g * b ≠ g * a := by
    intro h
    exact hne (Nat.eq_of_mul_eq_mul_left hg h.symm)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_sigma.mpr ⟨hn, Finset.mem_erase.mpr ⟨hne', hm⟩⟩, ?_⟩
  change exclusivePeriod (g * a) (g * b) = r
  rw [exclusivePeriod_eq_div_gcd_mul (Finset.mem_filter.mp hn).2.2
    (Finset.mem_filter.mp hm).2.2, hc, Nat.mul_div_cancel_left _ hg,
    Nat.mul_div_cancel_left _ hg]
  exact (Nat.mem_divisorsAntidiagonal.mp hr).1

/-- Exact multiplicity formula: choose a coprime factor split of the
remaining cycle, then its common constituent. No pair is lost or duplicated. -/
theorem periodMultiplicity_eq_factorWindow (T r : ℕ) :
    periodMultiplicity T r = (factorWindow T r).card := by
  unfold periodMultiplicity
  apply Finset.card_nbij' splitResidualPair joinResidualPair
  · intro pair hp
    exact split_residual_mem pair hp
  · intro data hd
    exact join_residual_mem data hd
  · intro pair _
    exact join_split_residual pair
  · intro data hd
    have hg := (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hd).1).2).1
    exact split_join_residual data hg (Finset.mem_filter.mp hd).2.1

/-- Each fixed remaining cycle has at most linearly many occurrences. The
constant depends on that cycle's factor splits and is not uniform over r. -/
theorem periodMultiplicity_le (T r : ℕ) :
    periodMultiplicity T r ≤ r.divisorsAntidiagonal.card * T := by
  rw [periodMultiplicity_eq_factorWindow]
  calc
    (factorWindow T r).card ≤
        (r.divisorsAntidiagonal.product (Finset.Icc 1 T)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = r.divisorsAntidiagonal.card * T := by simp

/-- Every fixed cycle contribution satisfies a linear bound by itself. -/
theorem abs_period_contribution_le (T r : ℕ) :
    |(periodMultiplicity T r : ℝ) * (spin r : ℝ)| ≤
      (r.divisorsAntidiagonal.card : ℝ) * T := by
  have hs : |(spin r : ℝ)| ≤ 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num [spin, births]
    · rw [spin_eq_moebius r hr]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (periodMultiplicity T r : ℝ) * |(spin r : ℝ)| ≤
        (periodMultiplicity T r : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = periodMultiplicity T r := by ring
    _ ≤ (r.divisorsAntidiagonal.card : ℝ) * T := by
      exact_mod_cast periodMultiplicity_le T r

/-- The whole contribution of any fixed finite family is already controlled.
The family-dependent constant is displayed instead of silently made uniform. -/
theorem abs_finite_period_contribution_le (S : Finset ℕ) (T : ℕ) :
    |∑ r ∈ S, (periodMultiplicity T r : ℝ) * (spin r : ℝ)| ≤
      (∑ r ∈ S, (r.divisorsAntidiagonal.card : ℝ)) * T := by
  calc
    _ ≤ ∑ r ∈ S, |(periodMultiplicity T r : ℝ) * (spin r : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, (r.divisorsAntidiagonal.card : ℝ) * T :=
      Finset.sum_le_sum (fun r _ => abs_period_contribution_le T r)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem card_factor_splits_le (r : ℕ) : r.divisorsAntidiagonal.card ≤ r := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]
  exact Nat.card_divisors_le_self r

/-- All cycles below K contribute at most T K^2, without any cancellation
assumption. K may depend on the endpoint when this estimate is applied. -/
theorem abs_small_period_contribution_le (T K : ℕ) :
    |∑ r ∈ residualPeriods T ∩ Finset.range K,
      (periodMultiplicity T r : ℝ) * (spin r : ℝ)| ≤ (T : ℝ) * (K : ℝ) ^ 2 := by
  let S := residualPeriods T ∩ Finset.range K
  have hcard : S.card ≤ K := by
    calc
      S.card ≤ (Finset.range K).card := Finset.card_le_card Finset.inter_subset_right
      _ = K := Finset.card_range K
  have hsum : (∑ r ∈ S, (r.divisorsAntidiagonal.card : ℝ)) ≤ (K : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _r ∈ S, (K : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrK : r < K := Finset.mem_range.mp (Finset.mem_inter.mp hr).2
        exact_mod_cast (card_factor_splits_le r).trans hrK.le
      _ = (S.card : ℝ) * K := by simp
      _ ≤ (K : ℝ) * K := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcard) (Nat.cast_nonneg K)
      _ = (K : ℝ) ^ 2 := by ring
  calc
    _ ≤ (∑ r ∈ S, (r.divisorsAntidiagonal.card : ℝ)) * T :=
      abs_finite_period_contribution_le S T
    _ ≤ (K : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg T)
    _ = (T : ℝ) * (K : ℝ) ^ 2 := by ring

noncomputable def largeCycleRemainder (K T : ℕ) : ℝ :=
  ∑ r ∈ residualPeriods T \ Finset.range K,
    (periodMultiplicity T r : ℝ) * (spin r : ℝ)

/-- The effect of dropping all shorter composition cycles is bounded in
both directions, so it can be absorbed without strengthening the RH target. -/
theorem abs_crossProjection_sub_largeCycleRemainder_le (T K : ℕ) :
    |crossProjection T - largeCycleRemainder K T| ≤ (T : ℝ) * (K : ℝ) ^ 2 := by
  rw [crossProjection_eq_grouped_periods, largeCycleRemainder,
    ← Finset.sum_inter_add_sum_sdiff (residualPeriods T) (Finset.range K)]
  rw [add_sub_cancel_right]
  exact abs_small_period_contribution_le T K

end N

namespace FTNExpressions

/-- The large-period remainder uses the same native cycle positions as the
full remainder, with only the already-controlled shorter cycles removed. -/
theorem largeCycleRemainder_eq_native (K T : ℕ) :
    N.largeCycleRemainder K T =
      ∑ r ∈ N.residualPeriods T \ Finset.range K,
        (N.periodMultiplicity T r : ℝ) *
          (∑ a ∈ (Finset.range r).filter (fun a => a.Coprime r),
            (ε ^ (((a : ℝ) / r) · τ)).position).re := by
  unfold N.largeCycleRemainder
  apply Finset.sum_congr rfl
  intro r hr
  rw [spin_eq_native_cycle (Nat.pos_of_ne_zero
    (N.residualPeriods_properties (Finset.mem_sdiff.mp hr).1).1.ne_zero)]

end FTNExpressions

#print axioms N.exclusivePeriod_eq_div_gcd_mul
#print axioms N.residualPeriods_balanced
#print axioms N.periodMultiplicity_eq_factorWindow
#print axioms N.periodMultiplicity_le
#print axioms N.abs_finite_period_contribution_le
#print axioms N.abs_small_period_contribution_le
#print axioms N.abs_crossProjection_sub_largeCycleRemainder_le
#print axioms FTNExpressions.largeCycleRemainder_eq_native
