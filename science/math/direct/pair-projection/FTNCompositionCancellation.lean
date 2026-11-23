import FTNSelectedIntegral

/-! Derived exact cancellation inside the already narrowed integral.
The auxiliary integer w labels an existing composition period, not a new
base or motion law. Changing the origin conditions belonging to w twice
restores the initial squarefree configuration. If its rule contribution is
-1, this reverses the paired contribution. Only pairs that stay in the
original selected set are removed. -/
namespace FTNNative
open Finset
open scoped FTNSurfaceSyntax symmDiff

noncomputable def compositionSwitch (w n : ℕ) : ℕ := N.exclusivePeriod n w

noncomputable def compositionPairSwitch (w : ℕ) (pair : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ :=
  ⟨compositionSwitch w pair.1, pair.2⟩

/-- The switch changes precisely the prime origin conditions in w. -/
theorem compositionSwitch_origins (w n : ℕ) :
    primesAtOrigin (compositionSwitch w n) = primesAtOrigin n ∆ primesAtOrigin w := by
  simp only [primesAtOrigin_eq_primeFactors, compositionSwitch,
    N.exclusivePeriod_primeFactors, N.exclusivePrimes]

theorem compositionSwitch_twice (w n : ℕ) (hn : Squarefree n) :
    compositionSwitch w (compositionSwitch w n) = n := by
  change (∏ p ∈ (N.exclusivePeriod n w).primeFactors ∆ w.primeFactors, p) = n
  rw [N.exclusivePeriod_primeFactors]
  simp only [N.exclusivePrimes, symmDiff_symmDiff_cancel_right]
  exact Nat.prod_primeFactors_of_squarefree hn

theorem compositionSwitch_spin (w n : ℕ) (hw : Squarefree w)
    (hn : Squarefree n) (hneg : N.spin w = -1) :
    (N.spin (compositionSwitch w n) : ℝ) = -(N.spin n : ℝ) := by
  rw [compositionSwitch, ← N.blockProjection_eq_exclusivePeriod hn hw,
    N.blockProjection_eq (Nat.pos_of_ne_zero hn.ne_zero) (Nat.pos_of_ne_zero hw.ne_zero), hneg]
  simp

private theorem selected_squarefree {K t : ℕ} {pair : Σ _ : ℕ, ℕ}
    (h : pair ∈ longOriginPairs K t) : Squarefree pair.1 ∧ Squarefree pair.2 := by
  rw [longOriginPairs_eq] at h
  have hp := (mem_filter.mp h).1
  obtain ⟨hn, hm⟩ := mem_sigma.mp hp
  exact ⟨(mem_filter.mp hn).2.2, (mem_filter.mp (mem_erase.mp hm).2).2.2⟩

private theorem pairSwitch_twice (w : ℕ) {pair : Σ _ : ℕ, ℕ}
    (h : Squarefree pair.1) :
    compositionPairSwitch w (compositionPairSwitch w pair) = pair := by
  cases pair with
  | mk n m => simp only [compositionPairSwitch, compositionSwitch_twice w n h]

private theorem switch_reverses (w : ℕ) (hw : Squarefree w) (hneg : N.spin w = -1)
    {pair : Σ _ : ℕ, ℕ} (hn : Squarefree pair.1) (hm : Squarefree pair.2) :
    (N.spin (unmatchedReturnPeriod (compositionPairSwitch w pair).1
      (compositionPairSwitch w pair).2) : ℝ) =
      -(N.spin (unmatchedReturnPeriod pair.1 pair.2) : ℝ) := by
  have hs : Squarefree (compositionSwitch w pair.1) := N.exclusivePeriod_squarefree _ _
  simp only [compositionPairSwitch, unmatchedReturnPeriod_eq]
  rw [← N.blockProjection_eq_exclusivePeriod hs hm,
    ← N.blockProjection_eq_exclusivePeriod hn hm,
    N.blockProjection_eq (Nat.pos_of_ne_zero hs.ne_zero)
      (Nat.pos_of_ne_zero hm.ne_zero),
    N.blockProjection_eq (Nat.pos_of_ne_zero hn.ne_zero) (Nat.pos_of_ne_zero hm.ne_zero),
    compositionSwitch_spin w _ hw hn hneg]
  ring

noncomputable def switchBoundaryPairs (w K t : ℕ) : Finset (Σ _ : ℕ, ℕ) := by
  classical
  exact (longOriginPairs K t).filter (fun pair => compositionPairSwitch w pair ∉ longOriginPairs K t)

noncomputable def switchBoundaryDistance (w K t : ℕ) : Expression :=
  accumulateReturns (switchBoundaryPairs w K t).toList


/-- The cancellable interior has zero integral. Only configurations whose
partner leaves the current selected set remain. This is an exact identity. -/
theorem remainingDistance_eq_switchBoundary (w K t : ℕ)
    (hw : Squarefree w) (hneg : N.spin w = -1) :
    DistanceEq (remainingDistance K t) (switchBoundaryDistance w K t) := by
  classical
  let S := longOriginPairs K t
  let g := compositionPairSwitch w
  let f := fun pair : Σ _ : ℕ, ℕ =>
    (N.spin (unmatchedReturnPeriod pair.1 pair.2) : ℝ)
  have hinv (a) (ha : a ∈ S) : g (g a) = a :=
    pairSwitch_twice w (selected_squarefree ha).1
  have hflip (a) (ha : a ∈ S) : f (g a) = -f a :=
    switch_reverses w hw hneg (selected_squarefree ha).1 (selected_squarefree ha).2
  have hz : ∑ a ∈ S.filter (fun a => g a ∈ S), f a = 0 := by
    apply Finset.sum_involution (fun a _ => g a)
    · intro a ha
      rw [hflip a (mem_filter.mp ha).1]
      ring
    · intro a ha hne heq
      have h := hflip a (mem_filter.mp ha).1
      rw [heq] at h
      exact hne (by linarith)
    · intro a ha
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp ha).2, ?_⟩
      rw [hinv a (mem_filter.mp ha).1]
      exact (mem_filter.mp ha).1
    · intro a ha
      exact hinv a (mem_filter.mp ha).1
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun a => g a ∈ S) f
  rw [hz, zero_add] at hsplit
  unfold DistanceEq remainingDistance switchBoundaryDistance switchBoundaryPairs
  simp only [accumulateReturns_amount, Finset.sum_map_toList]
  exact hsplit.symm

/-- Exact link back to the integral from zero to the recorded endpoint. -/
theorem remainingIntegral_eq_switchBoundary (w K t : ℕ)
    (hw : Squarefree w) (hneg : N.spin w = -1) :
    DistanceEq (remainingAccumulation K (t+1)) (switchBoundaryDistance w K (t+1)) :=
  (remainingAccumulation_exact K (t+1) (by omega)).trans
    (remainingDistance_eq_switchBoundary w K (t+1) hw hneg)

/-- 165 labels the composition of the already-existing primes 3, 5, 11. -/
theorem composition165_squarefree : Squarefree (165 : ℕ) := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
  norm_num

theorem composition165_spin : N.spin 165 = -1 := by
  have h := core_sign_from_origins (n := 165) composition165_squarefree
  rw [primesAtOrigin_eq_primeFactors] at h
  have hp : Nat.primeFactors 165 = {3, 5, 11} := by norm_num [Nat.primeFactors]
  simpa [hp] using h

theorem composition165_switch_eleven : compositionSwitch 165 11 = 15 := by
  norm_num [compositionSwitch, N.exclusivePeriod, N.exclusivePrimes, Nat.primeFactors, Finset.symmDiff_def]
  decide

theorem composition165_switch_fifteen : compositionSwitch 165 15 = 11 := by
  norm_num [compositionSwitch, N.exclusivePeriod, N.exclusivePrimes, Nat.primeFactors, Finset.symmDiff_def]
  decide

theorem concrete_selected_pair : (⟨11, 13⟩ : Σ _ : ℕ, ℕ) ∈ longOriginPairs 100 20 := by
  have hs11 : Squarefree (11 : ℕ) := (by norm_num : Nat.Prime 11).squarefree
  have hs13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
  have hs15 : Squarefree (15 : ℕ) := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    norm_num
  rw [longOriginPairs_eq]
  simp only [mem_filter, N.residualPairs, mem_sigma, mem_erase,
    N.projectionWindow, mem_filter, mem_Icc]
  norm_num [hs11, hs13, hs15, N.exclusivePeriod, N.exclusivePrimes,
    Nat.primeFactors, Finset.symmDiff_def]
  decide

theorem concrete_selected_partner : (⟨15, 13⟩ : Σ _ : ℕ, ℕ) ∈ longOriginPairs 100 20 := by
  have hs11 : Squarefree (11 : ℕ) := (by norm_num : Nat.Prime 11).squarefree
  have hs13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
  have hs15 : Squarefree (15 : ℕ) := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    norm_num
  rw [longOriginPairs_eq]
  simp only [mem_filter, N.residualPairs, mem_sigma, mem_erase,
    N.projectionWindow, mem_filter, mem_Icc]
  norm_num [hs11, hs13, hs15, N.exclusivePeriod, N.exclusivePrimes,
    Nat.primeFactors, Finset.symmDiff_def]
  decide

theorem concrete_pair_removed : (⟨11, 13⟩ : Σ _ : ℕ, ℕ) ∉ switchBoundaryPairs 165 100 20 := by
  classical
  simp only [switchBoundaryPairs, mem_filter, not_and]
  intro _ h
  have hg : compositionPairSwitch 165 ⟨11, 13⟩ = ⟨15, 13⟩ := by
    simp [compositionPairSwitch, composition165_switch_eleven]
  rw [hg] at h
  exact h concrete_selected_partner

theorem remainingIntegral_eq_composition165_boundary (K t : ℕ) :
    DistanceEq (remainingAccumulation K (t+1)) (switchBoundaryDistance 165 K (t+1)) :=
  remainingIntegral_eq_switchBoundary 165 K t composition165_squarefree composition165_spin

/-- The same selected-angle source, restricted to the unpaired terms. -/
noncomputable def switchBoundaryDensity (w K t : ℕ) (x : ℝ) : ℝ :=
  ∑ pair ∈ switchBoundaryPairs w K t,
    selectedCycleDensity (unmatchedReturnPeriod pair.1 pair.2) x

/-- The unpaired terms as an integral from zero to the recorded endpoint.
The scale factor is the existing change of variable, not a new motion law. -/
noncomputable def switchBoundaryIntegral (w K t : ℕ) : Expression :=
  ε^((∫ u in (0 : ℝ)..(t : ℝ),
    (N.τ / (t : ℝ)) * switchBoundaryDensity w K t (u / (t : ℝ)))·τ)

private theorem switchBoundary_angular (w K t : ℕ) :
    N.τ * (∫ x in (0 : ℝ)..1, switchBoundaryDensity w K t x) =
      (switchBoundaryDistance w K t).epsilonAmount := by
  unfold switchBoundaryDensity switchBoundaryDistance
  rw [accumulateReturns_amount, Finset.sum_map_toList]
  rw [intervalIntegral.integral_finsetSum (fun pair _ => selectedCycleDensity_integrable _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pair _
  apply selectedCycleDensity_integral
  rw [unmatchedReturnPeriod_eq]
  exact Nat.pos_of_ne_zero (N.exclusivePeriod_squarefree pair.1 pair.2).ne_zero

theorem switchBoundaryIntegral_exact (w K t : ℕ) :
    DistanceEq (switchBoundaryIntegral w K (t+1)) (switchBoundaryDistance w K (t+1)) := by
  have ht0 : ((t+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold DistanceEq switchBoundaryIntegral
  rw [epsilon_amount, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ ht0]
  simp only [zero_div, div_self ht0, smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ ht0]
  exact switchBoundary_angular w K (t+1)

/-- Genuine endpoint-integral cancellation, not pointwise cancellation of
its density and not an equality of partial integrals during the sweep. -/
theorem remainingIntegral_eq_smallerIntegral (K t : ℕ) :
    DistanceEq (remainingAccumulation K (t+1)) (switchBoundaryIntegral 165 K (t+1)) :=
  (remainingIntegral_eq_composition165_boundary K t).trans
    (switchBoundaryIntegral_exact 165 K t).symm

end FTNNative
#print axioms FTNNative.compositionSwitch_twice
#print axioms FTNNative.compositionSwitch_spin

#print axioms FTNNative.remainingIntegral_eq_switchBoundary

#print axioms FTNNative.remainingIntegral_eq_composition165_boundary
#print axioms FTNNative.concrete_pair_removed

#print axioms FTNNative.remainingIntegral_eq_smallerIntegral
