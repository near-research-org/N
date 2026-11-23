import FTNExpressions
import SpinProjection

/-!
A continuous polynomial of the actual prime phases recovers the unchanged
origin observation at ε ticks. This does not identify its continuous integral
with the old RH primitive. It supplies a phase-based construction for checking
that remaining correspondence, without treating the prime spin as ±1 or 0.
-/

namespace N

noncomputable def phaseMean (m : ℕ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range m, z ^ k) / m

theorem continuous_phaseMean (m : ℕ) : Continuous (phaseMean m) := by
  unfold phaseMean
  fun_prop

open Classical in
theorem phaseMean_at_root {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ^ m = 1) :
    phaseMean m z = if z = 1 then 1 else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases h1 : z = 1
  · simp [phaseMean, h1, hm0]
  · have hs : (∑ k ∈ Finset.range m, z ^ k) = 0 := by
      have h := geom_sum_mul z m
      rw [hz, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)
    simp [phaseMean, hs, h1]

theorem ball_nat_pow_period {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ball m (n : ℝ) ^ m = 1 := by
  have hζ : IsPrimitiveRoot (Projection.step m) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  rw [← Projection.step_pow, ← pow_mul, Nat.mul_comm n m, pow_mul,
    hζ.pow_eq_one, one_pow]

open Classical in
theorem phaseMean_ball_nat {m : ℕ} (hm : 0 < m) (n : ℕ) :
    phaseMean m (ball m (n : ℝ)) = if m ∣ n then 1 else 0 := by
  have h := phaseMean_at_root hm (ball_nat_pow_period hm n)
  change phaseMean m (ball m (n : ℝ)) = if Home m (n : ℝ) then 1 else 0 at h
  simpa only [home_iff hm n] using h

end N

namespace FTNExpressions

noncomputable def primeOriginKernel (p : PrimeBase) (t : ℝ) : ℂ :=
  N.phaseMean p.val (p ^ (t · τ)).position

noncomputable def secondLapKernel (p : PrimeBase) (t : ℝ) : ℂ :=
  N.phaseMean (p.val ^ 2) (p ^ ((t / p.val) · τ)).position

theorem secondLap_position (p : PrimeBase) (t : ℝ) :
    (p ^ ((t / p.val) · τ)).position = N.ball (p.val ^ 2) t := by
  change N.ball p.val (t / p.val) = _
  unfold N.ball
  congr 1
  push_cast
  simp only [div_eq_mul_inv, pow_two]
  ring

theorem continuous_primeOriginKernel (p : PrimeBase) :
    Continuous (primeOriginKernel p) := by
  have hc : Continuous (fun t : ℝ => (p ^ (t · τ)).position) :=
    continuous_iff_continuousAt.mpr (fun t => (position_derivative (.prime p) t).continuousAt)
  exact (N.continuous_phaseMean p.val).comp hc

theorem continuous_secondLapKernel (p : PrimeBase) :
    Continuous (secondLapKernel p) := by
  have hc : Continuous (fun t : ℝ => (p ^ (t · τ)).position) :=
    continuous_iff_continuousAt.mpr (fun t => (position_derivative (.prime p) t).continuousAt)
  exact (N.continuous_phaseMean (p.val ^ 2)).comp
    (hc.comp (continuous_id.div_const (p.val : ℝ)))

open Classical in
theorem primeOriginKernel_nat (p : PrimeBase) (n : ℕ) :
    primeOriginKernel p n = if p.val ∣ n then 1 else 0 :=
  N.phaseMean_ball_nat p.property.pos n

open Classical in
theorem secondLapKernel_nat (p : PrimeBase) (n : ℕ) :
    secondLapKernel p n = if p.val ^ 2 ∣ n then 1 else 0 := by
  unfold secondLapKernel
  rw [secondLap_position]
  exact N.phaseMean_ball_nat (pow_pos p.property.pos 2) n

/-- A continuous derived field. It is not the prime spin or the origin predicate. -/
noncomputable def localFromPhases (p : PrimeBase) (t : ℝ) : ℂ :=
  1 - 2 * primeOriginKernel p t + secondLapKernel p t

theorem continuous_localFromPhases (p : PrimeBase) :
    Continuous (localFromPhases p) :=
  (continuous_const.sub (continuous_const.mul (continuous_primeOriginKernel p))).add
    (continuous_secondLapKernel p)

/-- The comparison is at ε ticks; no equality away from those ticks is asserted. -/
theorem localFromPhases_nat (p : PrimeBase) (n : ℕ) :
    localFromPhases p n = (N.arrow p.val n : ℂ) := by
  unfold localFromPhases
  rw [primeOriginKernel_nat, secondLapKernel_nat, N.arrow_eq_localArrow p.property.pos]
  unfold N.localArrow
  by_cases h2 : p.val ^ 2 ∣ n
  case pos =>
    have h1 : p.val ∣ n := (dvd_pow_self p.val two_ne_zero).trans h2
    norm_num [h1, h2]
  case neg =>
    by_cases h1 : p.val ∣ n <;> norm_num [h1, h2]

/-- A fixed finite view of ε's prime family. The input trajectories remain
continuous; the agreement with the core rule is proved below only at ε ticks. -/
noncomputable def finiteFromPhases (R : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ (N.births R).attach,
    localFromPhases ⟨p.val, (N.mem_births.mp p.property).2⟩ t

theorem continuous_finiteFromPhases (R : ℕ) :
    Continuous (finiteFromPhases R) := by
  unfold finiteFromPhases
  exact continuous_finsetProd _ (fun p _ => continuous_localFromPhases _)

/-- Every positive ε tick up to the chosen horizon has precisely the original
readout. Extra primes in the fixed family contribute one there. -/
theorem finiteFromPhases_nat (R n : ℕ) (hn : 1 ≤ n) (hnR : n ≤ R) :
    finiteFromPhases R n = (N.spin n : ℂ) := by
  unfold finiteFromPhases
  simp only [localFromPhases_nat]
  change (∏ p ∈ (N.births R).attach, (N.arrow p.val n : ℂ)) = (N.spin n : ℂ)
  rw [Finset.prod_attach (N.births R) (fun p : ℕ => (N.arrow p n : ℂ))]
  unfold N.spin
  push_cast
  symm
  apply Finset.prod_subset
  case h =>
    intro p hp
    obtain ⟨hpn, hpPrime⟩ := N.mem_births.mp hp
    exact N.mem_births.mpr ⟨hpn.trans hnR, hpPrime⟩
  case hf =>
    intro p hpR hpn
    have hpPrime := (N.mem_births.mp hpR).2
    have hnot : ¬ N.Home p (n : ℝ) := by
      rw [N.home_iff hpPrime.pos n]
      intro hd
      exact hpn (N.mem_births.mpr ⟨Nat.le_of_dvd hn hd, hpPrime⟩)
    simp [N.arrow, hnot]

end FTNExpressions

#print axioms N.phaseMean_at_root
#print axioms N.phaseMean_ball_nat
#print axioms FTNExpressions.secondLap_position
#print axioms FTNExpressions.continuous_localFromPhases
#print axioms FTNExpressions.localFromPhases_nat
#print axioms FTNExpressions.continuous_finiteFromPhases
#print axioms FTNExpressions.finiteFromPhases_nat
