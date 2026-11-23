import ContinuousOriginKernel
import ProjectionCross

/-!
Exact ordinary-integral conversion for a continuously differentiable phase
field. The correction uses the remainder within an epsilon unit interval.
This is a derived identity, not a definition of origin composition and not an
instance of the native angular integral. In particular, it must not be hidden
under the unmodified notation for integrating a prime spin.
-/

open scoped ContDiff

namespace ContinuousPhaseAudit
open MeasureTheory Set

noncomputable def epsilonRemainder (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

noncomputable def returnCorrected (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t + epsilonRemainder t • deriv A t

theorem epsilonRemainder_on_unit_interval (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (n : ℝ) (n + 1)) :
    epsilonRemainder t = t - n := by
  unfold epsilonRemainder
  rw [Nat.floor_eq_on_Ico n t ⟨ht.1.le, ht.2⟩]

theorem intervalIntegrable_returnCorrected_unit {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (n : ℕ) :
    IntervalIntegrable (returnCorrected A) volume (n : ℝ) (n + 1) := by
  have hc : Continuous (fun t : ℝ => A t + (t - n) • deriv A t) :=
    hA.continuous.add ((continuous_id.sub continuous_const).smul hA.continuous_deriv_one)
  apply (hc.intervalIntegrable (n : ℝ) (n + 1)).congr_uIoo
  rw [uIoo_of_le (by linarith : (n : ℝ) ≤ n + 1)]
  intro t ht
  simp only [returnCorrected, epsilonRemainder_on_unit_interval n ht]

theorem integral_returnCorrected_unit {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (n : ℕ) :
    (∫ t in (n : ℝ)..(n + 1), returnCorrected A t) = A (n + 1) := by
  have heq : (∫ t in (n : ℝ)..(n + 1), returnCorrected A t) =
      ∫ t in (n : ℝ)..(n + 1), A t + (t - n) • deriv A t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro t ht
    simp only [returnCorrected, epsilonRemainder_on_unit_interval n ht]
  rw [heq]
  have hd (t : ℝ) :
      HasDerivAt (fun t : ℝ => (t - n) • A t)
        (A t + (t - n) • deriv A t) t := by
    simpa only [one_smul, id_eq, Pi.smul_apply, add_comm] using!
      ((hasDerivAt_id t).sub_const (n : ℝ)).smul
        ((hA.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  have hc : Continuous (fun t : ℝ => A t + (t - n) • deriv A t) :=
    hA.continuous.add ((continuous_id.sub continuous_const).smul hA.continuous_deriv_one)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable (n : ℝ) (n + 1))

theorem integral_returnCorrected {A : ℝ → ℂ} (hA : ContDiff ℝ 1 A) (N : ℕ) :
    (∫ t in (0 : ℝ)..(N : ℝ), returnCorrected A t) =
      ∑ n ∈ Finset.range N, A ((n : ℝ) + 1) := by
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun n : ℕ => (n : ℝ)) (n := N) (f := returnCorrected A)
    (fun n _ => by simpa using intervalIntegrable_returnCorrected_unit hA n)
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro n _
  exact integral_returnCorrected_unit hA n

theorem intervalIntegrable_returnCorrected {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (N : ℕ) :
    IntervalIntegrable (returnCorrected A) volume 0 (N : ℝ) := by
  simpa using IntervalIntegrable.trans_iterate
    (a := fun n : ℕ => (n : ℝ)) (n := N)
    (fun n _ => by simpa using intervalIntegrable_returnCorrected_unit hA n)

/-- The correction is an explicit integral. It is not dropped when converting
the original epsilon-return data to an ordinary continuous-time integral. -/
theorem integral_returnCorrected_split {A : ℝ → ℂ} (hA : ContDiff ℝ 1 A) (N : ℕ) :
    (∫ t in (0 : ℝ)..(N : ℝ), returnCorrected A t) =
      (∫ t in (0 : ℝ)..(N : ℝ), A t) +
      ∫ t in (0 : ℝ)..(N : ℝ), epsilonRemainder t • deriv A t := by
  have hAint := hA.continuous.intervalIntegrable (μ := volume) (0 : ℝ) (N : ℝ)
  have hcorr : IntervalIntegrable (fun t => epsilonRemainder t • deriv A t)
      volume 0 (N : ℝ) := by
    simpa only [returnCorrected, add_sub_cancel_left] using
      (intervalIntegrable_returnCorrected hA N).sub hAint
  exact intervalIntegral.integral_add hAint hcorr

end ContinuousPhaseAudit

namespace FTNExpressions

theorem contDiff_prime_position (p : PrimeBase) :
    ContDiff ℝ ∞ (fun t : ℝ => (p ^ (t · τ)).position) := by
  change ContDiff ℝ ∞ (N.ball p.val)
  unfold N.ball
  have hr : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

theorem contDiff_primeOriginKernel (p : PrimeBase) :
    ContDiff ℝ ∞ (primeOriginKernel p) := by
  have hp := contDiff_prime_position p
  unfold primeOriginKernel N.phaseMean
  fun_prop

theorem contDiff_secondLapKernel (p : PrimeBase) :
    ContDiff ℝ ∞ (secondLapKernel p) := by
  have hp := (contDiff_prime_position p).comp
    (contDiff_id.div_const (p.val : ℝ))
  unfold secondLapKernel N.phaseMean
  fun_prop

theorem contDiff_localFromPhases (p : PrimeBase) :
    ContDiff ℝ ∞ (localFromPhases p) := by
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_primeOriginKernel p))).add
    (contDiff_secondLapKernel p)

theorem contDiff_finiteFromPhases (R : ℕ) :
    ContDiff ℝ ∞ (finiteFromPhases R) := by
  unfold finiteFromPhases
  apply contDiff_prod
  intro p _
  exact contDiff_localFromPhases _

/-- Exact conversion to the unchanged core walk. The extra derivative term is
part of the integrand; tick agreement does not justify removing it. -/
theorem integral_returnCorrected_finiteFromPhases (R T : ℕ) (hNR : T ≤ R) :
    (∫ t in (0 : ℝ)..(T : ℝ),
      ContinuousPhaseAudit.returnCorrected (finiteFromPhases R) t) = (N.walk T : ℂ) := by
  rw [ContinuousPhaseAudit.integral_returnCorrected
    ((contDiff_finiteFromPhases R).of_le (by norm_num))]
  have hsum : (∑ n ∈ Finset.range T, finiteFromPhases R ((n : ℝ) + 1)) =
      ∑ n ∈ Finset.range T, (N.spin (n + 1) : ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnN : n + 1 ≤ T := Finset.mem_range.mp hn
    simpa using finiteFromPhases_nat R (n + 1) (by omega) (hnN.trans hNR)
  rw [hsum]
  have hw : ∑ n ∈ Finset.range T, N.spin (n + 1) = N.walk T := by
    clear hNR hsum R
    induction T with
    | zero => simp [N.walk]
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      unfold N.walk
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1)]
  exact_mod_cast hw

/-- Once the finite family contains the primes that can occur by the endpoint,
enlarging it changes neither this integral nor its correspondence to the core.
The endpoint remains the one physical time; R and S index finite families. -/
theorem integral_returnCorrected_independent_horizon (R S T : ℕ)
    (hTR : T ≤ R) (hTS : T ≤ S) :
    (∫ t in (0 : ℝ)..(T : ℝ),
      ContinuousPhaseAudit.returnCorrected (finiteFromPhases R) t) =
      ∫ t in (0 : ℝ)..(T : ℝ),
        ContinuousPhaseAudit.returnCorrected (finiteFromPhases S) t := by
  rw [integral_returnCorrected_finiteFromPhases R T hTR,
    integral_returnCorrected_finiteFromPhases S T hTS]

/-- Exact correspondence to the existing RH quantity, with the correction
visible in the integral rather than an assumed identification of quantities. -/
theorem pairProjection_eq_correctedPhaseIntegral (R T : ℕ) (hTR : T ≤ R) :
    N.pairProjection T = ‖∫ t in (0 : ℝ)..(T : ℝ),
      ContinuousPhaseAudit.returnCorrected (finiteFromPhases R) t‖ ^ 2 := by
  rw [integral_returnCorrected_finiteFromPhases R T hTR, N.pairProjection_eq,
    Complex.sq_norm]
  simp [pow_two]

/-- The previously proved diagonal removal is preserved exactly. -/
theorem crossProjection_eq_correctedPhaseIntegral (R T : ℕ) (hTR : T ≤ R) :
    N.crossProjection T =
      ‖∫ t in (0 : ℝ)..(T : ℝ),
        ContinuousPhaseAudit.returnCorrected (finiteFromPhases R) t‖ ^ 2 -
      (N.projectionWindow T).card := by
  rw [← pairProjection_eq_correctedPhaseIntegral R T hTR,
    N.pairProjection_split, N.diagonalProjection_eq_card]
  ring

end FTNExpressions

#print axioms ContinuousPhaseAudit.integral_returnCorrected
#print axioms FTNExpressions.contDiff_finiteFromPhases
#print axioms FTNExpressions.integral_returnCorrected_finiteFromPhases
#print axioms ContinuousPhaseAudit.integral_returnCorrected_split
#print axioms FTNExpressions.integral_returnCorrected_independent_horizon
#print axioms FTNExpressions.pairProjection_eq_correctedPhaseIntegral
#print axioms FTNExpressions.crossProjection_eq_correctedPhaseIntegral
