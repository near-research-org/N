import FTNBaseCalculus
import OriginIntegralSemantics

/-!
Check the exact step in the saved explanation that removes a prime's origin
from a complete turn and obtains -1. Removing origin instants does not change
the continuous position integral. The -1 is instead a finite sum at ε ticks.
This is a comparison of two specified operations, not a definition of a new
FTN integral and not an impossibility claim about other constructions.
-/

namespace FTNExpressions
open Set Filter MeasureTheory

/-- Audit of deleting only the origin instants of the actual prime trajectory. -/
noncomputable def originDeletedPosition (p : PrimeBase) (t : ℝ) : ℂ := by
  classical
  exact if (p ^ (t · τ)).atOrigin then 0 else (p ^ (t · τ)).position

theorem originDeletedPosition_ae (p : PrimeBase) :
    originDeletedPosition p =ᵐ[volume] (fun t => (p ^ (t · τ)).position) := by
  have hz : volume {t : ℝ | (p ^ (t · τ)).atOrigin} = 0 :=
    (N.origin_times_countable p.property.pos).measure_zero volume
  have hn : ∀ᵐ t : ℝ ∂volume, ¬ (p ^ (t · τ)).atOrigin := by
    apply ae_iff.mpr
    simpa using hz
  filter_upwards [hn] with t ht
  simp [originDeletedPosition, ht]

/-- For every endpoint, deleting the origin instants leaves the continuous
position integral unchanged. -/
theorem integral_originDeletedPosition (p : PrimeBase) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, originDeletedPosition p x) =
      ∫ x in (0 : ℝ)..t, (p ^ (x · τ)).position := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [originDeletedPosition_ae p] with x hx
  exact fun _ => hx

/-- The complete prime turn still cancels exactly after removing the origin. -/
theorem complete_turn_without_origin (p : PrimeBase) :
    (∫ t in (0 : ℝ)..(p.val : ℝ), originDeletedPosition p t) = 0 := by
  rw [integral_originDeletedPosition]
  apply (integral_prime_position_eq_zero_iff p p.val).mpr
  exact (prime_origin p p.val).mpr (dvd_refl _)

/-- The -1 in the saved explanation is the ε-tick sample sum. This theorem
does not call that finite sum a continuous integral. -/
theorem prime_tick_samples_without_origin (p : PrimeBase) :
    (∑ a ∈ (Finset.range p.val).erase 0,
      (p ^ ((a : ℝ) · τ)).position) = -1 := by
  change (∑ a ∈ (Finset.range p.val).erase 0, N.ball p.val (a : ℝ)) = -1
  have h0 : 0 ∈ Finset.range p.val := Finset.mem_range.mpr p.property.pos
  have hlap := N.Projection.lap_sum p.val p.property.pos
  simp only [p.property.ne_one, ite_false] at hlap
  have h := Finset.sum_erase_add (s := Finset.range p.val)
    (f := fun a => N.ball p.val (a : ℝ)) h0
  rw [hlap] at h
  simpa [N.ball] using (eq_neg_of_add_eq_zero_left h)

/-- Exact discrepancy, for every prime base, at the step where the saved
explanation moved from continuous cancellation to a tick-sample leftover. -/
theorem continuous_origin_deletion_ne_tick_samples (p : PrimeBase) :
    (∫ t in (0 : ℝ)..(p.val : ℝ), originDeletedPosition p t) ≠
      ∑ a ∈ (Finset.range p.val).erase 0, (p ^ ((a : ℝ) · τ)).position := by
  rw [complete_turn_without_origin, prime_tick_samples_without_origin]
  norm_num

end FTNExpressions

#print axioms FTNExpressions.originDeletedPosition_ae
#print axioms FTNExpressions.integral_originDeletedPosition
#print axioms FTNExpressions.complete_turn_without_origin
#print axioms FTNExpressions.prime_tick_samples_without_origin
#print axioms FTNExpressions.continuous_origin_deletion_ne_tick_samples
