import FTNSyntaxSemantics
import PairProjection

/-!
# Audit of continuous-time origin observations

The user defines ε as the common normalization and composition by origin
meetings. This file does not introduce a replacement FTN integral. It checks
one proposed identification with the ordinary duration integral used in the
existing RH proof. It keeps the finite base family unchanged and compares
observations at their actual real time with the interval-held observations
used by `spinAt`. Their ordinary primitives, and hence their squared values, differ.
For the exact `N.integral` implementation, no primitive witness exists for the
instantaneous source: it takes the default-zero branch instead.

The countability proof concerns the unchanged `Home` definition. It does not
replace integration with counting measure or assert that the user's ε-integral
is an integral of event indicators. All results below are closed theorems.
-/

namespace N
open Set Filter MeasureTheory

theorem origin_times_countable {p : ℕ} (hp : 0 < p) :
    Set.Countable {t : ℝ | Home p t} := by
  refine (Set.countable_range (fun k : ℤ => (p : ℝ) * k)).mono ?_
  intro t ht
  obtain ⟨k, hk⟩ := (ball_eq_one_iff hp t).mp ht
  exact ⟨k, hk.symm⟩

theorem arrow_ae_one {p : ℕ} (hp : 0 < p) :
    (fun t : ℝ => (arrow p t : ℝ)) =ᵐ[volume] (fun _ => 1) := by
  have hz : volume {t : ℝ | Home p t} = 0 := (origin_times_countable hp).measure_zero volume
  have hn : ∀ᵐ t : ℝ ∂volume, ¬ Home p t := by
    apply ae_iff.mpr
    simpa using hz
  filter_upwards [hn] with t ht
  simp [arrow, ht]

theorem integral_arrow_eq_time {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, (arrow p x : ℝ)) = t := by
  have h := intervalIntegral.integral_congr_ae
    (a := (0 : ℝ)) (b := t) (μ := volume) (f := fun x => (arrow p x : ℝ))
    (g := fun _ => (1 : ℝ)) (by
      filter_upwards [arrow_ae_one hp] with x hx
      exact fun _ => hx)
  simpa using h

/-- Audit variant: the same finite family as `spinAt`, read at the actual real time.
This definition does not prescribe the user's ε-integral. -/
noncomputable def currentOriginReading (t : ℝ) : ℝ :=
  ∏ p ∈ births (⌊t⌋₊ + 1), (arrow p t : ℝ)

theorem currentOriginReading_ae_one :
    currentOriginReading =ᵐ[volume] (fun _ => (1 : ℝ)) := by
  have hall : ∀ᵐ t : ℝ ∂volume, ∀ p : ℕ, 0 < p → (arrow p t : ℝ) = 1 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : 0 < p
    · filter_upwards [arrow_ae_one hp] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall (fun _ h => (hp h).elim)
  filter_upwards [hall] with t ht
  unfold currentOriginReading
  apply Finset.prod_eq_one
  intro p hp
  exact ht p (mem_births.mp hp).2.pos

theorem ordinary_integral_currentOriginReading (t : ℝ) :
    (∫ x in (0 : ℝ)..t, currentOriginReading x) = t := by
  have h := intervalIntegral.integral_congr_ae
    (a := (0 : ℝ)) (b := t) (μ := volume) (f := currentOriginReading)
    (g := fun _ => (1 : ℝ)) (by
      filter_upwards [currentOriginReading_ae_one] with x hx
      exact fun _ => hx)
  simpa using h

theorem force_two_eq_zero : force (2 : ℝ) = 0 := by
  have h1 : spin 1 = 1 := by rw [spin_eq_moebius 1 (by omega)]; simp
  have h2 : spin 2 = -1 := by
    rw [spin_eq_moebius 2 (by omega), ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have hs : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hn := force_nat 2
  norm_num [walk, hs, h1, h2] at hn
  exact hn

/-- Reading the origin rule at real time and applying ordinary duration integration
is not the primitive appearing in the RH proof. -/
theorem ordinary_origin_integral_ne_RH_primitive :
    (∫ x in (0 : ℝ)..2, currentOriginReading x) ≠ force 2 := by
  rw [ordinary_integral_currentOriginReading, force_two_eq_zero]
  norm_num

/-- The mismatch also occurs in the exact left-hand quantity of the RH hypothesis. -/
theorem ordinary_origin_pair_ne_RH_quantity :
    (∫ x in (0 : ℝ)..2, currentOriginReading x) ^ 2 ≠ pairProjection 2 := by
  have hp : pairProjection 2 = 0 := by
    rw [pairProjection_eq, ← force_nat]
    norm_num [force_two_eq_zero]
  rw [ordinary_integral_currentOriginReading, hp]
  norm_num

/-- The instantaneous observation at 2 differs from its value at almost every time. -/
theorem currentOriginReading_two : currentOriginReading 2 = -1 := by
  have hb : births 3 = ({2, 3} : Finset ℕ) := by
    ext p
    simp only [mem_births, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp3, hp⟩
      have hp2 := hp.two_le
      omega
    · rintro (rfl | rfl) <;> norm_num
  have h2 := arrow_eq_localArrow (by norm_num : 0 < (2 : ℕ)) 2
  have h3 := arrow_eq_localArrow (by norm_num : 0 < (3 : ℕ)) 2
  norm_num [localArrow] at h2 h3
  norm_num [currentOriginReading, hb, h2, h3]

theorem currentOriginReading_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable currentOriginReading volume a b := by
  exact (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) volume a b).congr_ae
    (ae_restrict_of_ae currentOriginReading_ae_one.symm)

/-- The exact primitive selector used by the RH code cannot accept this source.
Its almost-everywhere value forces a primitive of slope 1, while its value at 2
requires a different right derivative there. -/
theorem not_isIntegral_currentOriginReading :
    ¬ ∃ F : ℝ → ℝ, IsIntegral F currentOriginReading := by
  rintro ⟨F, hF⟩
  have hFt : ∀ t : ℝ, 0 ≤ t → F t = t := by
    intro t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      hF.2.1.continuousOn
      (fun x hx => hF.2.2 x hx.1.le)
      (currentOriginReading_intervalIntegrable 0 t)
    rw [ordinary_integral_currentOriginReading, hF.1, sub_zero] at h
    exact h.symm
  have hF2 : HasDerivWithinAt F (-1) (Ioi (2 : ℝ)) 2 := by
    simpa only [currentOriginReading_two] using hF.2.2 2 (by norm_num)
  have hId : HasDerivWithinAt F 1 (Ioi (2 : ℝ)) 2 := by
    apply (hasDerivAt_id (2 : ℝ)).hasDerivWithinAt.congr
    · intro x hx
      change (2 : ℝ) < x at hx
      exact hFt x (by linarith)
    · exact hFt 2 (by norm_num)
  have h := (derivative_eq hF2).symm.trans (derivative_eq hId)
  norm_num at h

/-- Zero here is the implementation's no-witness default, not a geometric integral. -/
theorem existing_integral_currentOriginReading_eq_zero (t : ℝ) :
    integral currentOriginReading t = 0 := by
  simp [integral, not_isIntegral_currentOriginReading]

theorem force_one_eq_one : force (1 : ℝ) = 1 := by
  have h1 : spin 1 = 1 := by rw [spin_eq_moebius 1 (by omega)]; simp
  have h := force_nat 1
  norm_num [walk, h1] at h
  exact h

theorem pairProjection_one : pairProjection 1 = 1 := by
  rw [pairProjection_eq, ← force_nat]
  norm_num [force_one_eq_one]

theorem pairProjection_two : pairProjection 2 = 0 := by
  rw [pairProjection_eq, ← force_nat]
  norm_num [force_two_eq_zero]

/-- The original RH quantity preserves cancellation: it can decrease as the
endpoint increases. Consequently it cannot be an unsigned cumulative length.
This does not rule out an integral retaining signed or vector cancellation. -/
theorem pairProjection_not_monotone : ¬ Monotone pairProjection := by
  intro h
  have h12 := h (show (1 : ℕ) ≤ 2 by decide)
  rw [pairProjection_one, pairProjection_two] at h12
  norm_num at h12

/-- Any proposed integral that only accumulates nonnegative length already
fails to represent the RH quantity at one of these two endpoints. -/
theorem monotone_quantity_mismatch {D : ℝ → ℝ}
    (hD : MonotoneOn D (Ici 0)) :
    D 1 ≠ pairProjection 1 ∨ D 2 ≠ pairProjection 2 := by
  by_contra h
  push Not at h
  have h12 := hD (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show (2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
  rw [h.1, h.2, pairProjection_one, pairProjection_two] at h12
  norm_num at h12

theorem existing_integral_currentOriginReading_ne_force :
    integral currentOriginReading 1 ≠ force 1 := by
  rw [existing_integral_currentOriginReading_eq_zero, force_one_eq_one]
  norm_num

/-- The primitive selector's default cannot be substituted into the RH quantity. -/
theorem existing_origin_pair_ne_RH_quantity :
    (integral currentOriginReading 1) ^ 2 ≠ pairProjection 1 := by
  have hp : pairProjection 1 = 1 := by
    rw [pairProjection_eq, ← force_nat]
    norm_num [force_one_eq_one]
  rw [existing_integral_currentOriginReading_eq_zero, hp]
  norm_num

end N
#print axioms N.origin_times_countable
#print axioms N.arrow_ae_one
#print axioms N.integral_arrow_eq_time
#print axioms N.currentOriginReading_ae_one
#print axioms N.ordinary_integral_currentOriginReading
#print axioms N.force_two_eq_zero
#print axioms N.ordinary_origin_integral_ne_RH_primitive

#print axioms N.ordinary_origin_pair_ne_RH_quantity

#print axioms N.currentOriginReading_two
#print axioms N.currentOriginReading_intervalIntegrable
#print axioms N.not_isIntegral_currentOriginReading
#print axioms N.existing_integral_currentOriginReading_eq_zero
#print axioms N.force_one_eq_one
#print axioms N.pairProjection_one
#print axioms N.pairProjection_two
#print axioms N.pairProjection_not_monotone
#print axioms N.monotone_quantity_mismatch
#print axioms N.existing_integral_currentOriginReading_ne_force

#print axioms N.existing_origin_pair_ne_RH_quantity
