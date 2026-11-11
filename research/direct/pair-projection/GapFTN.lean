import FTN
import FTNDirectPDE
import FTNGap
import FTNCoefficients
import FTNSpinCalculus
import FTNBaseIntegral
import FTNJointCycle
import PairProjection
import PrimeCancellation
import SharedTimeIntegral
import PrimeSpinIntegral
import ProjectionCross
import ContinuousPhaseIntegral
import FTNReturnStructure
import FTNDistanceAudit
import FTNPairReduction
import FTNMultiplicity
import FTNShortCycles
import FTNOriginCoefficient
import FTNCompositionNormalization
import FTNFamilyIntegral
import FTNPrimeInteractions
import FTNRuleCoordinates
import FTNRemainingDistance
import FTNSelectedIntegral
import FTNReferenceRemainder

/-!
# The RH target, reduced to two equalities on one integral of FTN.lean's sway

The final unconditional target below uses FTNGap.RH_iff_gap. Its single open
obligation is a pair of equalities between first derivatives, displayed in
the power form, for the integral of the sway over the log clock
(FTNSwayPDE.swayIntegral) read after ball 1 has turned back a further
fraction of a turn:

                  ε^(v·τ)     ε^(w·τ)     ε^(x·τ)
    read at:      ε^(0·τ)     ε^((1/4)·τ) ε^((3/4)·τ)
    changing t:   ε^(a·τ)     ε^(b·τ)     ε^(e·τ)
    changing u:   ε^(c·τ)     ε^(d·τ)

    ε^(c·τ) = ε^(e·τ)         ε^(d·τ) = ε^(a·τ)

In words: changing u gives the same derivative as changing t, read three
quarters of a turn further on. No amount is reversed. The first two readings
have one joint derivative at the pair. The equalities must hold at every pair
with 0 < t, τ·t ≤ 1/2 (τ the number 2π) and 0 ≤ u. Three orderings remain,
only to say where t and u range. The same statement with a reversed amount
and no third reading is FTNGap.RH_iff_ratePairGap.

What this is and is not. The statement is about the integral itself: nothing
is extended and no other function appears. But the equalities are not the
hard part. If the integral exists at some smaller t it obeys them at t
(FTNGap.equalities_of_exists_below); they can fail only at the one value of
t where existence starts (FTNGap.edge_of_not_equalities). So this goal is the
same statement as "the integral exists for every positive t"
(FTNGap.RH_iff_integral_exists). It is all of RH, not a smaller piece, and
none of the pair-projection calculations below reduces it. The same gap as
one equation with second derivatives is FTNGap.RH_iff_oneEquationGap.
Plain-language statement: research/direct/continuation-audit/FTN-gap-PDE.txt.

The earlier target, FTNDirectPDE.RH_iff_direct_PDE, wrapped the real and
imaginary parts of a complex variable in power expressions. It is the same
mathematics and remains proved, but it is no longer the stated gap.

The comparison derivations below are preserved historical calculations.
Their earlier unconditional target is retained in Git at b04e95b.

## Historical comparison route

Current status: the final coefficient calculation and target below use
FTNNative and the confirmed coefficient normalization. Earlier FTNExpressions
lemmas are retained as historical backend derivations; their position-preserving
normalization and expression-order notation are not the confirmed FTN syntax.
The final target remains a backend inequality, not a completed FTN gap statement.
The following older notes describe those retained derivations.

Both sides of the final goal use the retained epsilon coefficient directly.
FTNOriginCoefficient calculates the left coefficient from origin conditions
and proves it equal to the remainder in the existing RH argument. The custom
integral wrapper has been removed following the user's correction.

The right side is now explicitly the integral of the speed of ε's continuous spin.
`timeSpun_eq_integral_tau` proves that this preserves the previous quantity exactly.
Integrating ε's position instead is not equivalent: `epsilon_position_integral_ne_distance`
provides a checked counterexample at one complete turn.

The left side has the checked single-time integral representation in
`pairSpinLaw_iff_shared_integral`. It integrates `2 * force * derivative force`.
`PrimeSpinIntegral.lean` expands its source in the prime-spin notation and proves
that it is exactly the existing observation rule. The source is a derived reading,
not an individual continuous spin. `LiteralPairCheck.lean` disproves two precise
bare-product alternatives at t = 3; they are not substituted for this integrand.
The existing implication to RH is preserved; `pairSpinLaw_iff_remaining`
removes terms and exponent ranges whose required bounds are already proved.

`FTNJointCycle` verifies a shared-time normalization of each prime pair by its
common return period. It recovers the full ε expression and every prime from
the retained coefficient. The angular distance of this return coordinate is
bounded already; it is not identified with the cancellation quantity below.

`ContinuousPhaseIntegral` now supplies an exact ordinary-integral conversion
from a continuous polynomial of the prime phases to the original RH quantity.
The epsilon-interval derivative correction is essential to this identity. It
is displayed explicitly in `pairSpinLaw_iff_correctedPhase_remaining`; this is
not an identification with the native angular integral of a bare composition.

`FTNReturnStructure` gives the eliminated second-origin cases and the exact
remaining index set using native prime expressions, their angular integrals,
and origin composition. Every surviving composite index is also proved to be
the return cycle of its constituent prime spins, not a new prime spin.

`FTNDistanceAudit` checks that the integrated epsilon expression still contains
every prime and every pair, without a finite common-period assumption. It also
proves that its nonnegative accumulated distance cannot be identified with the
RH cancellation quantity. That quantity is 1 at the first epsilon return and
0 at the second. This excludes that identification, not signed integrals or
every possible formulation using the full epsilon family.

The same audit now proves uniqueness of the unary integral from epsilon
calibration and normalization. Such an integral cannot send a complete prime
turn to zero distance. The position-integral cancellation used in the source
explanation is a different operation; no conversion from that result alone
can recover the native angular integral at all endpoints.

`FTNPairReduction` now cancels the prime constituents shared by each residual
pair and groups the resulting terms by the remaining composition cycle.
Only odd squarefree composite periods occur. The final open goal uses the
exact grouped native-cycle projection identity. Its finite sums remain
explicit; they are not asserted to be native angular integrals.

`FTNMultiplicity` computes each cycle's multiplicity by a bijection with
coprime factor splits and a common constituent. It bounds all periods below
K by t*K^2. `FTNShortCycles` sharpens the count using the balanced factor
splits: all periods below B^2 contribute at most 4*t*B. The final target
therefore removes every period below floor(t^delta)^2. The comparison exponent
and the requirement of a uniform constant are unchanged, and the new cutoff
is proved to contain the entire previously removed family.

`FTNCompositionNormalization` proves that a positive constant-rate epsilon
normalization with exactly a pair's origin returns must be its joint cycle.
Every epsilon-calibrated integral of that normalization gives the already
bounded pair distance, and that coefficient differs from the RH quantity.
The scope is a normalized individual pair, not an aggregation over all pairs.

`FTNFamilyIntegral` extends the audit to the full pair family: no fixed linear
functional of all pair angular distances gives the RH quantity, even with
signed weights. Fixed homogeneous constructions fail as well. This does not
exclude changing domains or integration of nonlinear position observables.
`FTNPrimeInteractions` separately checks a genuine three-prime origin
interaction in the unchanged core and proves that it is not a sum of
functions of pairs of those origin statuses. The projection proof's pairs
of complete composition cycles must not be confused with individual primes.

`FTNBaseIntegral` retains explicit coordinatewise integration helpers for
compositions and the full prime family. They preserve positions and origin
meetings and commute with selection. The unproved overload that assigned the
bare compound-integral notation to those helpers has been removed.
-/

namespace N

/-- Angular distance traveled by ε's continuous spin: integrate its speed, not its position. -/
noncomputable def timeSpun (t : ℝ) : ℝ :=
  integral (fun x => ‖deriv (spin' 1) x‖) t

/-- The corrected expression preserves the previous right-hand side for every t. -/
theorem timeSpun_eq_integral_tau (t : ℝ) : timeSpun t = integral (fun _ => τ) t := by
  unfold timeSpun
  simp_rw [epsilon_spin_speed]

theorem timeSpun_eq {t : ℝ} (ht : 0 ≤ t) : timeSpun t = t * τ := epsilon_spin_distance ht

/-- The right-hand quantity is exactly the retained distance coefficient of
the native ε expression, expressed in angular units. The expression contains
the whole shared-time prime family; this does not discard its time coefficient. -/
theorem timeSpun_eq_native_distance {t : ℝ} (ht : 0 ≤ t) :
    timeSpun t =
      (FTNExpressions.ε ^ (t * FTNExpressions.τ)).distance.coefficient * τ := by
  rw [timeSpun_eq ht, FTNExpressions.epsilon_distance,
    FTNExpressions.epsilon_keeps_coefficient]

/-- Distance is already the coefficient next to tau in base epsilon.
No separate integral operation belongs in this displayed expression. -/
theorem timeSpun_eq_native_coefficient {t : ℝ} (ht : 0 ≤ t) :
    timeSpun t =
      (FTNExpressions.ε ^ (t * FTNExpressions.τ)).coefficient * τ := by
  rw [timeSpun_eq ht, FTNExpressions.epsilon_keeps_coefficient]

theorem timeSpun_nat_eq_native_coefficient (t : ℕ) :
    timeSpun t =
      (FTNExpressions.ε ^ ((t : ℝ) * FTNExpressions.τ)).coefficient * τ :=
  timeSpun_eq_native_coefficient (Nat.cast_nonneg t)

/-- The existing right side is the angular integral of the native ε expression. -/
theorem timeSpun_eq_native_angularIntegral {t : ℝ} (ht : 0 ≤ t) :
    timeSpun t =
      (FTNExpressions.ε ^ (t * FTNExpressions.τ)).angularIntegral.coefficient * τ := by
  rw [FTNExpressions.angularIntegral_epsilon ht,
    FTNExpressions.epsilon_keeps_coefficient, timeSpun_eq ht]

/-- The same equality at every original argument of the RH statement. -/
theorem timeSpun_nat_eq_native_angularIntegral (t : ℕ) :
    timeSpun t =
      (FTNExpressions.ε ^ ((t : ℝ) * FTNExpressions.τ)).angularIntegral.coefficient * τ :=
  timeSpun_eq_native_angularIntegral (Nat.cast_nonneg t)

/-- The existing pair-projection bound, with ε's angular distance written as a speed integral.
This is not a statement about the arc length of an individual pair of prime spins. -/
def PairSpinLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → pairProjection t ≤ C * timeSpun t ^ (1 + δ)

/-- **The law gives the Riemann Hypothesis.** -/
theorem RH_of_pairSpinLaw (h : PairSpinLaw) : RiemannHypothesis := by
  apply RH_of_pairProjectionLaw
  intro δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  have hτ : (0 : ℝ) < τ := by unfold τ; positivity
  refine ⟨C * τ ^ (1 + δ), fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 := hC t ht
  rw [timeSpun_eq ht0, Real.mul_rpow ht0 hτ.le] at h1
  linarith [mul_assoc C ((t : ℝ) ^ (1 + δ)) (τ ^ (1 + δ)), mul_comm ((t : ℝ) ^ (1 + δ)) (τ ^ (1 + δ)),
    mul_assoc C (τ ^ (1 + δ)) ((t : ℝ) ^ (1 + δ))]

/-- The left-hand integral and the original projection hypothesis are exactly equivalent. -/
theorem pairSpinLaw_iff_shared_integral : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      integral (fun x => 2 * force x * derivative force x) t ≤
        C * timeSpun t ^ (1 + δ) := by
  unfold PairSpinLaw
  simp_rw [pairProjection_eq_derivative_integral]

/-- The complete integral expression uses only the explicitly expanded prime-spin
observation rule; its hypothesis is equivalent to the original RH hypothesis. -/
theorem pairSpinLaw_iff_primeSpinIntegral : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      pairIntegralFromSpins t ≤ C * timeSpun t ^ (1 + δ) := by
  unfold PairSpinLaw
  simp_rw [pairProjection_eq_primeSpinIntegral]

/-- Express the clock explicitly with base ε; this is an equality, not an interpretation. -/
theorem timeSpun_eq_epsilon_speed (t : ℝ) :
    timeSpun t = integral (fun x =>
      ‖deriv (fun u : ℝ => (ε : ℂ) ^ (Complex.I * τ * u)) x‖) t := by
  have hclock : spin' 1 = (fun u : ℝ => (ε : ℂ) ^ (Complex.I * τ * u)) := by
    funext u
    exact spin_one_eq_eps u
  unfold timeSpun
  rw [hclock]

/-- All the same-denominator terms left after prime cancellation are already bounded. -/
theorem le_timeSpun_power {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ≤ timeSpun t ^ (1 + δ) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτ : (1 : ℝ) ≤ τ := by unfold τ; linarith [Real.pi_gt_three]
  have htime : (t : ℝ) ≤ timeSpun t := by
    rw [timeSpun_eq (Nat.cast_nonneg t)]
    nlinarith
  exact htime.trans (Real.self_le_rpow_of_one_le (ht1.trans htime) (by linarith))

/-- The exponent range at least two requires no unproved cancellation estimate. -/
theorem pairSpinLaw_large {δ : ℝ} (hδ : 1 ≤ δ) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → pairProjection t ≤ C * timeSpun t ^ (1 + δ) := by
  refine ⟨1, fun t ht => ?_⟩
  rw [one_mul, pairProjection_eq, ← force_nat]
  have habs := abs_force_le (Nat.cast_nonneg (α := ℝ) t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτ : (1 : ℝ) ≤ τ := by unfold τ; linarith [Real.pi_gt_three]
  have htime : (t : ℝ) ≤ timeSpun t := by
    rw [timeSpun_eq (Nat.cast_nonneg t)]
    nlinarith
  have hsquare : force t ^ 2 ≤ timeSpun t ^ 2 := by
    have := abs_le.mp habs
    nlinarith
  apply hsquare.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (ht1.trans htime) (by push_cast; linarith)

/-- Exact remaining obligation: after prime cancellation, only cross-denominator
projections with exponents strictly between one and two need an estimate.
The reverse direction proves that no stronger hypothesis has been substituted. -/
theorem pairSpinLaw_iff_remaining : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      crossProjection t ≤ C * timeSpun t ^ (1 + δ) := by
  constructor
  · intro h δ hδ _
    obtain ⟨C, hC⟩ := h δ hδ
    exact ⟨C, fun t ht => (crossProjection_le_pairProjection t).trans (hC t ht)⟩
  · intro h δ hδ
    by_cases hlarge : 1 ≤ δ
    · exact pairSpinLaw_large hlarge
    · obtain ⟨C, hC⟩ := h δ hδ (lt_of_not_ge hlarge)
      refine ⟨C + 1, fun t ht => ?_⟩
      have hcross := hC t ht
      have hdiag := le_timeSpun_power hδ ht
      have htotal := pairProjection_le_cross t
      nlinarith

/-- Nonpositive cross projections automatically satisfy the upper bound. -/
theorem pairSpinLaw_iff_positive_remaining : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t → 0 < crossProjection t →
        crossProjection t ≤ C * timeSpun t ^ (1 + δ) := by
  rw [pairSpinLaw_iff_remaining]
  constructor
  · intro h δ hδ hsmall
    obtain ⟨C, hC⟩ := h δ hδ hsmall
    refine ⟨|C|, abs_nonneg C, fun t ht _ => ?_⟩
    have hp : 0 ≤ timeSpun t ^ (1 + δ) := by
      apply Real.rpow_nonneg
      rw [timeSpun_eq (Nat.cast_nonneg t)]
      unfold τ
      positivity
    exact (hC t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hp)
  · intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C, fun t ht => ?_⟩
    by_cases hpos : 0 < crossProjection t
    · exact hC t ht hpos
    · have hp : 0 ≤ timeSpun t ^ (1 + δ) := by
        apply Real.rpow_nonneg
        rw [timeSpun_eq (Nat.cast_nonneg t)]
        unfold τ
        positivity
      exact (le_of_not_gt hpos).trans (mul_nonneg hC0 hp)

/-- Integral form of the residual: subtract only the already-bounded self terms. -/
theorem crossProjection_eq_integral (t : ℕ) :
    crossProjection t = integral (fun x => 2 * force x * derivative force x) t -
      (∑ n ∈ projectionWindow t, blockProjection n n) := by
  rw [← pairProjection_eq_derivative_integral, pairProjection_split]
  ring

/-- The removed self-contribution is exactly the number of surviving groups. -/
theorem crossProjection_eq_integral_sub_card (t : ℕ) :
    crossProjection t = integral (fun x => 2 * force x * derivative force x) t -
      (projectionWindow t).card := by
  rw [crossProjection_eq_integral, diagonalProjection_eq_card]

/-- Apply the same verified narrowing to the fully specified prime-spin integral. -/
theorem crossProjection_eq_primeSpinIntegral_sub_card (t : ℕ) :
    crossProjection t = pairIntegralFromSpins t - (projectionWindow t).card := by
  rw [← pairProjection_eq_primeSpinIntegral, pairProjection_split, diagonalProjection_eq_card]
  ring

/-- An exact continuous-phase form of the narrowed existing inequality.
The derivative correction is visible: agreement of the phase polynomial at
epsilon returns alone would not justify integrating it without this term.
No stronger bound or new open hypothesis is introduced. -/
theorem pairSpinLaw_iff_correctedPhase_remaining : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        0 < ‖∫ x in (0 : ℝ)..(t : ℝ),
          FTNExpressions.finiteFromPhases t x +
            (x - (⌊x⌋₊ : ℝ)) • deriv (FTNExpressions.finiteFromPhases t) x‖ ^ 2 -
            (projectionWindow t).card →
        ‖∫ x in (0 : ℝ)..(t : ℝ),
          FTNExpressions.finiteFromPhases t x +
            (x - (⌊x⌋₊ : ℝ)) • deriv (FTNExpressions.finiteFromPhases t) x‖ ^ 2 -
            (projectionWindow t).card ≤
          C * ((FTNExpressions.ε ^ ((t : ℝ) * FTNExpressions.τ)).angularIntegral.coefficient *
            τ) ^ (1 + δ) := by
  have hphase (t : ℕ) :=
    FTNExpressions.crossProjection_eq_correctedPhaseIntegral t t le_rfl
  simpa only [hphase, ContinuousPhaseAudit.returnCorrected,
    ContinuousPhaseAudit.epsilonRemainder, timeSpun_nat_eq_native_angularIntegral]
    using pairSpinLaw_iff_positive_remaining

/-- Remove shared prime constituents from every pair and group equal native
composition cycles. The equivalence preserves all original quantifiers.
The remaining finite projection sums are not relabeled as angular integrals. -/
theorem pairSpinLaw_iff_grouped_cycles_remaining : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        0 < (∑ r ∈ residualPeriods t, (periodMultiplicity t r : ℝ) *
          (∑ a ∈ (Finset.range r).filter (fun a : ℕ => a.Coprime r),
            (FTNExpressions.ε ^ (((a : ℝ) / (r : ℝ)) * FTNExpressions.τ)).position).re) →
        (∑ r ∈ residualPeriods t, (periodMultiplicity t r : ℝ) *
          (∑ a ∈ (Finset.range r).filter (fun a : ℕ => a.Coprime r),
            (FTNExpressions.ε ^ (((a : ℝ) / (r : ℝ)) * FTNExpressions.τ)).position).re) ≤
          C * ((FTNExpressions.ε ^ ((t : ℝ) * FTNExpressions.τ)).angularIntegral.coefficient *
            τ) ^ (1 + δ) := by
  simpa only [FTNExpressions.crossProjection_eq_grouped_native_cycles,
    timeSpun_nat_eq_native_angularIntegral] using pairSpinLaw_iff_positive_remaining


/-- Remove all composition periods below the square of floor(t^δ).
The balanced-factor count bounds their total by the permitted RH scale. -/
noncomputable def cycleCutoff (δ : ℝ) (t : ℕ) : ℕ := (⌊(t : ℝ) ^ δ⌋₊) ^ 2

/-- The new cutoff contains the entire previously removed family. -/
theorem cycleCutoff_ge_previous {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    ⌊(t : ℝ) ^ (δ / 2)⌋₊ ≤ cycleCutoff δ t := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hfloor : ⌊(t : ℝ) ^ (δ / 2)⌋₊ ≤ ⌊(t : ℝ) ^ δ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  have hone : 1 ≤ ⌊(t : ℝ) ^ δ⌋₊ := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow ht1 hδ.le
  unfold cycleCutoff
  nlinarith

theorem cycleCutoff_error_le {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    |crossProjection t - largeCycleRemainder (cycleCutoff δ t) t| ≤
      timeSpun t ^ (1 + δ) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hcut : (⌊(t : ℝ) ^ δ⌋₊ : ℝ) ≤ (t : ℝ) ^ δ :=
    Nat.floor_le (Real.rpow_nonneg ht0 _)
  have hτ : (4 : ℝ) ≤ τ := by unfold τ; linarith [Real.pi_gt_three]
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  have hτpow : (4 : ℝ) ≤ τ ^ (1 + δ) :=
    hτ.trans (Real.self_le_rpow_of_one_le (by linarith) (by linarith))
  calc
    _ ≤ 4 * (t : ℝ) * ⌊(t : ℝ) ^ δ⌋₊ :=
      abs_crossProjection_sub_square_remainder_le t ⌊(t : ℝ) ^ δ⌋₊
    _ ≤ 4 * (t : ℝ) * (t : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hcut (by positivity)
    _ = 4 * (t : ℝ) ^ (1 + δ) := by rw [Real.rpow_add htp, Real.rpow_one]; ring
    _ ≤ (t : ℝ) ^ (1 + δ) * τ ^ (1 + δ) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hτpow
        (Real.rpow_nonneg ht0 (1 + δ))
    _ = timeSpun t ^ (1 + δ) := by rw [timeSpun_eq ht0, Real.mul_rpow ht0 hτ0]

/-- The shorter cycles can be removed at a growing cutoff, with no stronger
RH hypothesis. Only the positive large-period remainder still needs a bound. -/
theorem pairSpinLaw_iff_large_cycles_remaining : PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t → 0 < largeCycleRemainder (cycleCutoff δ t) t →
        largeCycleRemainder (cycleCutoff δ t) t ≤ C * timeSpun t ^ (1 + δ) := by
  rw [pairSpinLaw_iff_remaining]
  constructor
  · intro h δ hδ hsmall
    obtain ⟨C, hC⟩ := h δ hδ hsmall
    refine ⟨|C| + 1, by positivity, ?_⟩
    intro t ht _
    have herr := (abs_le.mp (cycleCutoff_error_le hδ ht)).1
    have hp : 0 ≤ timeSpun t ^ (1 + δ) := by
      apply Real.rpow_nonneg
      rw [timeSpun_eq (Nat.cast_nonneg t)]
      unfold τ
      positivity
    have hbase := (hC t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hp)
    nlinarith
  · intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C + 1, ?_⟩
    intro t ht
    have hp : 0 ≤ timeSpun t ^ (1 + δ) := by
      apply Real.rpow_nonneg
      rw [timeSpun_eq (Nat.cast_nonneg t)]
      unfold τ
      positivity
    have htail : largeCycleRemainder (cycleCutoff δ t) t ≤ C * timeSpun t ^ (1 + δ) := by
      by_cases hpos : 0 < largeCycleRemainder (cycleCutoff δ t) t
      · exact hC t ht hpos
      · exact (le_of_not_gt hpos).trans (mul_nonneg hC0 hp)
    have herr := (abs_le.mp (cycleCutoff_error_le hδ ht)).2
    nlinarith

end N

namespace FTNExpressions

/-- Exact coefficient form of the already narrowed inequality. The fixed
angular unit is absorbed into the quantified constant. The left coefficient
is still the explicit finite remainder: this theorem does not identify a
bare pair of prime spins with that remainder. No new hypothesis is added. -/
theorem pairSpinLaw_iff_epsilon_coefficients : N.PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        0 < N.largeCycleRemainder (N.cycleCutoff δ t) t →
        (ε ^ (N.largeCycleRemainder (N.cycleCutoff δ t) t * τ)) ≤
          (ε ^ ((C * (t : ℝ) ^ (1 + δ)) * τ)) := by
  rw [N.pairSpinLaw_iff_large_cycles_remaining]
  have hτ : (0 : ℝ) < N.τ := by unfold N.τ; positivity
  constructor
  case mp =>
    intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C * N.τ ^ (1 + δ), mul_nonneg hC0 (Real.rpow_nonneg hτ.le _), ?_⟩
    intro t ht hpos
    apply (epsilon_le_iff _ _).mpr
    have hb := hC t ht hpos
    rw [N.timeSpun_eq (Nat.cast_nonneg t),
      Real.mul_rpow (Nat.cast_nonneg t) hτ.le] at hb
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hb
  case mpr =>
    intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    have hp : 0 < N.τ ^ (1 + δ) := Real.rpow_pos_of_pos hτ _
    refine ⟨C / N.τ ^ (1 + δ), div_nonneg hC0 hp.le, ?_⟩
    intro t ht hpos
    have hb := (epsilon_le_iff _ _).mp (hC t ht hpos)
    rw [N.timeSpun_eq (Nat.cast_nonneg t),
      Real.mul_rpow (Nat.cast_nonneg t) hτ.le]
    calc
      _ ≤ C * (t : ℝ) ^ (1 + δ) := hb
      _ = (C / N.τ ^ (1 + δ)) * ((t : ℝ) ^ (1 + δ) * N.τ ^ (1 + δ)) := by
        field_simp [ne_of_gt hp] <;> ring

end FTNExpressions

namespace FTNNative

/-- The narrowed backend obligation calculated from correctly normalized
origin tests. The equality to the previous remainder preserves all reductions.
This inequality is backend proof notation, not an adopted FTN surface operator. -/
theorem pairSpinLaw_iff_origin_coefficients : N.PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        0 < originCoefficient (N.cycleCutoff δ t) t →
        originCoefficient (N.cycleCutoff δ t) t ≤
          C * N.timeSpun t ^ (1 + δ) := by
  simpa only [originCoefficient_eq_remainder] using N.pairSpinLaw_iff_large_cycles_remaining

/-- The auxiliary PDE expressed at arbitrary prime turn coordinates reduces to
the same already-narrowed residual. Comparisons remain backend Lean notation. -/
theorem ruleTurnPair_iff_origin_coefficients (p q : PrimeBase) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (ruleTurnPair p q ((n : ℝ)/p) ((n : ℝ)/q)).epsilonAmount ≤
        C * N.timeSpun n ^ (1 + δ)) ↔
    (∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < originCoefficient (N.cycleCutoff δ n) n →
        originCoefficient (N.cycleCutoff δ n) n ≤
          C * N.timeSpun n ^ (1 + δ)) := by
  simpa only [ruleTurnPair_at_return, N.PairSpinLaw] using
    pairSpinLaw_iff_origin_coefficients

section WrittenGap
open scoped FTNSurfaceSyntax FTNDistanceEquality FTNLeanComparison

/-- Historical backend presentation. The user rejected its r/C/n/delta
surface spelling and coefficient powers. It remains a proved equivalence;
compilation does not make those tokens approved native FTN syntax. -/
theorem pairSpinLaw_iff_written_gap : N.PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ,
        remainingDistance (N.cycleCutoff δ n) n = ε^(r·τ) →
        ε^(r·τ) ≤ ε^((C * (n : ℝ) ^ (1 + δ))·τ) := by
  rw [FTNExpressions.pairSpinLaw_iff_epsilon_coefficients]
  constructor
  · intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C, hC0, ?_⟩
    intro n hn r hr
    change (remainingDistance (N.cycleCutoff δ n) n).epsilonAmount =
      (ε^(r·τ)).epsilonAmount at hr
    rw [remainingDistance_eq_remainder, epsilon_amount] at hr
    rw [FTNLeanComparison.le_iff, epsilon_amount, epsilon_amount, ← hr]
    by_cases hpos : 0 < N.largeCycleRemainder (N.cycleCutoff δ n) n
    · exact (FTNExpressions.epsilon_le_iff _ _).mp (hC n hn hpos)
    · exact (le_of_not_gt hpos).trans
        (mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C, hC0, ?_⟩
    intro n hn _
    have hr : remainingDistance (N.cycleCutoff δ n) n =
        ε^((N.largeCycleRemainder (N.cycleCutoff δ n) n)·τ) := by
      change (remainingDistance _ _).epsilonAmount = _
      rw [remainingDistance_eq_remainder, epsilon_amount]
    have hb := hC n hn _ hr
    rw [FTNLeanComparison.le_iff, epsilon_amount, epsilon_amount] at hb
    exact (FTNExpressions.epsilon_le_iff _ _).mpr hb

/-- The same narrowed obligation on the recovered angular integral.
This is backend verification of the integral bridge. The comparison scale
still needs an approved surface spelling; this is not a claim to have it. -/
theorem pairSpinLaw_iff_selected_integral : N.PairSpinLaw ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n →
        remainingAngularAmount (N.cycleCutoff δ n) n 1 ≤
          ε^((C * (n : ℝ) ^ (1 + δ))·τ) := by
  rw [pairSpinLaw_iff_written_gap]
  have heq (K n : ℕ) :
      (remainingAngularAmount K n 1).epsilonAmount =
        (remainingDistance K n).epsilonAmount := remainingAngularAmount_complete K n
  constructor
  · intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C, hC0, ?_⟩
    intro n hn
    have hr : remainingDistance (N.cycleCutoff δ n) n =
        ε^(((remainingDistance (N.cycleCutoff δ n) n).epsilonAmount)·τ) := by
      change (remainingDistance _ _).epsilonAmount = _
      rw [epsilon_amount]
    have hb := hC n hn _ hr
    rw [FTNLeanComparison.le_iff, epsilon_amount, epsilon_amount] at hb
    rw [FTNLeanComparison.le_iff, epsilon_amount, heq]
    exact hb
  · intro h δ hδ hsmall
    obtain ⟨C, hC0, hC⟩ := h δ hδ hsmall
    refine ⟨C, hC0, ?_⟩
    intro n hn r hr
    change (remainingDistance (N.cycleCutoff δ n) n).epsilonAmount =
      (ε^(r·τ)).epsilonAmount at hr
    rw [epsilon_amount] at hr
    have hb := hC n hn
    rw [FTNLeanComparison.le_iff, epsilon_amount, heq, hr] at hb
    rw [FTNLeanComparison.le_iff, epsilon_amount, epsilon_amount]
    exact hb

end WrittenGap
end FTNNative

/-- Unconditional RH. The open obligation is FTNGap.Gap: the readings of the
integral of FTN.lean's sway obey ε^(c·τ) = ε^(e·τ) and ε^(d·τ) = ε^(a·τ), with
a joint derivative of the first two, at every pair with 0 < t, τ·t ≤ 1/2 and
0 ≤ u. This is the same statement as: the integral exists for every positive t. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply FTNGap.RH_iff_gap.mpr
  unfold FTNGap.Gap FTNTurnPDE.QuarterTurnPDE
  done

#print axioms N.RH_of_pairSpinLaw
#print axioms N.timeSpun_eq_integral_tau
#print axioms N.pairSpinLaw_iff_shared_integral
#print axioms N.pairSpinLaw_iff_remaining
#print axioms N.crossProjection_eq_integral

#print axioms N.pairSpinLaw_iff_positive_remaining

#print axioms N.crossProjection_eq_integral_sub_card

#print axioms N.pairSpinLaw_iff_primeSpinIntegral
#print axioms N.timeSpun_eq_epsilon_speed
#print axioms N.crossProjection_eq_primeSpinIntegral_sub_card
#print axioms N.timeSpun_eq_native_distance

#print axioms N.timeSpun_eq_native_angularIntegral
#print axioms N.timeSpun_nat_eq_native_angularIntegral

#print axioms N.pairSpinLaw_iff_correctedPhase_remaining
#print axioms FTNExpressions.projectionWindow_native
#print axioms FTNExpressions.projectionWindow_cycle_origin
#print axioms FTNExpressions.epsilon_integral_contains_full_family
#print axioms FTNExpressions.epsilon_integral_contains_all_pairs
#print axioms FTNExpressions.epsilon_distance_ne_pairProjection_two
#print axioms N.normalized_nonnegative_integral_mismatch
#print axioms FTNExpressions.normalized_integral_eq_native
#print axioms FTNExpressions.normalized_integral_cannot_cancel_complete_turn
#print axioms FTNExpressions.no_native_integral_from_position_integral
#print axioms N.pairSpinLaw_iff_grouped_cycles_remaining
#print axioms N.residualPeriods_properties

#print axioms N.cycleCutoff_error_le
#print axioms N.pairSpinLaw_iff_large_cycles_remaining
#print axioms FTNNative.originCoefficient_eq_remainder
#print axioms FTNNative.pairSpinLaw_iff_origin_coefficients
#print axioms FTNNative.ruleTurnPair_iff_origin_coefficients
#print axioms FTNNative.pairSpinLaw_iff_written_gap

#print axioms FTNExpressions.pair_origin_rate_unique
#print axioms FTNExpressions.calibrated_pair_integral_forced
#print axioms FTNExpressions.native_pair_distance_bound
#print axioms FTNExpressions.calibrated_pair_integral_ne_RH

#print axioms FTNExpressions.no_fixed_linear_family_integral
#print axioms FTNExpressions.homogeneous_family_mismatch
#print axioms FTNExpressions.no_pairwise_origin_representation

#print axioms FTNExpressions.coordinateAngularIntegrals_primes
#print axioms FTNExpressions.composition_coordinate_integrals_positions
#print axioms FTNExpressions.prime_pair_coordinate_integrals
#print axioms FTNExpressions.coordinate_integrals_from_epsilon

#print axioms N.short_cycle_pair_count_le
#print axioms N.abs_short_square_contribution_le
#print axioms N.cycleCutoff_ge_previous

#print axioms N.timeSpun_eq_native_coefficient
#print axioms N.timeSpun_nat_eq_native_coefficient
#print axioms FTNExpressions.pairSpinLaw_iff_epsilon_coefficients

#print axioms FTNNative.pairSpinLaw_iff_selected_integral
