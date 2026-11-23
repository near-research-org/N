import FTNConfirmedSyntax

/-!
Fixed-origin projection of the unchanged core trajectory, with the confirmed
turn coefficients. A complete turn cancels in this continuous signed integral
while retaining its normalized turn-distance. These are internal calculations,
not new surface notation or a claim of correspondence with the RH accumulator.
The user confirmed full-turn cancellation; the multi-spin accumulation rule
and its correspondence with the existing RH reduction remain separate work.
-/

namespace FTNNative
open MeasureTheory

noncomputable def Expression.originProjection (e : Expression) : ℝ :=
  e.position.re

theorem component_originProjection (p : PrimeBase) (t : ℝ) :
    ((ε ^ (t * τ)).atPrime p).originProjection =
      Real.cos (N.τ * t / (p.val : ℝ)) := by
  unfold Expression.originProjection
  rw [component_position]
  unfold N.ball
  have h : Complex.I * (N.τ : ℂ) * (t : ℂ) / (p.val : ℂ) =
      ((N.τ * t / (p.val : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- Integrate the fixed-origin component in common epsilon-time units.
No finite-step holding rule and no primitive-selector fallback is used. -/
noncomputable def fixedOriginAccumulation (p : PrimeBase) (t : ℝ) : Expression :=
  ε ^ ((∫ u in (0 : ℝ)..((p.val : ℝ) * t),
    ((ε ^ (u * τ)).atPrime p).originProjection) * τ)

theorem fixedOriginAccumulation_amount (p : PrimeBase) (t : ℝ) :
    (fixedOriginAccumulation p t).epsilonAmount =
      ((p.val : ℝ) / N.τ) * Real.sin (N.τ * t) := by
  unfold fixedOriginAccumulation
  rw [epsilon_amount]
  simp_rw [component_originProjection]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hτ : N.τ ≠ 0 := by unfold N.τ; positivity
  have hc : N.τ / (p.val : ℝ) ≠ 0 := div_ne_zero hτ hp
  have heq : (fun u : ℝ => Real.cos (N.τ * u / (p.val : ℝ))) =
      (fun u : ℝ => Real.cos ((N.τ / (p.val : ℝ)) * u)) := by
    funext u
    congr 1
    ring
  rw [heq, intervalIntegral.integral_comp_mul_left Real.cos hc,
    integral_cos]
  have hend : N.τ / (p.val : ℝ) * ((p.val : ℝ) * t) = N.τ * t := by
    field_simp
  simp [hend, inv_div, smul_eq_mul]

theorem fixedOriginAccumulation_full_turn (p : PrimeBase) :
    fixedOriginAccumulation p 1 = ε ^ ((0 : ℝ) * τ) := by
  have h := fixedOriginAccumulation_amount p 1
  simp [N.τ, Real.sin_two_pi] at h
  unfold fixedOriginAccumulation at h ⊢
  rw [epsilon_amount] at h
  rw [h]

theorem full_turn_retains_distance (p : PrimeBase) :
    (p ^ τ).epsilonAmount = (p.val : ℝ) := by
  change (p.val : ℝ) * 1 = (p.val : ℝ)
  exact mul_one _

end FTNNative

#print axioms FTNNative.component_originProjection
#print axioms FTNNative.fixedOriginAccumulation_amount
#print axioms FTNNative.fixedOriginAccumulation_full_turn
#print axioms FTNNative.full_turn_retains_distance
