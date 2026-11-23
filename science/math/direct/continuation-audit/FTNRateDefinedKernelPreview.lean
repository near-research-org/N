import FTNBirthSource
import FTNCoefficientCalculus

/-! Review-only construction of an ingredient of the known initial integral.
No new native notation, projection law, or RH premise is adopted. The user's
review concerns the self-rate specification, not all of the constructions
below. Reciprocal rates and the full transform remain separately visible.
Conventional exp, log, powers and products below are backend semantics. -/
namespace FTNRateDefinedKernelPreview
open FTNNative FTNInverseExtensionAudit MeasureTheory Set
open scoped FTNSurfaceSyntax

/-- Candidate meaning: at zero input the distance is one; its rate in epsilon
input units equals its current distance in epsilon output units. -/
def SelfRate (F : ℝ → Expression) : Prop :=
  DistanceEq (F 0) (ε^(1·τ)) ∧
    ∀ t, HasDerivAt (fun u => (F u).epsilonAmount) (F t).epsilonAmount t

noncomputable def selfRateDistance (input : Expression) : Expression :=
  ε^((Real.exp input.epsilonAmount)·τ)

theorem self_rate_specification :
    SelfRate (fun t => selfRateDistance (ε^(t·τ))) := by
  constructor
  · simp [DistanceEq, selfRateDistance, epsilon_amount]
  · intro t
    simpa only [selfRateDistance, epsilon_amount] using Real.hasDerivAt_exp t

/-- The rate specification selects a unique distance function. This is a
solved construction for initial data, not the unresolved RH assertion. -/
theorem self_rate_unique (F : ℝ → Expression) (h : SelfRate F) (t : ℝ) :
    DistanceEq (F t) (selfRateDistance (ε^(t·τ))) := by
  have h0 : (F 0).epsilonAmount = 1 := by
    simpa [DistanceEq, epsilon_amount] using h.1
  let g : ℝ → ℝ := fun u => (F u).epsilonAmount * Real.exp (-u)
  have hg : ∀ u, HasDerivAt g 0 u := by
    intro u
    convert (h.2 u).mul ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg) using 1 <;>
      first | rfl | (dsimp only [Function.comp_def]; ring)
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  have he : (F t).epsilonAmount * Real.exp (-t) = 1 := by
    simpa [g, h0] using hc
  change (F t).epsilonAmount = _
  simp only [selfRateDistance, epsilon_amount]
  apply mul_right_cancel₀ (Real.exp_ne_zero (-t))
  rw [he, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- An actual definite integral of a declared constant rate, not a tally
relabelled as an integral. Input and rate are separate power expressions. -/
noncomputable def constantRateDistance (rate endpoint : Expression) : Expression :=
  ε^((∫ _ in (0 : ℝ)..endpoint.epsilonAmount, rate.epsilonAmount)·τ)

theorem constant_rate_amount (rate endpoint : Expression) :
    (constantRateDistance rate endpoint).epsilonAmount =
      rate.epsilonAmount * endpoint.epsilonAmount := by
  simp [constantRateDistance, epsilon_amount, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

/-- Backend preview of the other integral ingredient. Its source is the
reciprocal-distance rate and its lower endpoint is one, both explicit. -/
noncomputable def reciprocalRateDistance (endpoint : Expression) : Expression :=
  ε^((∫ u in (1 : ℝ)..endpoint.epsilonAmount, u⁻¹)·τ)

theorem reciprocal_rate_amount (endpoint : Expression)
    (ht : 0 < endpoint.epsilonAmount) :
    (reciprocalRateDistance endpoint).epsilonAmount = Real.log endpoint.epsilonAmount := by
  simp only [reciprocalRateDistance, epsilon_amount]
  rw [integral_inv_of_pos (by norm_num) ht, div_one]

/-- The initial integral's real-power factor, assembled from the above
constructions. Only the self-rate specification is currently under review. -/
noncomputable def initialKernel (parameter endpoint : Expression) : Expression :=
  selfRateDistance (constantRateDistance
    (ε^((-(parameter.epsilonAmount + 1))·τ)) (reciprocalRateDistance endpoint))

theorem initial_kernel_amount (parameter endpoint : Expression)
    (ht : 0 < endpoint.epsilonAmount) :
    (initialKernel parameter endpoint).epsilonAmount =
      endpoint.epsilonAmount ^ (-(parameter.epsilonAmount + 1)) := by
  simp only [initialKernel, selfRateDistance, epsilon_amount, constant_rate_amount,
    reciprocal_rate_amount endpoint ht]
  rw [Real.rpow_def_of_pos ht]
  congr 1
  ring

/-- Exact connection to the existing Mellin kernel on the real initial slice.
This avoids substituting a different integral while developing its language. -/
theorem initial_kernel_complex (x t : ℝ) (ht : 0 < t) :
    (((initialKernel (ε^(x·τ)) (ε^(t·τ))).epsilonAmount : ℝ) : ℂ) =
      (t : ℂ) ^ (-(x : ℂ) - 1) := by
  rw [initial_kernel_amount _ _ (by simpa only [epsilon_amount] using ht)]
  simp only [epsilon_amount]
  rw [Complex.ofReal_cpow ht.le]
  congr 1
  push_cast
  ring

/-- The assembled factor occurs in the actual initial transform. Backend
source multiplication and the unbounded integral remain explicit; this is
not yet a completed native formulation of that integral. -/
theorem transform_eq_rate_kernel (x : ℝ) :
    nativeTransform x = (x : ℂ) * ∫ t : ℝ in Ioi 0,
      (((initialKernel (ε^(x·τ)) (ε^(t·τ))).epsilonAmount : ℝ) : ℂ) *
        ((ruleDistance ⌊t⌋₊).epsilonAmount : ℂ) := by
  unfold nativeTransform mellin
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [initial_kernel_complex x t ht]
  rfl

/-- Rate input is epsilon-normalized distance, independent of the base used
to display that input. This differs from counting own completed turns. -/
theorem respects_input_distance (a b : Expression) (h : DistanceEq a b) :
    DistanceEq (selfRateDistance a) (selfRateDistance b) := by
  simp only [DistanceEq, selfRateDistance, epsilon_amount]
  exact congrArg Real.exp h

theorem prime_input_amount (p : PrimeBase) (t : ℝ) :
    (selfRateDistance (p^(t·τ))).epsilonAmount = Real.exp ((p.val : ℝ)*t) := by
  simp only [selfRateDistance, epsilon_amount, prime_amount]

/-- If the input parameter is instead measured in p's own turns, the same
function's rate acquires the corresponding p conversion factor. -/
theorem own_turn_input_rate (p : PrimeBase) (t : ℝ) :
    HasDerivAt (fun u => (selfRateDistance (p^(u·τ))).epsilonAmount)
      ((p.val : ℝ) * (selfRateDistance (p^(t·τ))).epsilonAmount) t := by
  simp only [prime_input_amount]
  simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul (p.val : ℝ)).exp

/-- The scalar change of variable already used by the core log-clock sway.
This does not identify a spectral coordinate with physical time. -/
theorem same_scalar_map_as_sway (u : ℝ) :
    N.sway u = (N.walk ⌊(selfRateDistance (ε^(u·τ))).epsilonAmount⌋₊ : ℝ) /
      (selfRateDistance (ε^((u/2)·τ))).epsilonAmount := by
  simp only [N.sway, selfRateDistance, epsilon_amount]

end FTNRateDefinedKernelPreview
#print axioms FTNRateDefinedKernelPreview.self_rate_unique
#print axioms FTNRateDefinedKernelPreview.transform_eq_rate_kernel

#print axioms FTNRateDefinedKernelPreview.own_turn_input_rate
#print axioms FTNRateDefinedKernelPreview.same_scalar_map_as_sway
