import FTNCompositionNormalization

/-!
Audit of integration over the full family of pair distances. The index set
contains every prime pair, with one shared time and no finite cutoff.

The operation tested below is an arbitrary fixed real-linear functional on
that entire family. It permits signed cancellation and is not restricted to
positive weights or a selected measure. No such functional reproduces the
existing RH quantity. This does not rule out time-dependent integration
domains, nonlinear operations, or integration of positions instead of angular
distances. In particular, it does not define the user's aggregate integral.
-/

namespace FTNExpressions

/-- Every prime pair's native angular distance at the same shared time.
The index is the full prime family; no prime or pair is discarded. -/
noncomputable def pairAngularDistances (t : ℝ) : PrimeBase × PrimeBase → ℝ :=
  fun pair => ((ε ^ ((t / (Nat.lcm pair.1.val pair.2.val : ℝ)) · τ)).angularIntegral).coefficient

/-- The entire distance family scales together, including all prime pairs. -/
theorem pairAngularDistances_smul {t : ℝ} (ht : 0 ≤ t) :
    pairAngularDistances t = t • pairAngularDistances 1 := by
  funext pair
  simp only [pairAngularDistances, Pi.smul_apply, smul_eq_mul]
  rw [native_integral_epsilon (div_nonneg ht (Nat.cast_nonneg _)),
    native_integral_epsilon (div_nonneg (by norm_num) (Nat.cast_nonneg _))]
  simp only [epsilon_keeps_coefficient]
  ring

/-- An arbitrary fixed linear integration rule over the full distance
family is linear in time. It may contain negative weights; no positivity,
continuity, summability, or finite-support hypothesis is used. -/
theorem fixed_family_integral_scales
    (integrate : (PrimeBase × PrimeBase → ℝ) →ₗ[ℝ] ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    integrate (pairAngularDistances t) = t * integrate (pairAngularDistances 1) := by
  rw [pairAngularDistances_smul ht, map_smul]
  rfl

/-- Even signed fixed linear integration over all pair distances cannot
be identified with the RH quantity: agreement fails at 1 or at 2. -/
theorem fixed_family_integral_mismatch
    (integrate : (PrimeBase × PrimeBase → ℝ) →ₗ[ℝ] ℝ) :
    integrate (pairAngularDistances 1) ≠ N.pairProjection 1 ∨
      integrate (pairAngularDistances 2) ≠ N.pairProjection 2 := by
  by_contra h
  push Not at h
  have hscale := fixed_family_integral_scales integrate (t := 2) (by norm_num)
  rw [h.1, h.2, N.pairProjection_one, N.pairProjection_two] at hscale
  norm_num at hscale

/-- The failure concerns the full-family integral, not just an individual
pair: no fixed linear map gives the RH quantity at every positive endpoint. -/
theorem no_fixed_linear_family_integral :
    ¬ ∃ integrate : (PrimeBase × PrimeBase → ℝ) →ₗ[ℝ] ℝ,
      ∀ t : ℕ, 1 ≤ t → integrate (pairAngularDistances t) = N.pairProjection t := by
  rintro ⟨integrate, h⟩
  rcases fixed_family_integral_mismatch integrate with h1 | h2
  case inl =>
    apply h1
    simpa using h 1 (by norm_num)
  case inr =>
    apply h2
    simpa using h 2 (by norm_num)

/-- The obstruction also covers fixed homogeneous constructions, such as
bilinear pair integrals or squared norms of the distance field. It is not
limited to degree-one linear maps or to nonnegative combinations. -/
theorem homogeneous_family_mismatch
    (combine : (PrimeBase × PrimeBase → ℝ) → ℝ) (degree : ℝ)
    (hscale : ∀ r : ℝ, 0 < r → ∀ x : PrimeBase × PrimeBase → ℝ,
      combine (r • x) = r ^ degree * combine x) :
    combine (pairAngularDistances 1) ≠ N.pairProjection 1 ∨
      combine (pairAngularDistances 2) ≠ N.pairProjection 2 := by
  by_contra h
  push Not at h
  have hdouble := hscale 2 (by norm_num) (pairAngularDistances 1)
  rw [← pairAngularDistances_smul (t := 2) (by norm_num), h.1, h.2,
    N.pairProjection_one, N.pairProjection_two, mul_one] at hdouble
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) degree).ne hdouble

end FTNExpressions

#print axioms FTNExpressions.pairAngularDistances_smul
#print axioms FTNExpressions.fixed_family_integral_scales
#print axioms FTNExpressions.fixed_family_integral_mismatch
#print axioms FTNExpressions.no_fixed_linear_family_integral
#print axioms FTNExpressions.homogeneous_family_mismatch
