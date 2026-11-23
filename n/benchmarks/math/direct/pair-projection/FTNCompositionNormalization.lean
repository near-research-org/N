import FTNDistanceAudit

/-!
The constant-rate epsilon normalization of a pair is forced by its origin
returns. This is a uniqueness theorem, not a definition of an integral over
all prime-base variables. It closes the normalized pair-distance calculation
and identifies the exact limit of substituting that distance into the RH
argument. The full epsilon expression still retains all prime coordinates.
-/

namespace FTNExpressions

/-- Any positively oriented, constant-rate epsilon expression with exactly
the origin returns of this pair has the reciprocal common-period rate.
The equality holds at every real time, not only at epsilon returns. -/
theorem pair_origin_rate_unique (p q : PrimeBase) {c : ℝ} (hc : 0 < c)
    (hreturn : ∀ t : ℝ,
      (ε ^ ((c * t) · τ)).atOrigin ↔ (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))) :
    c = 1 / (Nat.lcm p.val q.val : ℝ) := by
  have hL : 0 < Nat.lcm p.val q.val := Nat.lcm_pos p.property.pos q.property.pos
  have hLr : (0 : ℝ) < Nat.lcm p.val q.val := by exact_mod_cast hL
  have hpair : (FTNExpressions.Composition.mk (p ^ ((Nat.lcm p.val q.val : ℝ) · τ)) (q ^ ((Nat.lcm p.val q.val : ℝ) · τ))) :=
    (composition_at_natural_time p q _).mpr (dvd_refl _)
  obtain ⟨k, hk⟩ := (epsilon_origin (c * Nat.lcm p.val q.val)).mp
    ((hreturn _).mpr hpair)
  have hkpos : (0 : ℝ) < k := by rw [← hk]; positivity
  have hkint : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  have hlower : 1 ≤ c * (Nat.lcm p.val q.val : ℝ) := by rwa [hk]
  have hunit : (ε ^ ((c * (1 / c)) · τ)).atOrigin := by
    have hcancel : c * (1 / c) = 1 := by field_simp
    rw [hcancel]
    exact (epsilon_origin 1).mpr ⟨1, by norm_num⟩
  have hfirst := first_positive_joint_return p q (one_div_pos.mpr hc)
    ((hreturn (1 / c)).mp hunit)
  have hupper : c * (Nat.lcm p.val q.val : ℝ) ≤ 1 := by
    have h := (le_div_iff₀ hc).mp hfirst
    nlinarith
  apply (eq_div_iff hLr.ne').mpr
  exact le_antisymm hupper hlower

/-- The unique constant-rate pair normalization is the already constructed
joint cycle. No new prime base is introduced by its period. -/
theorem pair_origin_normalization_unique (p q : PrimeBase) {c : ℝ} (hc : 0 < c)
    (hreturn : ∀ t : ℝ,
      (ε ^ ((c * t) · τ)).atOrigin ↔ (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))) (t : ℝ) :
    ε ^ ((c * t) · τ) = jointCycle p q t := by
  rw [pair_origin_rate_unique p q hc hreturn]
  unfold jointCycle
  congr 2
  ring

/-- Once an integral fixes nonnegative epsilon distances, the integral of
any such pair normalization is forced. This does not select an aggregation
operation over different pairs. -/
theorem calibrated_pair_integral_forced (I : Expression → Expression)
    (hε : ∀ t : ℝ, 0 ≤ t → I (ε ^ (t · τ)) = ε ^ (t · τ))
    (p q : PrimeBase) {c : ℝ} (hc : 0 < c)
    (hreturn : ∀ t : ℝ,
      (ε ^ ((c * t) · τ)).atOrigin ↔ (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ))))
    {t : ℝ} (ht : 0 ≤ t) :
    I (ε ^ ((c * t) · τ)) = ε ^ ((t / (Nat.lcm p.val q.val : ℝ)) · τ) := by
  rw [hε _ (mul_nonneg hc.le ht), pair_origin_normalization_unique p q hc hreturn]
  rfl

/-- The pair-distance comparison is fully proved for every prime pair and
every nonnegative shared time, under any epsilon-calibrated integral.
It is not left as an RH-sized conjecture. -/
theorem calibrated_pair_integral_le_epsilon (I : Expression → Expression)
    (hε : ∀ t : ℝ, 0 ≤ t → I (ε ^ (t · τ)) = ε ^ (t · τ))
    (p q : PrimeBase) {c : ℝ} (hc : 0 < c)
    (hreturn : ∀ t : ℝ,
      (ε ^ ((c * t) · τ)).atOrigin ↔ (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ))))
    {t : ℝ} (ht : 0 ≤ t) :
    (I (ε ^ ((c * t) · τ))).coefficient ≤ (I (ε ^ (t · τ))).coefficient := by
  rw [calibrated_pair_integral_forced I hε p q hc hreturn ht, hε _ ht]
  exact jointCycle_coefficient_le_clock p q ht

/-- The native pair-distance inequality itself is closed, for arbitrary p
and q at the one shared real time. The expression contains a return period
in its coefficient; it does not introduce a composite prime base. -/
theorem native_pair_distance_bound (p q : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    ((ε ^ ((t / (Nat.lcm p.val q.val : ℝ)) · τ)).angularIntegral).coefficient ≤
      ((ε ^ (t · τ)).angularIntegral).coefficient := by
  rw [native_integral_epsilon (div_nonneg ht (Nat.cast_nonneg _)),
    native_integral_epsilon ht]
  exact jointCycle_coefficient_le_clock p q ht

/-- That forced distance cannot be the existing RH pair quantity: at the
second epsilon return it is strictly positive and the RH quantity is zero.
This excludes equality of the quantities, not every possible theorem linking
their inequalities, and not every integral retaining signed cancellation. -/
theorem calibrated_pair_integral_ne_RH (I : Expression → Expression)
    (hε : ∀ t : ℝ, 0 ≤ t → I (ε ^ (t · τ)) = ε ^ (t · τ))
    (p q : PrimeBase) {c : ℝ} (hc : 0 < c)
    (hreturn : ∀ t : ℝ,
      (ε ^ ((c * t) · τ)).atOrigin ↔ (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))) :
    (I (ε ^ ((c * 2) · τ))).coefficient ≠ N.pairProjection 2 := by
  rw [calibrated_pair_integral_forced I hε p q hc hreturn (by norm_num),
    N.pairProjection_two]
  change (2 : ℝ) / Nat.lcm p.val q.val ≠ 0
  exact ne_of_gt (div_pos (by norm_num) (by
    exact_mod_cast Nat.lcm_pos p.property.pos q.property.pos))

end FTNExpressions

#print axioms FTNExpressions.pair_origin_rate_unique
#print axioms FTNExpressions.pair_origin_normalization_unique
#print axioms FTNExpressions.calibrated_pair_integral_forced
#print axioms FTNExpressions.calibrated_pair_integral_le_epsilon
#print axioms FTNExpressions.native_pair_distance_bound
#print axioms FTNExpressions.calibrated_pair_integral_ne_RH
