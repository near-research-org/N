import FTNAngularIntegral

/-!
The common cycle of two prime bases at one physical time. This is a derived
normalization of the joint trajectory, not a new prime spin and not an assumed
scalar integral of the full prime family. Both prime positions are recoverable
from the normalized cycle using their integer winding counts.
-/

namespace N

theorem home_int_iff_dvd {p : ℕ} (hp : 0 < p) (n : ℤ) :
    Home p (n : ℝ) ↔ (p : ℤ) ∣ n := by
  rw [Home, ball_eq_one_iff hp]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by exact_mod_cast hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by exact_mod_cast hk⟩

theorem home_iff_integer_dvd {p : ℕ} (hp : 0 < p) (t : ℝ) :
    Home p t ↔ ∃ n : ℤ, t = n ∧ (p : ℤ) ∣ n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (ball_eq_one_iff hp t).mp h
    refine ⟨(p : ℤ) * k, ?_, ⟨k, rfl⟩⟩
    simpa only [Int.cast_mul, Int.cast_natCast] using hk
  · rintro ⟨n, rfl, hn⟩
    exact (home_int_iff_dvd hp n).mpr hn

/-- Common origin returns have exactly the least common multiple period,
including at arbitrary real time rather than only natural arguments. -/
theorem home_lcm_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    Home (Nat.lcm p q) t ↔ Home p t ∧ Home q t := by
  have hL : 0 < Nat.lcm p q := Nat.lcm_pos hp hq
  constructor
  · intro h
    obtain ⟨n, rfl, hn⟩ := (home_iff_integer_dvd hL t).mp h
    rw [Int.natCast_dvd, Nat.lcm_dvd_iff] at hn
    exact ⟨(home_int_iff_dvd hp n).mpr (Int.natCast_dvd.mpr hn.1),
      (home_int_iff_dvd hq n).mpr (Int.natCast_dvd.mpr hn.2)⟩
  · rintro ⟨hpT, hqT⟩
    obtain ⟨n, rfl, hn⟩ := (home_iff_integer_dvd hp t).mp hpT
    apply (home_int_iff_dvd hL n).mpr
    rw [Int.natCast_dvd, Nat.lcm_dvd_iff]
    exact ⟨Int.natCast_dvd.mp hn,
      Int.natCast_dvd.mp ((home_int_iff_dvd hq n).mp hqT)⟩

end N

namespace FTNExpressions

/-- The ε expression for one joint cycle, retaining its unwrapped coefficient. -/
noncomputable def jointCycle (p q : PrimeBase) (t : ℝ) : Expression :=
  ε ^ ((t / Nat.lcm p.val q.val) · τ)

theorem jointCycle_position (p q : PrimeBase) (t : ℝ) :
    (jointCycle p q t).position = N.ball (Nat.lcm p.val q.val) t := by
  change N.ball 1 (t / Nat.lcm p.val q.val) = _
  unfold N.ball
  simp only [Nat.cast_one, div_one]
  congr 1
  push_cast
  ring

/-- In native syntax, one ε cycle has exactly the joint origin condition.
The least common multiple is a period, not the name of a new prime base. -/
theorem composition_origin_iff_jointCycle (p q : PrimeBase) (t : ℝ) :
    (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ))) ↔ (jointCycle p q t).atOrigin := by
  change (N.Home p.val t ∧ N.Home q.val t) ↔ (jointCycle p q t).position = 1
  rw [jointCycle_position]
  exact (N.home_lcm_iff p.property.pos q.property.pos t).symm

private theorem jointCycle_recover_rate {p L : ℕ} (hp : 0 < p) (hL : 0 < L)
    (hpL : p ∣ L) (t : ℝ) :
    ((L / p : ℕ) : ℝ) * (t / L) = t / p := by
  have hprod : ((L / p : ℕ) : ℝ) * (p : ℝ) = L := by
    exact_mod_cast Nat.div_mul_cancel hpL
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  apply (eq_div_iff hp0).mpr
  calc
    _ = t * (((L / p : ℕ) : ℝ) * (p : ℝ)) / L := by ring
    _ = t := by rw [hprod, mul_div_cancel_right₀ _ hL0]

/-- The left prime's position is recovered from the joint cycle by its integer
winding count. Thus common-cycle normalization does not multiply positions. -/
theorem jointCycle_recovers_left (p q : PrimeBase) (t : ℝ) :
    (ε ^ ((((Nat.lcm p.val q.val / p.val : ℕ) : ℝ) *
      (jointCycle p q t).coefficient) · τ)).position =
      (p ^ (t · τ)).position := by
  change (ε ^ ((((Nat.lcm p.val q.val / p.val : ℕ) : ℝ) *
    (t / Nat.lcm p.val q.val)) · τ)).position = _
  rw [jointCycle_recover_rate p.property.pos
    (Nat.lcm_pos p.property.pos q.property.pos) (Nat.dvd_lcm_left _ _)]
  exact Expression.distance_position (p ^ (t · τ))

theorem jointCycle_recovers_right (p q : PrimeBase) (t : ℝ) :
    (ε ^ ((((Nat.lcm p.val q.val / q.val : ℕ) : ℝ) *
      (jointCycle p q t).coefficient) · τ)).position =
      (q ^ (t · τ)).position := by
  change (ε ^ ((((Nat.lcm p.val q.val / q.val : ℕ) : ℝ) *
    (t / Nat.lcm p.val q.val)) · τ)).position = _
  rw [jointCycle_recover_rate q.property.pos
    (Nat.lcm_pos p.property.pos q.property.pos) (Nat.dvd_lcm_right _ _)]
  exact Expression.distance_position (q ^ (t · τ))

/-- The retained coefficient reconstructs the entire ε expression, not merely
the instantaneous position of the selected pair. No prime is lost. -/
theorem jointCycle_recovers_epsilon (p q : PrimeBase) (t : ℝ) :
    ε ^ (((Nat.lcm p.val q.val : ℝ) * (jointCycle p q t).coefficient) · τ) =
      ε ^ (t · τ) := by
  change (⟨.epsilon, (Nat.lcm p.val q.val : ℝ) *
    (t / Nat.lcm p.val q.val)⟩ : Expression) = ⟨.epsilon, t⟩
  have hL : (Nat.lcm p.val q.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.lcm_pos p.property.pos q.property.pos).ne'
  congr 1
  field_simp

/-- Any prime component, not just either of the selected two, is recovered at
the original shared t. The recovery uses the coefficient that FTN retains. -/
theorem jointCycle_recovers_any_prime (p q r : PrimeBase) (t : ℝ) :
    (ε ^ (((Nat.lcm p.val q.val : ℝ) * (jointCycle p q t).coefficient) · τ)).atPrime r =
      r ^ (t · τ) := by
  rw [jointCycle_recovers_epsilon, epsilon_contains_prime]

/-- Distinct prime bases have the product period. The product here is a
period in ε units; it is not a new prime base or a product of positions. -/
theorem jointCycle_distinct (p q : PrimeBase) (hpq : p ≠ q) (t : ℝ) :
    jointCycle p q t = ε ^ ((t / (p.val * q.val : ℕ)) · τ) := by
  have hv : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  have hc := (Nat.coprime_primes p.property q.property).mpr hv
  unfold jointCycle
  rw [hc.lcm_eq_mul]

theorem jointCycle_hasDerivAt (p q : PrimeBase) (t : ℝ) :
    HasDerivAt (fun x => (jointCycle p q x).position)
      ((jointCycle p q t).position *
        (Complex.I * N.τ / Nat.lcm p.val q.val)) t := by
  have heq : (fun x => (jointCycle p q x).position) =
      N.spin' (Nat.lcm p.val q.val) := funext (jointCycle_position p q)
  rw [heq, jointCycle_position]
  exact N.hasDerivAt_continuous_spin _ t

/-- Angular speed of the common return coordinate, not arc length in an
arbitrarily chosen norm on the two-position space. -/
theorem jointCycle_speed (p q : PrimeBase) (t : ℝ) :
    ‖deriv (fun x => (jointCycle p q x).position) t‖ =
      N.τ / Nat.lcm p.val q.val := by
  rw [(jointCycle_hasDerivAt p q t).deriv, norm_mul]
  simp only [jointCycle_position, N.norm_ball, one_mul, norm_div, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (show 0 < N.τ by unfold N.τ; positivity)]
  simp

theorem jointCycle_rate_integral (p q : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    N.integral (fun x => ‖deriv (fun x => (jointCycle p q x).position) x‖) t / N.τ =
      (jointCycle p q t).coefficient := by
  simp_rw [jointCycle_speed]
  rw [N.integral_const _ ht]
  change (N.τ / Nat.lcm p.val q.val * t) / N.τ = t / Nat.lcm p.val q.val
  have hτ : N.τ ≠ 0 := by unfold N.τ; positivity
  field_simp

theorem jointCycle_native_integral (p q : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    (jointCycle p q t).angularIntegral = jointCycle p q t :=
  angularIntegral_epsilon (div_nonneg ht (Nat.cast_nonneg _))

theorem jointCycle_coefficient_le_clock (p q : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    (jointCycle p q t).coefficient ≤ (ε ^ (t · τ)).coefficient := by
  change t / Nat.lcm p.val q.val ≤ t
  apply div_le_self ht
  exact_mod_cast Nat.lcm_pos p.property.pos q.property.pos

/-- Every positive joint origin return is at least one full common period. -/
theorem first_positive_joint_return (p q : PrimeBase) {t : ℝ} (ht : 0 < t)
    (hc : (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))) :
    (Nat.lcm p.val q.val : ℝ) ≤ t := by
  have hL := Nat.lcm_pos p.property.pos q.property.pos
  have h := (N.home_lcm_iff p.property.pos q.property.pos t).mpr hc
  obtain ⟨k, hk⟩ := (N.ball_eq_one_iff hL t).mp h
  have hLr : (0 : ℝ) < Nat.lcm p.val q.val := by exact_mod_cast hL
  have hkr : (0 : ℝ) < k := by nlinarith
  have hki : (0 : ℤ) < k := by exact_mod_cast hkr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  nlinarith

/-- There is no bound on when an arbitrary pair completes its first common
cycle, even with one of the prime bases fixed. -/
theorem jointPeriods_unbounded (p : PrimeBase) (B : ℕ) :
    ∃ q : PrimeBase, p ≠ q ∧ B < Nat.lcm p.val q.val := by
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B p.val + 1)
  have hqp : p.val < q := by omega
  have hqL : q ≤ Nat.lcm p.val q :=
    Nat.le_of_dvd (Nat.lcm_pos p.property.pos hq.pos) (Nat.dvd_lcm_right _ _)
  refine ⟨⟨q, hq⟩, ?_, by simpa using (show B < Nat.lcm p.val q by omega)⟩
  intro heq
  have hv := congrArg Subtype.val heq
  simp only at hv
  omega

end FTNExpressions

#print axioms N.home_lcm_iff
#print axioms FTNExpressions.composition_origin_iff_jointCycle
#print axioms FTNExpressions.jointCycle_recovers_left
#print axioms FTNExpressions.jointCycle_recovers_right
#print axioms FTNExpressions.jointCycle_recovers_epsilon
#print axioms FTNExpressions.jointCycle_recovers_any_prime
#print axioms FTNExpressions.jointCycle_distinct
#print axioms FTNExpressions.jointCycle_hasDerivAt
#print axioms FTNExpressions.jointCycle_speed
#print axioms FTNExpressions.jointCycle_rate_integral
#print axioms FTNExpressions.jointCycle_native_integral
#print axioms FTNExpressions.jointCycle_coefficient_le_clock
#print axioms FTNExpressions.first_positive_joint_return
#print axioms FTNExpressions.jointPeriods_unbounded
