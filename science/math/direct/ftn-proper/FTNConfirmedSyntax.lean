import FTN

/-!
Semantics of the confirmed RQI examples in research/NOTATION.md.
These definitions interpret turn coefficients using the unchanged core.
They do not import the earlier, incompatible FTNExpressions mappings.
DistanceEq is the internal reading of FTN distance equality; it is not
ordinary equality of base-labelled syntax records. No ordering is assumed.
-/

namespace FTNNative

abbrev PrimeBase := {p : ℕ // p.Prime}

inductive Base where
  | epsilon
  | prime (p : PrimeBase)

def Base.period : Base → ℕ
  | .epsilon => 1
  | .prime p => p.val

theorem Base.period_pos (b : Base) : 0 < b.period := by
  cases b with
  | epsilon => exact Nat.zero_lt_one
  | prime p => exact p.property.pos

inductive SpinUnit where
  | spin

structure SpinAmount where
  turns : ℝ

structure Expression where
  base : Base
  turns : ℝ

def ε : Base := .epsilon
def τ : SpinUnit := .spin

instance : HMul ℝ SpinUnit SpinAmount := ⟨fun t _ => ⟨t⟩⟩
instance : HPow Base SpinAmount Expression := ⟨fun b a => ⟨b, a.turns⟩⟩
instance : HPow PrimeBase SpinAmount Expression := ⟨fun p a => ⟨.prime p, a.turns⟩⟩
instance : HPow Base SpinUnit Expression := ⟨fun b _ => ⟨b, 1⟩⟩
instance : HPow PrimeBase SpinUnit Expression := ⟨fun p _ => ⟨.prime p, 1⟩⟩

/-- Internal value of the distance in epsilon units, retaining its sign. -/
noncomputable def Expression.epsilonAmount (e : Expression) : ℝ :=
  e.base.period * e.turns

noncomputable def Expression.normalize (e : Expression) : Expression :=
  ε ^ (e.epsilonAmount * τ)

def DistanceEq (a b : Expression) : Prop := a.epsilonAmount = b.epsilonAmount

/-- The core expects epsilon time, not the original base's turn count. -/
noncomputable def Expression.position (e : Expression) : ℂ :=
  N.ball e.base.period e.epsilonAmount

def Expression.atOrigin (e : Expression) : Prop := e.position = 1

/-- Internal description of a shared return; no composition dot is introduced. -/
def Meet (a b : Expression) : Prop :=
  DistanceEq a b ∧ a.atOrigin ∧ b.atOrigin

/-- Select the prime's turn coefficient at the same epsilon amount. -/
noncomputable def Expression.atPrime (e : Expression) (p : PrimeBase) : Expression :=
  p ^ ((e.epsilonAmount / (p.val : ℝ)) * τ)

theorem epsilon_amount (t : ℝ) : (ε ^ (t * τ)).epsilonAmount = t := by
  change ((1 : ℕ) : ℝ) * t = t
  simp

theorem prime_amount (p : PrimeBase) (t : ℝ) :
    (p ^ (t * τ)).epsilonAmount = (p.val : ℝ) * t := rfl

theorem normalize_prime (p : PrimeBase) (t : ℝ) :
    (p ^ (t * τ)).normalize = ε ^ (((p.val : ℝ) * t) * τ) := rfl

/-- Recover the original, unwrapped turn amount from its epsilon units. -/
theorem recover_prime_turns (p : PrimeBase) (t : ℝ) :
    (p ^ (t * τ)).epsilonAmount / (p.val : ℝ) = t := by
  rw [prime_amount]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  field_simp

/-- Addition of turn amounts commutes with normalization. This does not
introduce an addition operation on angular positions or spin expressions. -/
theorem normalize_added_turns (p : PrimeBase) (t u : ℝ) :
    (p ^ ((t + u) * τ)).epsilonAmount =
      (p ^ (t * τ)).epsilonAmount + (p ^ (u * τ)).epsilonAmount := by
  simp only [prime_amount, mul_add]

theorem normalization_preserves_amount (e : Expression) :
    DistanceEq e e.normalize := by
  exact (epsilon_amount e.epsilonAmount).symm

theorem origin_iff_whole_turns (e : Expression) :
    e.atOrigin ↔ ∃ k : ℤ, e.turns = k := by
  change N.ball e.base.period ((e.base.period : ℝ) * e.turns) = 1 ↔ _
  rw [N.ball_eq_one_iff e.base.period_pos]
  have hp : (0 : ℝ) < e.base.period := by exact_mod_cast e.base.period_pos
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (mul_left_cancel₀ (ne_of_gt hp) hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg (fun t : ℝ => (e.base.period : ℝ) * t) hk⟩

theorem prime_full_turn_at_origin (p : PrimeBase) : (p ^ τ).atOrigin := by
  apply (origin_iff_whole_turns _).mpr
  refine ⟨1, ?_⟩
  change (1 : ℝ) = ((1 : ℤ) : ℝ)
  norm_num

theorem prime_at_shared_time (p : PrimeBase) (t : ℝ) :
    (ε ^ (t * τ)).atPrime p = p ^ ((t / (p.val : ℝ)) * τ) := by
  unfold Expression.atPrime
  rw [epsilon_amount]

theorem selection_preserves_amount (e : Expression) (p : PrimeBase) :
    DistanceEq (e.atPrime p) e := by
  change (p.val : ℝ) * (e.epsilonAmount / p.val) = e.epsilonAmount
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  field_simp

/-- Selecting a component at shared epsilon time recovers the unchanged core. -/
theorem component_position (p : PrimeBase) (t : ℝ) :
    ((ε ^ (t * τ)).atPrime p).position = N.ball p.val t := by
  have h := selection_preserves_amount (ε ^ (t * τ)) p
  change ((ε ^ (t * τ)).atPrime p).epsilonAmount = (ε ^ (t * τ)).epsilonAmount at h
  change N.ball p.val ((ε ^ (t * τ)).atPrime p).epsilonAmount = N.ball p.val t
  rw [h, epsilon_amount]

theorem component_origin_at_tick (p : PrimeBase) (t : ℕ) :
    ((ε ^ ((t : ℝ) * τ)).atPrime p).atOrigin ↔ p.val ∣ t := by
  change ((ε ^ ((t : ℝ) * τ)).atPrime p).position = 1 ↔ _
  rw [component_position]
  exact N.home_iff p.property.pos t

/-- A fractional first turn is not yet a return to the origin. -/
theorem prime_partial_turn_not_origin (p : PrimeBase) (t : ℝ)
    (hpos : 0 < t) (hlt : t < 1) : ¬ (p ^ (t * τ)).atOrigin := by
  rw [origin_iff_whole_turns]
  rintro ⟨k, hk⟩
  change t = (k : ℝ) at hk
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  linarith

/-- The trajectory is continuous independently of membership in the birth set. -/
theorem continuous_prime_component (p : PrimeBase) :
    Continuous (fun t : ℝ => ((ε ^ (t * τ)).atPrime p).position) := by
  simp_rw [component_position]
  unfold N.ball
  fun_prop

/-- The existing core records a prime once its first turn is complete.
This is a theorem about that record, not a start condition on its trajectory. -/
theorem recorded_prime_iff_first_turn_complete (p : PrimeBase) (t : ℕ) :
    p.val ∈ N.births t ↔ (p.val : ℝ) ≤ (t : ℝ) := by
  rw [N.mem_births]
  simp only [p.property, and_true]
  exact_mod_cast (Iff.rfl : p.val ≤ t ↔ p.val ≤ t)

theorem two_three_meet :
    Meet ((⟨2, Nat.prime_two⟩ : PrimeBase) ^ ((3 : ℝ) * τ))
      ((⟨3, Nat.prime_three⟩ : PrimeBase) ^ ((2 : ℝ) * τ)) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [DistanceEq, prime_amount]
  · exact (origin_iff_whole_turns _).mpr ⟨3, rfl⟩
  · exact (origin_iff_whole_turns _).mpr ⟨2, rfl⟩

theorem epsilon_reverse_amount : (ε ^ ((-1 : ℝ) * τ)).epsilonAmount = -1 :=
  epsilon_amount _

theorem prime_coefficient_rate (p : PrimeBase) (c t : ℝ) :
    HasDerivAt (fun x : ℝ => (p ^ ((c * x) * τ)).epsilonAmount)
      ((p.val : ℝ) * c) t := by
  change HasDerivAt (fun x : ℝ => (p.val : ℝ) * (c * x)) _ _
  simpa using ((hasDerivAt_id t).const_mul c).const_mul (p.val : ℝ)

end FTNNative

#print axioms FTNNative.origin_iff_whole_turns
#print axioms FTNNative.normalization_preserves_amount
#print axioms FTNNative.selection_preserves_amount
#print axioms FTNNative.two_three_meet
#print axioms FTNNative.prime_coefficient_rate
#print axioms FTNNative.component_position
#print axioms FTNNative.component_origin_at_tick
#print axioms FTNNative.prime_partial_turn_not_origin
#print axioms FTNNative.continuous_prime_component
#print axioms FTNNative.recorded_prime_iff_first_turn_complete
#print axioms FTNNative.recover_prime_turns
#print axioms FTNNative.normalize_added_turns
