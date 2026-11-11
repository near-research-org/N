import FTNSpinCalculus

/-!
# FTN expression interface, with coefficient calibration under review

This layer implements candidate mappings for the user's notation. The RQI
calibration in research/NOTATION.md supersedes claims of full fidelity here:
the current prime position mapping disagrees with the confirmed whole-turn
meaning of 2^τ and still needs correction. Its complex position is a
projection of an expression, not the expression itself. ε carries the common
time from which every prime component is obtained. Prime components and the
unit clock use the unchanged trajectories in `N`.

Composition below means simultaneous origin-meeting. It does not multiply
complex positions. These definitions alone make no claim to close the RH gap.
-/

namespace FTNExpressions

abbrev PrimeBase := {p : ℕ // p.Prime}

inductive Base where
  | epsilon
  | prime (p : PrimeBase)

inductive SpinUnit where
  | spin

structure SpinAmount where
  coefficient : ℝ

/-- The coefficient is part of the spin expression, not an independent clock.
A joint trajectory supplies the single physical t. Base-ε normalization changes
this coefficient while preserving the position at that same physical t. -/
structure Expression where
  base : Base
  coefficient : ℝ

def ε : Base := .epsilon
def τ : SpinUnit := .spin

instance : HMul ℝ SpinUnit SpinAmount :=
  ⟨fun t _ => ⟨t⟩⟩

instance : HPow Base SpinAmount Expression :=
  ⟨fun b a => ⟨b, a.coefficient⟩⟩

instance : HPow PrimeBase SpinAmount Expression :=
  ⟨fun p a => ⟨.prime p, a.coefficient⟩⟩

/-- The confirmed shorthand τ retains the explicit coefficient 1. -/
instance : HPow Base SpinUnit Expression :=
  ⟨fun b _ => b ^ ((1 : ℝ) * τ)⟩

instance : HPow PrimeBase SpinUnit Expression :=
  ⟨fun p _ => p ^ ((1 : ℝ) * τ)⟩

theorem base_pow_tau (b : Base) : b ^ τ = b ^ ((1 : ℝ) * τ) := rfl

theorem prime_pow_tau (p : PrimeBase) : p ^ τ = p ^ ((1 : ℝ) * τ) := rfl

scoped infixl:70 (priority := high) " · " => HMul.hMul

def Base.period : Base → ℕ
  | .epsilon => 1
  | .prime p => p.val

theorem Base.period_pos (b : Base) : 0 < b.period := by
  cases b with
  | epsilon => norm_num [Base.period]
  | prime p => exact p.property.pos

/-- Selecting a prime component retains the one shared time coefficient. -/
def Expression.atPrime (e : Expression) (p : PrimeBase) : Expression :=
  ⟨.prime p, e.coefficient⟩

noncomputable def Expression.position (e : Expression) : ℂ :=
  N.ball e.base.period e.coefficient

def Expression.atOrigin (e : Expression) : Prop :=
  N.Home e.base.period e.coefficient

/-- Composition is meeting at the origin in the joint state. Equality of
coefficients is not required: changing bases changes the coefficients without
changing either position. Physical time is the common parameter of the path. -/
def Expression.composes (left right : Expression) : Prop :=
  left.atOrigin ∧ right.atOrigin

/-- A composition expression retains both spin expressions. Its propositional
reading below is still exactly simultaneous origin-meeting. Retaining the
expressions is necessary before interpreting an integral of the composition;
an origin predicate alone has discarded their trajectories and coefficients. -/
structure Composition where
  left : Expression
  right : Expression

/-- The compound expression denotes an origin-meeting precisely in this case. -/
def Composition.atOrigin (c : Composition) : Prop :=
  c.left.composes c.right

/- Internal record constructor only; no multiplication spelling is installed
for expressions. Pedro did not define a composition dot. -/
instance : CoeSort Composition Prop := ⟨Composition.atOrigin⟩

/-- Select one prime coordinate from each side of a compound expression.
When each side is ε this is its full, shared-time family of prime pairs. -/
def Composition.atPrimes (c : Composition) (p q : PrimeBase) : Composition :=
  ⟨c.left.atPrime p, c.right.atPrime q⟩

/-- The two continuous positions are retained separately. -/
noncomputable def Composition.positions (c : Composition) : ℂ × ℂ :=
  (c.left.position, c.right.position)

/-- The time-normalized distance is itself recorded with base ε and a retained
coefficient next to τ. Its relation to the speed integral is proved below. -/
noncomputable def Expression.distance (e : Expression) : Expression :=
  ε ^ ((e.coefficient / e.base.period) · τ)

/-- The two ε-normalized distances are retained separately. No scalar distance
or norm on their joint state is chosen by this representation. -/
noncomputable def Composition.distances (c : Composition) : Expression × Expression :=
  (c.left.distance, c.right.distance)

theorem epsilon_contains_prime (p : PrimeBase) (t : ℝ) :
    (ε ^ (t · τ)).atPrime p = p ^ (t · τ) := rfl

theorem epsilon_keeps_coefficient (t : ℝ) :
    (ε ^ (t · τ)).coefficient = t := rfl

theorem prime_keeps_coefficient (p : PrimeBase) (t : ℝ) :
    (p ^ (t · τ)).coefficient = t := rfl

/-- A full turn does not erase the time coefficient from the FTN expression. -/
theorem epsilon_keeps_full_turn :
    ε ^ ((0 : ℝ) · τ) ≠ ε ^ ((1 : ℝ) · τ) := by
  intro h
  have htime := congrArg Expression.coefficient h
  norm_num [epsilon_keeps_coefficient] at htime

theorem epsilon_position (t : ℝ) :
    (ε ^ (t · τ)).position =
      (N.ε : ℂ) ^ (Complex.I * N.τ * t) := by
  change N.ball 1 t = _
  rw [N.ball_eq_eps]
  simp

theorem prime_position (p : PrimeBase) (t : ℝ) :
    (p ^ (t · τ)).position =
      (N.ε : ℂ) ^ (Complex.I * N.τ * (t / p.val : ℝ)) := by
  change N.ball p.val t = _
  rw [N.ball_eq_eps]
  congr 1
  push_cast
  ring

theorem epsilon_origin (t : ℝ) :
    (ε ^ (t · τ)).atOrigin ↔ ∃ n : ℤ, t = n := N.tick_iff t

theorem prime_origin (p : PrimeBase) (t : ℕ) :
    (p ^ ((t : ℝ) · τ)).atOrigin ↔ p.val ∣ t :=
  N.home_iff p.property.pos t

/-- Composition does not erase either input expression or its full time coefficient. -/
theorem composition_retains_inputs (p q : PrimeBase) (t : ℝ) :
    ((FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))).left = p ^ (t · τ) ∧
    ((FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))).right = q ^ (t · τ) :=
  ⟨rfl, rfl⟩

/-- The all-base expression retains every prime pair, with the same t. -/
theorem epsilon_composition_contains_pair (p q : PrimeBase) (t : ℝ) :
    ((FTNExpressions.Composition.mk (ε ^ (t · τ)) (ε ^ (t · τ)))).atPrimes p q =
      (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ))) := rfl

/-- The whole joint trajectory is available, even when its origin condition is false. -/
theorem composition_positions (p q : PrimeBase) (t : ℝ) :
    ((FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))).positions =
      ((p ^ (t · τ)).position, (q ^ (t · τ)).position) := rfl

theorem composition_is_origin_meeting (p q : PrimeBase) (t : ℝ) :
    (FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ))) ↔
      (p ^ (t · τ)).atOrigin ∧ (q ^ (t · τ)).atOrigin := by
  rfl

theorem composition_at_natural_time (p q : PrimeBase) (t : ℕ) :
    (FTNExpressions.Composition.mk (p ^ ((t : ℝ) · τ)) (q ^ ((t : ℝ) · τ))) ↔
      Nat.lcm p.val q.val ∣ t := by
  rw [composition_is_origin_meeting, prime_origin, prime_origin, Nat.lcm_dvd_iff]

theorem epsilon_distance (t : ℝ) :
    (ε ^ (t · τ)).distance = ε ^ (t · τ) := by
  unfold Expression.distance
  rw [epsilon_keeps_coefficient]
  have hb : (ε ^ (t · τ)).base.period = 1 := rfl
  rw [hb, Nat.cast_one, div_one]

theorem prime_distance (p : PrimeBase) (t : ℝ) :
    (p ^ (t · τ)).distance = ε ^ ((t / p.val) · τ) := rfl

/-- ε normalization preserves the position of every expression. -/
theorem Expression.distance_position (e : Expression) :
    e.distance.position = e.position := by
  change N.ball 1 (e.coefficient / e.base.period) =
    N.ball e.base.period e.coefficient
  unfold N.ball
  simp only [Nat.cast_one, div_one]
  congr 1
  push_cast
  ring

/-- ε normalization preserves exactly the origin condition. -/
theorem Expression.distance_origin (e : Expression) :
    e.distance.atOrigin ↔ e.atOrigin := by
  change e.distance.position = 1 ↔ e.position = 1
  rw [Expression.distance_position]

/-- Normalize the two distances to ε while retaining their composition. -/
noncomputable def Composition.distance (c : Composition) : Composition :=
  ⟨c.left.distance, c.right.distance⟩

/-- The normalized composition has exactly the same two positions. -/
theorem Composition.distance_positions (c : Composition) :
    c.distance.positions = c.positions := by
  change (c.left.distance.position, c.right.distance.position) =
    (c.left.position, c.right.position)
  rw [Expression.distance_position, Expression.distance_position]

/-- Normalizing to ε preserves composition; no equality of coefficients is added. -/
theorem Composition.distance_origin (c : Composition) :
    c.distance.atOrigin ↔ c.atOrigin := by
  change (c.left.distance.atOrigin ∧ c.right.distance.atOrigin) ↔
    (c.left.atOrigin ∧ c.right.atOrigin)
  rw [Expression.distance_origin, Expression.distance_origin]

/-- Both coefficients change under normalization at the same physical t. -/
theorem composition_distance (p q : PrimeBase) (t : ℝ) :
    ((FTNExpressions.Composition.mk (p ^ (t · τ)) (q ^ (t · τ)))).distance =
      (FTNExpressions.Composition.mk (ε ^ ((t / p.val) · τ)) (ε ^ ((t / q.val) · τ))) := rfl

private theorem speed (p : ℕ) (t : ℝ) :
    ‖deriv (N.spin' p) t‖ = N.τ / p := by
  rw [(N.hasDerivAt_continuous_spin p t).deriv, norm_mul]
  simp only [N.spin', N.norm_ball, one_mul, norm_div, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (show 0 < N.τ by unfold N.τ; positivity)]
  simp

/-- Differentiation of a native expression follows the original spin trajectory. -/
theorem position_derivative (b : Base) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (b ^ (t · τ)).position)
      ((b ^ (t · τ)).position * (Complex.I * N.τ / b.period)) t := by
  exact N.hasDerivAt_continuous_spin b.period t

/-- The ε coefficient agrees with the integral of angular speed divided by τ.
No turn count is recovered from an instantaneous position. -/
theorem distance_is_speed_integral (e : Expression) (ht : 0 ≤ e.coefficient) :
    N.integral (fun t => ‖deriv (fun t : ℝ => (e.base ^ (t · τ)).position) t‖) e.coefficient =
      e.distance.coefficient * N.τ := by
  change N.integral (fun t => ‖deriv (N.spin' e.base.period) t‖) e.coefficient = _
  simp_rw [speed]
  rw [N.integral_const _ ht]
  change N.τ / e.base.period * e.coefficient = e.coefficient / e.base.period * N.τ
  ring

end FTNExpressions

#print axioms FTNExpressions.epsilon_contains_prime
#print axioms FTNExpressions.epsilon_keeps_full_turn
#print axioms FTNExpressions.prime_position
#print axioms FTNExpressions.composition_is_origin_meeting
#print axioms FTNExpressions.composition_at_natural_time
#print axioms FTNExpressions.distance_is_speed_integral

#print axioms FTNExpressions.position_derivative

#print axioms FTNExpressions.composition_retains_inputs
#print axioms FTNExpressions.composition_positions

#print axioms FTNExpressions.epsilon_composition_contains_pair

#print axioms FTNExpressions.Expression.distance_position
#print axioms FTNExpressions.Expression.distance_origin
#print axioms FTNExpressions.Composition.distance_positions
#print axioms FTNExpressions.Composition.distance_origin
#print axioms FTNExpressions.composition_distance
