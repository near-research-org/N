import FTN

/-!
Exact probability calculation from `physics/ToE/src/suite/chsh.py`.
The script explicitly chooses a fair first result and resets the shared frame
to that result's axis; the second result uses the cos² half-angle rule opposite
the first. These choices are part of the model below, not consequences of FTN.
The proofs replace Monte Carlo averages with exact statements for this model.
-/
namespace Physics.SharedFrame

/-- `true` denotes +1 and `false` denotes -1. -/
def sign (result : Bool) : ℝ := if result then 1 else -1

/-- The exact conditional probability coded in shared() and bmean().
When the first result is positive, the other spin's axis is shifted by pi. -/
noncomputable def conditionalPlus (a b : ℝ) (first : Bool) : ℝ :=
  Real.cos (((a + (if first then Real.pi else 0)) - b) / 2) ^ 2

/-- Fair first outcome, followed by the specified conditional reset law. -/
noncomputable def jointWeight (a b : ℝ) (first second : Bool) : ℝ :=
  (1 / 2) * (if second then conditionalPlus a b first else 1 - conditionalPlus a b first)

theorem cos_half_square (x : ℝ) : Real.cos (x / 2) ^ 2 = (1 + Real.cos x) / 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

theorem conditional_negative_first (a b : ℝ) :
    conditionalPlus a b false = (1 + Real.cos (a - b)) / 2 := by
  simp only [conditionalPlus, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact cos_half_square (a - b)

theorem conditional_positive_first (a b : ℝ) :
    conditionalPlus a b true = (1 - Real.cos (a - b)) / 2 := by
  simp only [conditionalPlus, ↓reduceIte]
  rw [cos_half_square, show a + Real.pi - b = (a - b) + Real.pi by ring,
    Real.cos_add_pi]
  ring

/-- The four joint probabilities: equal signs have weight (1-cos)/4. -/
theorem joint_table (a b : ℝ) :
    jointWeight a b true true = (1 - Real.cos (a - b)) / 4 ∧
    jointWeight a b true false = (1 + Real.cos (a - b)) / 4 ∧
    jointWeight a b false true = (1 + Real.cos (a - b)) / 4 ∧
    jointWeight a b false false = (1 - Real.cos (a - b)) / 4 := by
  simp only [jointWeight, ↓reduceIte, Bool.false_eq_true,
    conditional_positive_first, conditional_negative_first]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem joint_nonnegative (a b : ℝ) (x y : Bool) : 0 ≤ jointWeight a b x y := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := joint_table a b
  cases x <;> cases y <;> simp only [hpp, hpm, hmp, hmm]
  all_goals nlinarith [Real.neg_one_le_cos (a - b), Real.cos_le_one (a - b)]

theorem joint_normalized (a b : ℝ) :
    jointWeight a b true true + jointWeight a b true false +
    jointWeight a b false true + jointWeight a b false false = 1 := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := joint_table a b
  rw [hpp, hpm, hmp, hmm]
  ring

/-- The second plus-result probability is 1/2 for every first setting. -/
theorem second_marginal_fair (a b : ℝ) :
    jointWeight a b true true + jointWeight a b false true = 1 / 2 := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := joint_table a b
  rw [hpp, hmp]
  ring

noncomputable def secondMean (a b : ℝ) : ℝ :=
  jointWeight a b true true - jointWeight a b true false +
  jointWeight a b false true - jointWeight a b false false

theorem second_mean_zero (a b : ℝ) : secondMean a b = 0 := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := joint_table a b
  unfold secondMean
  rw [hpp, hpm, hmp, hmm]
  ring

/-- This model's marginal is independent of the first measurement setting.
This proves the script's stated marginal check, not arbitrary operational
no-signalling properties of an unspecified FTN measurement dynamics. -/
theorem second_mean_setting_independent (a a' b : ℝ) :
    secondMean a b = secondMean a' b := by
  rw [second_mean_zero, second_mean_zero]

/-- The same reset law with first-plus weight `w`. It is a probability model
when `0 ≤ w ≤ 1`; the algebraic identity below holds for every real w. -/
noncomputable def secondMeanWithWeight (w a b : ℝ) : ℝ :=
  w * (2 * conditionalPlus a b true - 1) +
  (1 - w) * (2 * conditionalPlus a b false - 1)

theorem weighted_second_mean (w a b : ℝ) :
    secondMeanWithWeight w a b = (1 - 2 * w) * Real.cos (a - b) := by
  unfold secondMeanWithWeight
  rw [conditional_positive_first, conditional_negative_first]
  ring

/-- Fairness is necessary as well as sufficient for the claimed zero marginal
at every setting, within this reset model. FTN still has to supply this law. -/
theorem zero_marginal_iff_fair (w : ℝ) :
    (∀ a b : ℝ, secondMeanWithWeight w a b = 0) ↔ w = 1 / 2 := by
  constructor
  · intro h
    have h0 := h 0 0
    rw [weighted_second_mean] at h0
    norm_num at h0
    linarith
  · intro hw
    subst w
    intro a b
    rw [weighted_second_mean]
    norm_num

noncomputable def correlation (a b : ℝ) : ℝ :=
  jointWeight a b true true - jointWeight a b true false -
  jointWeight a b false true + jointWeight a b false false

theorem correlation_eq (a b : ℝ) : correlation a b = -Real.cos (a - b) := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := joint_table a b
  unfold correlation
  rw [hpp, hpm, hmp, hmm]
  ring

noncomputable def score (a a' b b' : ℝ) : ℝ :=
  |correlation a b - correlation a b' + correlation a' b + correlation a' b'|

/-- Exactly the four angles in chsh.py: no sampling error. -/
theorem chosen_angles_score :
    score 0 (Real.pi / 2) (Real.pi / 4) (3 * Real.pi / 4) = 2 * Real.sqrt 2 := by
  have hthree : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  unfold score
  simp only [correlation_eq, zero_sub, Real.cos_neg]
  rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
    show Real.pi / 2 - 3 * Real.pi / 4 = -(Real.pi / 4) by ring]
  rw [Real.cos_neg, Real.cos_pi_div_four, hthree]
  rw [abs_of_nonpos]
  · ring
  · nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- A fixed collection of four binary answers gives exactly 2 in magnitude.
The shared-frame model above instead specifies a reset-dependent joint law. -/
theorem fixed_answers_score (a a' b b' : Bool) :
    |sign a * sign b - sign a * sign b' + sign a' * sign b + sign a' * sign b'| = 2 := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> norm_num [sign]

end Physics.SharedFrame

#print axioms Physics.SharedFrame.conditional_negative_first
#print axioms Physics.SharedFrame.conditional_positive_first
#print axioms Physics.SharedFrame.joint_table
#print axioms Physics.SharedFrame.joint_nonnegative
#print axioms Physics.SharedFrame.joint_normalized
#print axioms Physics.SharedFrame.second_marginal_fair
#print axioms Physics.SharedFrame.second_mean_zero
#print axioms Physics.SharedFrame.second_mean_setting_independent
#print axioms Physics.SharedFrame.weighted_second_mean
#print axioms Physics.SharedFrame.zero_marginal_iff_fair
#print axioms Physics.SharedFrame.correlation_eq
#print axioms Physics.SharedFrame.chosen_angles_score
#print axioms Physics.SharedFrame.fixed_answers_score
