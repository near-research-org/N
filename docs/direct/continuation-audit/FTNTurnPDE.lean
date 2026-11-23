import FTNRangeGap
import FTNProjectionParts

/-!
# The two equalities with no reversed turn

The pair form of `FTNGapPDE.RatePairPDE` has one reversed amount,
`ε^((-b)·τ)`. Here the same statement is written with turns of one handedness
only. The integral is read after ball 1 has turned back a further fraction of
a turn: at no further turn (`ε^(0·τ)`), a quarter turn (`ε^((1/4)·τ)`) and
three quarters (`ε^((3/4)·τ)`). The rule is: changing `u` gives the same
derivative as changing `t`, read three quarters of a turn further on. For the
quarter-turn reading, three quarters further is a whole turn: back at the
first reading.

The reversed amount of the pair form is the three-quarter reading: a half
turn on from the quarter-turn reading.
-/
namespace FTNTurnPDE
open FTNNative FTNSwayPDE FTNGapPDE
open scoped FTNSurfaceSyntax FTNDistanceEquality

/-- The integral read after ball 1 has turned back a further `q` turns. -/
noncomputable def readAt (q t u : ℝ) : ℝ := (swayIntegral t u * N.ball 1 (-q)).re

theorem readAt_eq (q t u : ℝ) :
    readAt q t u = part₁ t u * Real.cos (N.τ * q) + part₂ t u * Real.sin (N.τ * q) := by
  unfold readAt part₁ part₂
  rw [Complex.mul_re, FTNProjectionParts.ball_re, FTNProjectionParts.ball_im]
  have h : N.τ * -q = -(N.τ * q) := by ring
  rw [h, Real.cos_neg, Real.sin_neg]
  ring

/-- With no further turn it is the first part. -/
theorem readAt_zero (t u : ℝ) : readAt 0 t u = part₁ t u := by
  rw [readAt_eq]
  simp

/-- A quarter turn further it is the second part. -/
theorem readAt_quarter (t u : ℝ) : readAt (1 / 4) t u = part₂ t u := by
  rw [readAt_eq]
  have h : N.τ * (1 / 4) = Real.pi / 2 := by
    unfold N.τ
    ring
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Three quarters of a turn further it is the second part reversed: a half
turn on from the quarter-turn reading. -/
theorem readAt_three_quarters (t u : ℝ) : readAt (3 / 4) t u = -part₂ t u := by
  rw [readAt_eq]
  have h : N.τ * (3 / 4) = Real.pi / 2 + Real.pi := by
    unfold N.τ
    ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- A half turn further it is the first part reversed. -/
theorem readAt_half (t u : ℝ) : readAt (1 / 2) t u = -part₁ t u := by
  rw [readAt_eq]
  have h : N.τ * (1 / 2) = Real.pi := by
    unfold N.τ
    ring
  rw [h, Real.cos_pi, Real.sin_pi]
  ring

/-- A whole turn further changes nothing. -/
theorem readAt_add_one (q t u : ℝ) : readAt (q + 1) t u = readAt q t u := by
  rw [readAt_eq, readAt_eq]
  have h : N.τ * (q + 1) = N.τ * q + 2 * Real.pi := by
    unfold N.τ
    ring
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Three quarters on from the quarter-turn reading is the first reading. -/
theorem readAt_quarter_add_three_quarters (t u : ℝ) :
    readAt (1 / 4 + 3 / 4) t u = readAt 0 t u := by
  have h : (1 : ℝ) / 4 + 3 / 4 = 0 + 1 := by norm_num
  rw [h, readAt_add_one]

/-- The fraction of a turn is the same on any base: ball `p` after `q` of its
own turns points where ball 1 points after `q` turns. -/
theorem ball_own_turns {p : ℕ} (hp : 0 < p) (q : ℝ) : N.ball p (p * q) = N.ball 1 q := by
  unfold N.ball
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  congr 1
  push_cast
  field_simp

/-- The reading, recorded as the amount next to τ. -/
noncomputable def reading (q t u : ℝ) : Expression := ε^((readAt q t u)·τ)

theorem reading_amount (q t u : ℝ) : (reading q t u).epsilonAmount = readAt q t u := by
  simp [reading, epsilon_amount]

/-- The first two readings are the two parts of `FTNGapPDE.integral`. -/
theorem reading_zero (t u : ℝ) : reading 0 t u = (integral t u).1 := by
  show DistanceEq _ _
  simp [DistanceEq, reading_amount, integral_fst_amount, readAt_zero]

theorem reading_quarter (t u : ℝ) : reading (1 / 4) t u = (integral t u).2 := by
  show DistanceEq _ _
  unfold DistanceEq
  rw [reading_amount, integral_snd_amount, readAt_quarter]

/-- **The two equalities at one pair, with no reversed turn.**

                  ε^(v·τ)     ε^(w·τ)     ε^(x·τ)
    read at:      ε^(0·τ)     ε^((1/4)·τ) ε^((3/4)·τ)
    changing t:   ε^(a·τ)     ε^(b·τ)     ε^(e·τ)
    changing u:   ε^(c·τ)     ε^(d·τ)

    ε^(c·τ) = ε^(e·τ)         ε^(d·τ) = ε^(a·τ)

The first two readings have one joint derivative at the pair (`RatesAt`). -/
def QuarterTurnPDE (t u : ℝ) : Prop :=
  ∃ a b c d e : ℝ,
    RatesAt t u (ε^(a·τ)) (ε^(b·τ)) (ε^(c·τ)) (ε^(d·τ)) ∧
      HasDerivAt (fun y : ℝ => (reading (3 / 4) y u).epsilonAmount) (ε^(e·τ)).epsilonAmount t ∧
      ε^(c·τ) = ε^(e·τ) ∧ ε^(d·τ) = ε^(a·τ)

/-- From the joint derivative of the two parts: the second part's derivative
changing `t` alone. -/
theorem hasDerivAt_part₂_of_ratesAt {t u a b c d : ℝ}
    (hr : RatesAt t u (ε^(a·τ)) (ε^(b·τ)) (ε^(c·τ)) (ε^(d·τ))) :
    HasDerivAt (fun y : ℝ => part₂ y u) b t := by
  unfold RatesAt at hr
  simp only [integral_fst_amount, integral_snd_amount, epsilon_amount] at hr
  have hline : HasDerivAt (fun y : ℝ => (y, u)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  have hcomp := hr.comp_hasDerivAt t hline
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hcomp
  have hb : (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (((a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (b • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) ((1 : ℝ), (0 : ℝ))) = b := by
    simp
  rw [hb] at hsnd
  exact hsnd

theorem three_quarters_fun (u : ℝ) :
    (fun y : ℝ => (reading (3 / 4) y u).epsilonAmount) = fun y : ℝ => -part₂ y u := by
  funext y
  rw [reading_amount, readAt_three_quarters]

/-- The form with no reversed turn is exactly the pair form. -/
theorem quarterTurnPDE_iff (t u : ℝ) : QuarterTurnPDE t u ↔ RatePairPDE t u := by
  constructor
  · rintro ⟨a, b, c, d, e, hr, he, hce, hda⟩
    have hce' : c = e := by simpa [DistanceEq, epsilon_amount] using hce
    have hda' : d = a := by simpa [DistanceEq, epsilon_amount] using hda
    rw [three_quarters_fun, epsilon_amount] at he
    have heb : e = -b := he.unique (hasDerivAt_part₂_of_ratesAt hr).neg
    refine ⟨a, b, c, d, hr, ?_, ?_⟩
    · show DistanceEq _ _
      simp [DistanceEq, epsilon_amount, hda']
    · show DistanceEq _ _
      simp [DistanceEq, epsilon_amount, hce', heb]
  · rintro ⟨a, b, c, d, hr, had, hcb⟩
    have had' : a = d := by simpa [DistanceEq, epsilon_amount] using had
    have hcb' : c = -b := by simpa [DistanceEq, epsilon_amount] using hcb
    refine ⟨a, b, c, d, c, hr, ?_, ?_, ?_⟩
    · rw [three_quarters_fun, epsilon_amount, hcb']
      exact (hasDerivAt_part₂_of_ratesAt hr).neg
    · show DistanceEq _ _
      rfl
    · show DistanceEq _ _
      simp [DistanceEq, epsilon_amount, had']

end FTNTurnPDE
#print axioms FTNTurnPDE.quarterTurnPDE_iff
#print axioms FTNTurnPDE.readAt_three_quarters
#print axioms FTNTurnPDE.readAt_quarter_add_three_quarters
#print axioms FTNTurnPDE.ball_own_turns
