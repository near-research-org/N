import FTNSwayPDE
import FTNDistanceEquality
import FTNPairDirections

/-!
# What the two parts of the integral are

The first part of `FTNSwayPDE.swayIntegral` is the integral of
sway × decay × (ball 1's projection toward the origin). The second part is the
same with ball 1 turned back one more quarter turn before it is read. These
lemmas back that description; they are not used by the proof of the gap.

No power expression here has two variable amounts multiplied inside it: the
turned ball is written `N.ball 1 (-(u * x))`, and the link to the projection
reader is stated for a single amount `s`.
-/
open FTNNative FTNSwayPDE MeasureTheory Set
open scoped FTNSurfaceSyntax FTNDistanceEquality

namespace FTNProjectionParts

/-- The thing added at each amount of log clock: an amount times the position
of ball 1. -/
noncomputable def integrand (t u x : ℝ) : ℂ :=
  ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x))

theorem swayIntegral_is (t u : ℝ) :
    swayIntegral t u = ∫ x in Ioi (0 : ℝ), integrand t u x := rfl

/-- "First part" and "second part" are, by definition, the two coordinates of
that one integral. -/
theorem part₁_is (t u : ℝ) : part₁ t u = (swayIntegral t u).re := rfl
theorem part₂_is (t u : ℝ) : part₂ t u = (swayIntegral t u).im := rfl

theorem ball_eq (s : ℝ) : N.ball 1 s = Complex.exp (((N.τ * s : ℝ) : ℂ) * Complex.I) := by
  unfold N.ball
  congr 1
  push_cast
  ring

theorem ball_re (s : ℝ) : (N.ball 1 s).re = Real.cos (N.τ * s) := by
  rw [ball_eq, Complex.exp_ofReal_mul_I_re]

theorem ball_im (s : ℝ) : (N.ball 1 s).im = Real.sin (N.τ * s) := by
  rw [ball_eq, Complex.exp_ofReal_mul_I_im]

/-- The first coordinate of ball 1 is the backend reader "projection toward the
origin": +1 at zero turns, -1 at half a turn, 0 at a quarter turn. -/
theorem ball_re_is_originProjection (s : ℝ) :
    (N.ball 1 s).re = (ε^(s·τ)).originProjection := by
  rw [epsilon_projection, ball_re]

example : (ε^(0·τ)).originProjection = 1 := zero_turn_readings.2
example : (ε^((1/2)·τ)).originProjection = -1 := half_turn_projection
example : (ε^((1/4)·τ)).originProjection = 0 := quarter_turn_projection

/-- The second coordinate of ball 1 is the same reader after one more quarter
turn back. -/
theorem ball_im_is_quarter_back (s : ℝ) :
    (N.ball 1 s).im = (ε^((s - 1/4)·τ)).originProjection := by
  rw [epsilon_projection, ball_im]
  have h : N.τ * (s - 1 / 4) = N.τ * s - Real.pi / 2 := by
    unfold N.τ
    ring
  rw [h, Real.cos_sub_pi_div_two]

/-- The second coordinate of ball 1 is its first coordinate one quarter turn
further back. -/
theorem ball_im_eq_re_quarter_back (s : ℝ) :
    (N.ball 1 s).im = (N.ball 1 (s - 1 / 4)).re := by
  rw [ball_im_is_quarter_back, ← ball_re_is_originProjection]

/-- Where the integral exists, the first part is the integral of
sway × decay × (the projection toward the origin of ball 1 turned back). -/
theorem part₁_eq_projection_integral {t u : ℝ}
    (h : IntegrableOn (integrand t u) (Ioi 0)) :
    part₁ t u = ∫ x in Ioi (0 : ℝ),
      N.sway x * Real.exp (-(N.τ * t * x)) * (N.ball 1 (-(u * x))).re := by
  rw [part₁_is, swayIntegral_is]
  have hre := integral_re (𝕜 := ℂ) h
  rw [show (∫ x in Ioi (0 : ℝ), integrand t u x).re =
      RCLike.re (∫ x in Ioi (0 : ℝ), integrand t u x) from rfl, ← hre]
  apply integral_congr_ae
  filter_upwards with x
  show (integrand t u x).re = _
  unfold integrand
  rw [Complex.re_ofReal_mul]

/-- Where the integral exists, the second part is the same integral with
ball 1 turned back one more quarter turn before it is read. -/
theorem part₂_eq_projection_integral {t u : ℝ}
    (h : IntegrableOn (integrand t u) (Ioi 0)) :
    part₂ t u = ∫ x in Ioi (0 : ℝ),
      N.sway x * Real.exp (-(N.τ * t * x)) * (N.ball 1 (-(u * x) - 1 / 4)).re := by
  rw [part₂_is, swayIntegral_is]
  have him := integral_im (𝕜 := ℂ) h
  rw [show (∫ x in Ioi (0 : ℝ), integrand t u x).im =
      RCLike.im (∫ x in Ioi (0 : ℝ), integrand t u x) from rfl, ← him]
  apply integral_congr_ae
  filter_upwards with x
  show (integrand t u x).im = _
  rw [← ball_im_eq_re_quarter_back]
  unfold integrand
  rw [Complex.im_ofReal_mul]

/-- The integral is its first part along the origin direction plus its second
part along the direction a quarter turn from there. -/
theorem point_two_readings (t u : ℝ) :
    swayIntegral t u =
      (part₁ t u : ℂ) * (ε^(0·τ)).position + (part₂ t u : ℂ) * (ε^((1/4)·τ)).position := by
  have h0 : (ε^(0·τ)).position = 1 := by
    apply Complex.ext
    · have := zero_turn_readings.2
      simpa [Expression.originProjection] using this
    · show (N.ball 1 ((ε^(0·τ)).epsilonAmount)).im = _
      rw [epsilon_amount, ball_im]
      simp
  have h1 : (ε^((1/4)·τ)).position = Complex.I := by
    apply Complex.ext
    · have := quarter_turn_projection
      simpa [Expression.originProjection] using this
    · show (N.ball 1 ((ε^((1/4)·τ)).epsilonAmount)).im = _
      rw [epsilon_amount, ball_im]
      have h : N.τ * (1 / 4) = Real.pi / 2 := by
        unfold N.τ
        ring
      rw [h]
      simp
  rw [h0, h1, part₁_is, part₂_is, mul_one]
  exact (Complex.re_add_im _).symm

end FTNProjectionParts

#print axioms FTNProjectionParts.part₁_eq_projection_integral
#print axioms FTNProjectionParts.part₂_eq_projection_integral
#print axioms FTNProjectionParts.point_two_readings
