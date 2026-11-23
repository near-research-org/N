import FTNSwayPDE

/-!
# Turning ball 1 the other way mirrors the sway integral

`FTNSwayPDE.swayIntegral t u` pairs the (real) sway and the (real) decay with
ball 1 turned back by `u` turns per unit of log clock. Turning ball 1 the other
way (`u ↦ -u`) replaces the integrand by its complex conjugate, so the integral
is mirrored: its first part is unchanged and its second part changes sign.
Consequently the PDE at `(t, u)` and the PDE at `(t, -u)` are the same
statement, and the PDE only needs checking for `0 ≤ u`.

Nothing here needs a convergence hypothesis: conjugation commutes with the
Bochner integral unconditionally (`integral_conj`).
-/
namespace FTNSpinSymmetry
open Complex Set MeasureTheory

/-- Ball 1 run backwards is the mirror image of ball 1. -/
theorem ball_one_neg (y : ℝ) : N.ball 1 (-y) = (starRingEnd ℂ) (N.ball 1 y) := by
  unfold N.ball
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast,
    Complex.ofReal_neg]
  ring

/-- The integrand at `-u` is the mirror image of the integrand at `u`. -/
theorem integrand_neg (t u x : ℝ) :
    ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(-u * x)) =
      (starRingEnd ℂ)
        (((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x))) := by
  have hx : -(-u * x) = -(-(u * x)) := by ring
  rw [map_mul, Complex.conj_ofReal, ← ball_one_neg, hx]

/-- **The mirror.** Turning ball 1 the other way conjugates the sway integral.
No convergence hypothesis is needed. -/
theorem swayIntegral_neg (t u : ℝ) :
    FTNSwayPDE.swayIntegral t (-u) = (starRingEnd ℂ) (FTNSwayPDE.swayIntegral t u) := by
  have hfun :
      (fun x : ℝ =>
        ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(-u * x))) =
      fun x : ℝ =>
        (starRingEnd ℂ)
          (((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x))) :=
    funext fun x => integrand_neg t u x
  unfold FTNSwayPDE.swayIntegral
  rw [hfun]
  exact integral_conj

/-- The first part is even in `u`. -/
theorem part₁_neg (t u : ℝ) : FTNSwayPDE.part₁ t (-u) = FTNSwayPDE.part₁ t u := by
  unfold FTNSwayPDE.part₁
  rw [swayIntegral_neg, Complex.conj_re]

/-- The second part is odd in `u`. -/
theorem part₂_neg (t u : ℝ) : FTNSwayPDE.part₂ t (-u) = -FTNSwayPDE.part₂ t u := by
  unfold FTNSwayPDE.part₂
  rw [swayIntegral_neg, Complex.conj_im]

/-- The linear reflection `(x, y) ↦ (x, -y)` of the plane of pairs. -/
noncomputable def reflect : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem reflect_apply (p : ℝ × ℝ) : reflect p = (p.1, -p.2) := rfl

theorem rates_apply (a b : ℝ) (p : ℝ × ℝ) :
    FTNSwayPDE.rates a b p = (a * p.1 - b * p.2, b * p.1 + a * p.2) := rfl

/-- Reflecting the input and the output of `rates a b` gives `rates a (-b)`. -/
theorem reflect_rates_reflect (a b : ℝ) :
    reflect.comp ((FTNSwayPDE.rates a b).comp reflect) = FTNSwayPDE.rates a (-b) := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.comp_apply, reflect_apply, rates_apply, Prod.mk.injEq]
  constructor <;> ring

/-- The pair of parts commutes with the reflection: reflecting `u`, reading the
parts, and reflecting the second part gives the parts back. -/
theorem parts_eq_reflect_parts_reflect :
    (fun p : ℝ × ℝ => (FTNSwayPDE.part₁ p.1 p.2, FTNSwayPDE.part₂ p.1 p.2)) =
      (⇑reflect : ℝ × ℝ → ℝ × ℝ) ∘
        ((fun p : ℝ × ℝ => (FTNSwayPDE.part₁ p.1 p.2, FTNSwayPDE.part₂ p.1 p.2)) ∘
          (⇑reflect : ℝ × ℝ → ℝ × ℝ)) := by
  funext p
  simp only [Function.comp_apply, reflect_apply, part₁_neg, part₂_neg, neg_neg]

/-- **The PDE is mirrored.** If the PDE holds at `(t, u)` with rates `a`, `b`,
it holds at `(t, -u)` with rates `a`, `-b`. -/
theorem pdeAt_neg {t u : ℝ} (h : FTNSwayPDE.PDEAt t u) : FTNSwayPDE.PDEAt t (-u) := by
  obtain ⟨a, b, hF⟩ := h
  refine ⟨a, -b, ?_⟩
  have hpt : reflect (t, -u) = (t, u) := by
    rw [reflect_apply, neg_neg]
  have hF' : HasFDerivAt
      (fun p : ℝ × ℝ => (FTNSwayPDE.part₁ p.1 p.2, FTNSwayPDE.part₂ p.1 p.2))
      (FTNSwayPDE.rates a b) (reflect (t, -u)) := by
    rw [hpt]
    exact hF
  have hcomp : HasFDerivAt
      ((⇑reflect : ℝ × ℝ → ℝ × ℝ) ∘
        ((fun p : ℝ × ℝ => (FTNSwayPDE.part₁ p.1 p.2, FTNSwayPDE.part₂ p.1 p.2)) ∘
          (⇑reflect : ℝ × ℝ → ℝ × ℝ)))
      (reflect.comp ((FTNSwayPDE.rates a b).comp reflect)) (t, -u) :=
    reflect.hasFDerivAt.comp (t, -u) (hF'.comp (t, -u) reflect.hasFDerivAt)
  rw [reflect_rates_reflect] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq parts_eq_reflect_parts_reflect)

/-- The PDE at `(t, -u)` and at `(t, u)` are the same statement. -/
theorem pdeAt_neg_iff (t u : ℝ) : FTNSwayPDE.PDEAt t (-u) ↔ FTNSwayPDE.PDEAt t u := by
  constructor
  · intro h
    have h' := pdeAt_neg h
    rwa [neg_neg] at h'
  · exact pdeAt_neg

/-- The PDE only needs checking for `0 ≤ u`. -/
theorem selfGap_of_nonneg
    (h : ∀ t u : ℝ, 0 < t → 0 ≤ u → FTNSwayPDE.PDEAt t u) : FTNSwayPDE.SelfGap := by
  intro t u ht
  rcases le_total 0 u with hu | hu
  · exact h t u ht hu
  · have h' := pdeAt_neg (h t (-u) ht (neg_nonneg.mpr hu))
    rwa [neg_neg] at h'

end FTNSpinSymmetry
#print axioms FTNSpinSymmetry.swayIntegral_neg
#print axioms FTNSpinSymmetry.part₁_neg
#print axioms FTNSpinSymmetry.part₂_neg
#print axioms FTNSpinSymmetry.pdeAt_neg
#print axioms FTNSpinSymmetry.pdeAt_neg_iff
#print axioms FTNSpinSymmetry.selfGap_of_nonneg
