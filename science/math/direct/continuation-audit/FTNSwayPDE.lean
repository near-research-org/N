import FTNRemoveExcludedPoint

/-!
# The RH gap as a PDE on FTN's own log clock

The sway (the running sum of the spins, +1, −1 and 0, one per tick, carried to
the log clock in units of the root) and ball 1 are from `FTN.lean`. The decay,
the integral with no end bound and the backend `point` are ordinary
mathematics. Of the two variables, `u` is a number of turns: ball 1 turns back `u` turns for every turn
of the log clock. `t` is not a number of turns: it sets how strong the decay
is. The decay is written with the ordinary exponential, as FTN.lean's own sway
is, and with `N.τ` as the number 2π. No power expression is formed in this
file.
-/
namespace FTNSwayPDE
open Complex Set MeasureTheory
open FTNNative FTNInverseExtensionAudit FTNContinuationPDEAudit FTNRemoveExcludedPoint

/-- The integral, over the log clock from zero on with no end bound, of the
sway times a decay times the position of ball 1. `t` sets the decay, the factor
`exp(-(τ·t·x))` with τ the number 2π. `u` turns ball 1 back `u` turns for every
turn of the log clock. Lean gives the value zero when the integral does not
exist. -/
noncomputable def swayIntegral (t u : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x))

/-- Backend bookkeeping only: where the pair sits for the classical bridge.
The half is the root already inside the sway. -/
noncomputable def point (t u : ℝ) : ℂ := ⟨1 / 2 + N.τ * t, N.τ * u⟩

theorem point_eq (t u : ℝ) : point t u = (1 / 2 : ℂ) + N.τ * t + I * (N.τ * u) := by
  apply Complex.ext <;> simp [point]

theorem integrand_eq (t u x : ℝ) :
    Real.exp x • (((Real.exp x : ℝ) : ℂ) ^ (-(point t u) - 1) •
        (((N.walk ⌊Real.exp x⌋₊ : ℤ) : ℝ) : ℂ)) =
      ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x)) := by
  have hcpow : ((Real.exp x : ℝ) : ℂ) ^ (-(point t u) - 1) =
      cexp ((x : ℂ) * (-(point t u) - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  rw [hcpow, point_eq]
  unfold N.sway N.ball
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  simp only [div_one]
  have g1 : ∀ W p q : ℂ, cexp p * (cexp q * W) = W * cexp (p + q) := by
    intro W p q; rw [Complex.exp_add]; ring
  have g2 : ∀ W a b c : ℂ, W / cexp a * cexp b * cexp c = W * cexp (-a + b + c) := by
    intro W a b c; rw [Complex.exp_add, Complex.exp_add, Complex.exp_neg]; ring
  rw [g1, g2]
  congr 2
  ring

theorem sway_zero_before_start {x : ℝ} (hx : x < 0) : N.sway x = 0 := by
  have hn : ⌊Real.exp x⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr hx)
  simp [N.sway, hn, N.walk]

/-- The swayIntegral is the classical bridge's transform, exactly, wherever both
are evaluated. This needs no convergence hypothesis. -/
theorem point_mul_integral (t u : ℝ) :
    point t u * swayIntegral t u = nativeTransform (point t u) := by
  unfold nativeTransform
  congr 1
  unfold mellin swayIntegral
  have h1 := (integral_comp_exp (fun y : ℝ => ((y : ℂ) ^ (-(point t u) - 1)) •
      ((ruleDistance ⌊y⌋₊).epsilonAmount : ℂ))).symm
  rw [h1]
  simp only [ruleDistance_eq_walk, integrand_eq]
  rw [← integral_Ici_eq_integral_Ioi]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : x < 0 := lt_of_not_ge hx
  simp [sway_zero_before_start hx']

/-- The joint rate of the two parts of the swayIntegral. Varying `t` gives rates
`a` and `b`. Varying `u` gives rates `-b` and `a`. -/
noncomputable def rates (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem rates_vary_first (a b : ℝ) : rates a b (1, 0) = (a, b) := by
  simp [rates]

theorem rates_vary_second (a b : ℝ) : rates a b (0, 1) = (-b, a) := by
  simp [rates]

/-- The extension form: two real quantities `v`, `w` of the two variables `t`, `u`:
* wherever the integral is known to exist (`1/2 < τ·t`) they are its two parts;
* for every positive `t` they have a joint rate of the form `rates a b`:
  vary `t` and the rates are `a`, `b`; vary `u` and they are `-b`, `a`. -/
def ExtensionGap : Prop :=
  ∃ v w : ℝ → ℝ → ℝ,
    (∀ t u : ℝ, 0 < t → ∃ a b : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => (v p.1 p.2, w p.1 p.2)) (rates a b) (t, u)) ∧
    (∀ t u : ℝ, 1 / 2 < N.τ * t → v t u = (swayIntegral t u).re ∧ w t u = (swayIntegral t u).im)

theorem tau_pos : (0 : ℝ) < N.τ := by
  unfold N.τ
  positivity

/-- The first and second part of the integral, as real amounts. -/
noncomputable def part₁ (t u : ℝ) : ℝ := (swayIntegral t u).re
noncomputable def part₂ (t u : ℝ) : ℝ := (swayIntegral t u).im

/-- **The PDE at one pair.** The integral's two parts have a joint rate there
of the form `rates a b`: vary `t` and the rates are `a`, `b`; vary `u` and
they are `-b`, `a`. -/
def PDEAt (t u : ℝ) : Prop :=
  ∃ a b : ℝ, HasFDerivAt (fun p : ℝ × ℝ => (part₁ p.1 p.2, part₂ p.1 p.2)) (rates a b) (t, u)

/-- The pair-form PDE at every pair with positive `t`, stated on the integral
itself. Nothing is extended and no other function appears. -/
def SelfGap : Prop := ∀ t u : ℝ, 0 < t → PDEAt t u

theorem point_ne_zero {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : point t u ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [point, Complex.zero_re] at h'
  have := mul_nonneg tau_pos.le ht
  linarith

theorem swayIntegral_eq {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    swayIntegral t u = nativeTransform (point t u) / point t u := by
  rw [← point_mul_integral, mul_div_cancel_left₀ _ (point_ne_zero ht u)]

/-- A complex-differentiable `K` read at `point` has rates of the PDE form. -/
theorem hasFDerivAt_parts_of_differentiableAt {K : ℂ → ℂ} {t u : ℝ}
    (hK : DifferentiableAt ℂ K (point t u)) :
    HasFDerivAt (fun p : ℝ × ℝ => ((K (point p.1 p.2)).re, (K (point p.1 p.2)).im))
      (rates (N.τ * (deriv K (point t u)).re) (N.τ * (deriv K (point t u)).im)) (t, u) := by
  let ψL : ℝ × ℝ →L[ℝ] ℂ :=
    (N.τ : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (I * (N.τ : ℂ)) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hψ : HasFDerivAt (fun p : ℝ × ℝ => point p.1 p.2) ψL (t, u) := by
    have he : (fun p : ℝ × ℝ => point p.1 p.2) = fun p => (1 / 2 : ℂ) + ψL p := by
      funext p
      rw [point_eq]
      simp [ψL]
      ring
    rw [he]
    exact ψL.hasFDerivAt.const_add _
  have hKr : HasFDerivAt K
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv K (point t u))).restrictScalars ℝ)
      (point t u) :=
    hK.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp (t, u)
    (hKr.comp (t, u) hψ)
  have hL : rates (N.τ * (deriv K (point t u)).re) (N.τ * (deriv K (point t u)).im) =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv K (point t u))).restrictScalars ℝ).comp ψL) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · simp [rates, ψL]
      ring
    · simp [rates, ψL]
      ring
  rw [hL]
  exact hcomp

/-- If near a pair the integral is a complex-differentiable `K` read at
`point`, the PDE holds at that pair. -/
theorem pdeAt_of_differentiableAt {K : ℂ → ℂ} {t u : ℝ}
    (hK : DifferentiableAt ℂ K (point t u))
    (heq : ∀ᶠ p : ℝ × ℝ in nhds (t, u), swayIntegral p.1 p.2 = K (point p.1 p.2)) :
    PDEAt t u := by
  refine ⟨_, _, (hasFDerivAt_parts_of_differentiableAt hK).congr_of_eventuallyEq ?_⟩
  filter_upwards [heq] with p hp
  simp only [part₁, part₂, hp]

theorem RH_of_extensionGap (h : ExtensionGap) : RiemannHypothesis := by
  obtain ⟨v, w, hrate, hdata⟩ := h
  have hτ : (N.τ : ℝ) ≠ 0 := tau_pos.ne'
  let P : ℝ × ℝ → ℝ × ℝ := fun p => (v p.1 p.2, w p.1 p.2)
  let φ : ℂ → ℝ × ℝ := fun z => ((z.re - 1 / 2) / N.τ, z.im / N.τ)
  let H : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm (P (φ z))
  apply RH_iff_holomorphic_continuation.mpr
  refine ⟨fun z => z * H z, ?_, ?_⟩
  · intro z hz
    have hre : (1 : ℝ) / 2 < z.re := hz.1
    obtain ⟨a, b, hP⟩ := hrate ((z.re - 1 / 2) / N.τ) (z.im / N.τ)
      (div_pos (by linarith) tau_pos)
    let φL : ℂ →L[ℝ] ℝ × ℝ :=
      ((1 / N.τ) • Complex.reCLM).prod ((1 / N.τ) • Complex.imCLM)
    have hφ : HasFDerivAt φ φL z := by
      have h1 : HasFDerivAt (fun z : ℂ => (z.re - 1 / 2) / N.τ) ((1 / N.τ) • Complex.reCLM) z := by
        have h3 := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const (1 / 2 : ℝ)).const_smul (1 / N.τ)
        have he : (fun z : ℂ => (z.re - 1 / 2) / N.τ) =
            fun z : ℂ => (1 / N.τ) • (Complex.reCLM z - 1 / 2) := by
          funext y
          simp [div_eq_inv_mul]
        rw [he]
        exact h3
      have h2 : HasFDerivAt (fun z : ℂ => z.im / N.τ) ((1 / N.τ) • Complex.imCLM) z := by
        have h3 := (Complex.imCLM.hasFDerivAt (x := z)).const_smul (1 / N.τ)
        have he : (fun z : ℂ => z.im / N.τ) = fun z : ℂ => (1 / N.τ) • Complex.imCLM z := by
          funext y
          simp [div_eq_inv_mul]
        rw [he]
        exact h3
      exact h1.prodMk h2
    have hH : HasFDerivAt H
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp ((rates a b).comp φL)) z :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp z (hP.comp z hφ)
    have hc : DifferentiableAt ℂ H z := by
      apply differentiableAt_complex_iff_differentiableAt_real.mpr
      refine ⟨hH.differentiableAt, ?_⟩
      rw [hH.fderiv]
      apply Complex.ext
      · simp [rates, φL, Complex.equivRealProdCLM_symm_apply]
      · simp [rates, φL, Complex.equivRealProdCLM_symm_apply]
    exact (differentiableAt_id.mul hc).differentiableWithinAt
  · intro s hs
    have hdom : 1 / 2 < N.τ * ((s.re - 1 / 2) / N.τ) := by
      rw [mul_div_cancel₀ _ hτ]
      linarith
    obtain ⟨hv, hw⟩ := hdata ((s.re - 1 / 2) / N.τ) (s.im / N.τ) hdom
    have hp : point ((s.re - 1 / 2) / N.τ) (s.im / N.τ) = s := by
      apply Complex.ext
      · simp only [point]
        rw [mul_div_cancel₀ _ hτ]
        ring
      · simp only [point]
        rw [mul_div_cancel₀ _ hτ]
    have hH : H s = swayIntegral ((s.re - 1 / 2) / N.τ) (s.im / N.τ) := by
      apply Complex.ext
      · simp [H, P, φ, Complex.equivRealProdCLM_symm_apply]
        simpa using hv
      · simp [H, P, φ, Complex.equivRealProdCLM_symm_apply]
        simpa using hw
    show s * H s = nativeTransform s
    rw [hH]
    have := point_mul_integral ((s.re - 1 / 2) / N.τ) (s.im / N.τ)
    rw [hp] at this
    exact this

theorem extensionGap_of_RH (hRH : RiemannHypothesis) : ExtensionGap := by
  let K : ℂ → ℂ := fun z => filledInverse z / z
  refine ⟨fun t u => (K (point t u)).re, fun t u => (K (point t u)).im, ?_, ?_⟩
  · intro t u ht
    have hpos : 0 < N.τ * t := mul_pos tau_pos ht
    have hz : point t u ∈ fullDomain := by
      show (1 : ℝ) / 2 < (point t u).re
      simp only [point]
      linarith
    have hz0 : point t u ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [point, Complex.zero_re] at h'
      linarith
    have hK : DifferentiableAt ℂ K (point t u) :=
      ((filled_holomorphic_of_RH hRH).differentiableAt (fullDomain_open.mem_nhds hz)).div
        differentiableAt_id hz0
    exact ⟨_, _, hasFDerivAt_parts_of_differentiableAt hK⟩
  · intro t u ht
    have hre : 1 < (point t u).re := by
      simp only [point]
      linarith
    have hz1 : point t u ≠ 1 := by
      intro h
      rw [h] at hre
      simp at hre
    have hz0 : point t u ≠ 0 := by
      intro h
      rw [h] at hre
      simp at hre
      linarith
    have hinv : filledInverse (point t u) = nativeTransform (point t u) := by
      rw [filled_eq_inverse hz1]
      exact (eq_inv_of_mul_eq_one_right (native_inverse_on_initial_domain hre)).symm
    have hK0 : K (point t u) = swayIntegral t u := by
      show filledInverse (point t u) / point t u = swayIntegral t u
      rw [hinv, ← point_mul_integral, mul_div_cancel_left₀ _ hz0]
    exact ⟨congrArg Complex.re hK0, congrArg Complex.im hK0⟩

theorem RH_iff_extensionGap : RiemannHypothesis ↔ ExtensionGap :=
  ⟨extensionGap_of_RH, RH_of_extensionGap⟩

/-- If the integral itself obeys the PDE at every positive `t`, RH follows. -/
theorem RH_of_selfGap (h : SelfGap) : RiemannHypothesis :=
  RH_of_extensionGap ⟨part₁, part₂, fun t u ht => h t u ht, fun _ _ _ => ⟨rfl, rfl⟩⟩

end FTNSwayPDE
#print axioms FTNSwayPDE.point_mul_integral
#print axioms FTNSwayPDE.RH_iff_extensionGap
#print axioms FTNSwayPDE.RH_of_selfGap
#print axioms FTNSwayPDE.pdeAt_of_differentiableAt
