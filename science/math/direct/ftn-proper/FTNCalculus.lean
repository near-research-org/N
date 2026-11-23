import FTN
import BirthProduct
import BirthTotal

/-!
# Prime-spin notation and the existing real-valued calculus

`FTN.lean` is unchanged. The prime-position notation and base-ε identity below
are proved against it. The remaining real-valued calculus is used by the existing
RH reductions; it is not a verified implementation of the entire FTN syntax in
`research/NOTATION.md`. In particular, the user rejected the name `own` and the
F/DF presentation. Keeping those implementation names does not make them accepted
FTN notation.

* `spin' p t`: internal position of spin `p` at shared time `t`.
* `own b`: the historical implementation name for the base-ε logarithm.
* `derivative F t`: how fast `F` is changing at time `t`, read forward in time. The speed.
* `integral f t`: a zero-initial primitive when `IsIntegral` has a witness; it
  defaults to zero otherwise. Physical distance or a proposed ε-integral must
  be related to this function by a proof, not by its name.

Standard axioms only.
-/

namespace N

open Set Filter Topology MeasureTheory

/-- Internal position at shared time. No surface operator is installed. -/
noncomputable def spin' (p : ℕ) (t : ℝ) : ℂ := ball p t


/-- The internal position of spin 1 uses the base-epsilon complex exponential. -/
theorem spin_one_eq_eps (t : ℝ) : (spin' 1 t) = (ε : ℂ) ^ (Complex.I * τ * t) := by
  unfold spin'; rw [ball_eq_eps]; simp

/-- At a tick, spin `p` is at the origin exactly when `p` divides the tick. -/
theorem spin_origin {p : ℕ} (hp : 0 < p) (n : ℕ) : (spin' p (n : ℝ)) = 1 ↔ p ∣ n := home_iff hp n

theorem own_eq_log (b : ℝ) : own b = Real.log b := by unfold own Real.logb; rw [log_eps, div_one]

theorem eps_own {b : ℝ} (hb : 0 < b) : ε ^ own b = b := by
  rw [eps_rpow, own_eq_log, Real.exp_log hb]

/-- ε's own number is 1. -/
theorem own_eps : own ε = 1 := by rw [own_eq_log, log_eps]

/-- **The derivative:** how fast `F` is changing at time `t`, read forward in time. -/
noncomputable def derivative (F : ℝ → ℝ) (t : ℝ) : ℝ := derivWithin F (Ioi t) t

theorem derivative_eq {F : ℝ → ℝ} {f' t : ℝ} (h : HasDerivWithinAt F f' (Ioi t) t) :
    derivative F t = f' := h.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- The number next to `t`: `c·t` changes at `c`. -/
theorem derivative_linear (c t : ℝ) : derivative (fun t => c * t) t = c := by
  apply derivative_eq
  simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt

/-- A base raised to `k·t` changes at the number next to `t`, times the base's own number, times
the thing itself. -/
theorem derivative_base {b : ℝ} (hb : 0 < b) (k t : ℝ) :
    derivative (fun t => b ^ (k * t)) t = k * own b * b ^ (k * t) := by
  apply derivative_eq
  have h := ((Real.hasStrictDerivAt_const_rpow hb (k * t)).hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul k)).hasDerivWithinAt (s := Ioi t)
  rw [own_eq_log]
  convert h using 1
  · rfl
  · ring

/-- **ε is its own derivative.** -/
theorem derivative_eps (t : ℝ) : derivative (fun t => ε ^ t) t = ε ^ t := by
  have h := derivative_base ε_pos 1 t
  simpa [own_eps] using h

/-- A continuous zero-initial primitive with the specified right derivative at
every nonnegative time. This is a condition on real-valued functions. -/
def IsIntegral (F f : ℝ → ℝ) : Prop :=
  F 0 = 0 ∧ Continuous F ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F (f t) (Ioi t) t

/-- The existing real-valued primitive selector. When no `IsIntegral` witness
exists, the value is defined to be zero; that branch is not a physical integral. -/
noncomputable def integral (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : ∃ F, IsIntegral F f then (Classical.choose h) t else 0

/-- The distance is determined by the speed. -/
theorem isIntegral_unique {F G f : ℝ → ℝ} (hF : IsIntegral F f) (hG : IsIntegral G f) {t : ℝ}
    (ht : 0 ≤ t) : F t = G t := by
  have hcont : ContinuousOn (fun x => F x - G x) (Icc 0 t) := (hF.2.1.sub hG.2.1).continuousOn
  have hderiv : ∀ x ∈ Ico (0 : ℝ) t, HasDerivWithinAt (fun x => F x - G x) 0 (Ici x) x := by
    intro x hx
    have h := (hF.2.2 x hx.1).sub (hG.2.2 x hx.1)
    rw [sub_self] at h
    exact hasDerivWithinAt_Ioi_iff_Ici.mp h
  have h := constant_of_has_deriv_right_zero hcont hderiv t (right_mem_Icc.mpr ht)
  simp only [hF.1, hG.1, sub_self] at h
  linarith

theorem integral_eq {F f : ℝ → ℝ} (hF : IsIntegral F f) {t : ℝ} (ht : 0 ≤ t) :
    integral f t = F t := by
  have hex : ∃ F, IsIntegral F f := ⟨F, hF⟩
  unfold integral
  rw [dif_pos hex]
  exact isIntegral_unique (Classical.choose_spec hex) hF ht

/-- **The derivative of the integral is the thing itself.** -/
theorem derivative_integral {F f : ℝ → ℝ} (hF : IsIntegral F f) {t : ℝ} (ht : 0 ≤ t) :
    derivative (integral f) t = f t := by
  apply derivative_eq
  refine (hF.2.2 t ht).congr (fun x hx => integral_eq hF (ht.trans (le_of_lt hx))) (integral_eq hF ht)

/-- A steady speed `c` builds up `c·t`. -/
theorem integral_const (c : ℝ) {t : ℝ} (ht : 0 ≤ t) : integral (fun _ => c) t = c * t := by
  refine integral_eq (F := fun t => c * t) ⟨by simp, by fun_prop, fun x _ => ?_⟩ ht
  simpa using ((hasDerivAt_id' x).const_mul c).hasDerivWithinAt

/-- **`t·τ` is an integral:** spinning at τ per unit of time builds up `t·τ`. -/
theorem integral_spin {t : ℝ} (ht : 0 ≤ t) : integral (fun _ => τ) t = t * τ := by
  rw [integral_const τ ht, mul_comm]

/-- The zero-initial primitive of the real exponential. This is not the integral
of the rotating position written `ε ^ (t·τ)` in the user's FTN syntax. -/
theorem integral_eps {t : ℝ} (ht : 0 ≤ t) : integral (fun t => ε ^ t) t = ε ^ t - 1 := by
  refine integral_eq (F := fun t => ε ^ t - 1) ⟨by simp, ?_, fun x _ => ?_⟩ ht
  · simp only [eps_rpow]; fun_prop
  · simpa using ((eps_hasDerivAt x).sub_const 1).hasDerivWithinAt

/-! ## The births -/

theorem birthError_eq : (fun x : ℝ => birthPower ⌊x⌋₊ - x) = BoomBust.Eb := by
  funext x
  simp only [BoomBust.Eb]
  rw [birthPower_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor]

theorem Eb_rightCont {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt BoomBust.Eb (Ioi t) t := by
  have hθ : ContinuousWithinAt Chebyshev.theta (Ioi t) t := by
    have hev : Chebyshev.theta =ᶠ[𝓝[>] t] fun _ => Chebyshev.theta t := by
      filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one t)] with y hy
      rw [Chebyshev.theta_eq_theta_coe_floor y, Chebyshev.theta_eq_theta_coe_floor t]
      have : ⌊y⌋₊ = ⌊t⌋₊ :=
        (Nat.floor_eq_iff (ht.trans hy.1.le)).mpr ⟨(Nat.floor_le ht).trans hy.1.le, hy.2⟩
      rw [this]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  exact hθ.sub continuousWithinAt_id

theorem measurable_Eb : Measurable BoomBust.Eb :=
  Chebyshev.theta_mono.measurable.sub measurable_id

/-- The births' power minus the time has an integral: the standard one. -/
theorem isIntegral_birth :
    IsIntegral (fun t => ∫ x in (0 : ℝ)..t, BoomBust.Eb x) (fun x : ℝ => birthPower ⌊x⌋₊ - x) := by
  rw [birthError_eq]
  refine ⟨by simp, intervalIntegral.continuous_primitive BoomBust.intervalIntegrable_Eb 0,
    fun t ht => ?_⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
    (BoomBust.intervalIntegrable_Eb 0 t)
    (measurable_Eb.stronglyMeasurable.stronglyMeasurableAtFilter) (Eb_rightCont ht)).mono
    Ioi_subset_Ici_self

/-- **The births' integral:** how much (the births' power minus the time) has built up by time `t`. -/
noncomputable def birthIntegral (t : ℝ) : ℝ := integral (fun x : ℝ => birthPower ⌊x⌋₊ - x) t

/-- What has built up before the first tick. -/
noncomputable def birthStart : ℝ := ∫ x in (0 : ℝ)..1, BoomBust.Eb x

theorem birthIntegral_eq_Ab {t : ℝ} (ht : 0 ≤ t) : birthIntegral t = birthStart + BoomBust.Ab t := by
  unfold birthIntegral
  rw [integral_eq isIntegral_birth ht]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (BoomBust.intervalIntegrable_Eb 0 1) (BoomBust.intervalIntegrable_Eb 1 t)).symm

/-- **The births' integral law.** At any time `t`, the births' integral stays within a constant
times ε ^ (3/2 × the time's own number). -/
def BirthIntegralLaw : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 < t → |birthIntegral t| ≤ C * ε ^ (3 / 2 * own t)

theorem eps_pow_own {t : ℝ} (ht : 0 < t) (p : ℝ) : ε ^ (p * own t) = t ^ p := by
  rw [mul_comm, Real.rpow_mul ε_pos.le, eps_own ht]

/-- **The births' integral law gives the Riemann Hypothesis.** -/
theorem RH_of_birthIntegralLaw (h : BirthIntegralLaw) : RiemannHypothesis := by
  apply BoomBust.RH_of_birthTotal
  obtain ⟨C, hC⟩ := h
  refine ⟨C + |birthStart|, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 := hC t ht0
  rw [eps_pow_own ht0, birthIntegral_eq_Ab ht0.le] at h1
  have hpow : (1 : ℝ) ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have habs : |BoomBust.Ab t| ≤ |birthStart + BoomBust.Ab t| + |birthStart| := by
    have := abs_sub (birthStart + BoomBust.Ab t) birthStart
    simpa using this
  have : |birthStart| ≤ |birthStart| * t ^ (3 / 2 : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hpow
  linarith [add_mul C |birthStart| (t ^ (3 / 2 : ℝ))]

end N

#print axioms N.derivative_base
#print axioms N.derivative_integral
#print axioms N.integral_spin
#print axioms N.integral_eps
#print axioms N.RH_of_birthIntegralLaw
