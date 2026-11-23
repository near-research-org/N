import FTN
import FTNCalculus
import Statements

/-!
# Auxiliary real-valued two-variable calculus and the RH bound

Extends `FTNCalculus` from one variable to two real integration arguments.
This does not implement FTN composition as simultaneous origin-meeting,
and does not define independent prime-base coordinates. `spinAt` below is
a derived scalar reading, not a continuous individual prime-spin position.

* `partial₁ P s t`, `partial₂ P s t`: the derivative of `P` in one variable, the other held still.
* `integral₂ f s t`: the integral of `f` over two variables, up to `s` in the first and `t` in the
  second.
* `spinAt x`: the integer observation at `floor x + 1`, held across an interval.
* `force t`: the integral of those held observations up to `t`.

Proved: the integral of the product of two derived scalar readings equals
`force s · force t`. Its mixed derivative gives the same scalar product.
This ordinary multiplication is distinct from origin-meeting. The specified
diagonal growth bound implies the Riemann Hypothesis. Standard axioms only.
-/

namespace N

open Set Filter Topology MeasureTheory

/-- The derived scalar reading assigned to the real interval containing `x`.
Both the base family and the observations in `spin` use `floor x + 1`.
This is not the origin rule evaluated at the actual continuous argument `x`. -/
noncomputable def spinAt (x : ℝ) : ℝ := (spin (⌊x⌋₊ + 1) : ℝ)

theorem measurable_spinAt : Measurable spinAt :=
  (measurable_from_nat (f := fun n : ℕ => (spin (n + 1) : ℝ))).comp Nat.measurable_floor

theorem abs_spin_le_one (b : ℕ) : |(spin b : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [spin, births]
  · rw [spin_eq_moebius b hb]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)

theorem abs_spinAt_le (x : ℝ) : |spinAt x| ≤ 1 := abs_spin_le_one _

theorem intervalIntegrable_spinAt (a b : ℝ) : IntervalIntegrable spinAt volume a b := by
  refine ⟨?_, ?_⟩ <;>
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_spinAt.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact abs_spinAt_le x

theorem spinAt_rightCont {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt spinAt (Ioi t) t := by
  have hev : spinAt =ᶠ[𝓝[>] t] fun _ => spinAt t := by
    filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one t)] with y hy
    have : ⌊y⌋₊ = ⌊t⌋₊ :=
      (Nat.floor_eq_iff (ht.trans hy.1.le)).mpr ⟨(Nat.floor_le ht).trans hy.1.le, hy.2⟩
    simp only [spinAt, this]
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

/-- The interval-held observations have a primitive. -/
theorem isIntegral_spinAt : IsIntegral (fun t => ∫ x in (0 : ℝ)..t, spinAt x) spinAt := by
  refine ⟨by simp, intervalIntegral.continuous_primitive intervalIntegrable_spinAt 0, fun t ht => ?_⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
    (intervalIntegrable_spinAt 0 t)
    (measurable_spinAt.stronglyMeasurable.stronglyMeasurableAtFilter) (spinAt_rightCont ht)).mono
    Ioi_subset_Ici_self

/-- **The force:** the integral of the interval-held observations up to time `t`. -/
noncomputable def force (t : ℝ) : ℝ := integral spinAt t

theorem force_eq {t : ℝ} (ht : 0 ≤ t) : force t = ∫ x in (0 : ℝ)..t, spinAt x :=
  integral_eq isIntegral_spinAt ht

theorem integral_tick (n : ℕ) : ∫ x in (n : ℝ)..(n + 1 : ℝ), spinAt x = (spin (n + 1) : ℝ) := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn spinAt (fun _ => (spin (n + 1) : ℝ)) (Ioo (n : ℝ) (n + 1)) := by
    intro x hx
    have : ⌊x⌋₊ = n := (Nat.floor_eq_iff (by linarith [hx.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)])).mpr
      ⟨hx.1.le, hx.2⟩
    simp only [spinAt, this]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  simp

/-- At a tick, the force is the walk. -/
theorem force_nat (n : ℕ) : force n = walk n := by
  rw [force_eq (Nat.cast_nonneg n)]
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_spinAt 0 n) (intervalIntegrable_spinAt n (n + 1))
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast, ← hsplit, ih, integral_tick]
    unfold walk
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

theorem IsIntegral.const_mul {F f : ℝ → ℝ} (h : IsIntegral F f) (c : ℝ) :
    IsIntegral (fun x => c * F x) (fun x => c * f x) :=
  ⟨by simp [h.1], continuous_const.mul h.2.1, fun t ht => (h.2.2 t ht).const_mul c⟩

/-- **The integral over two variables:** up to `s` in the first and up to `t` in the second. -/
noncomputable def integral₂ (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  integral (fun a => integral (fun b => f a b) t) s

/-- **The derivative in the first variable,** the second held still. -/
noncomputable def partial₁ (P : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := derivative (fun x => P x t) s

/-- **The derivative in the second variable,** the first held still. -/
noncomputable def partial₂ (P : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := derivative (fun x => P s x) t

/-- The integral of the product separates into the product of scalar primitives. -/
theorem integral₂_spin {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    integral₂ (fun a b => spinAt a * spinAt b) s t = force s * force t := by
  unfold integral₂
  have hinner : (fun a => integral (fun b => spinAt a * spinAt b) t)
      = fun a => force t * spinAt a := by
    funext a
    rw [integral_eq (isIntegral_spinAt.const_mul (spinAt a)) ht, force_eq ht, mul_comm]
  rw [hinner, integral_eq (isIntegral_spinAt.const_mul (force t)) hs, force_eq hs, mul_comm]

theorem hasDeriv_force {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt force (spinAt t) (Ioi t) t :=
  (isIntegral_spinAt.2.2 t ht).congr (fun x hx => force_eq (ht.trans (le_of_lt hx))) (force_eq ht)

/-- The right derivative of the scalar primitive is the derived reading. -/
theorem derivative_force {t : ℝ} (ht : 0 ≤ t) : derivative force t = spinAt t :=
  derivative_eq (hasDeriv_force ht)

/-- **The differential equation, first variable:** the derivative of `force s · force t` in `s` is
the spin at `s` times the force at `t`. -/
theorem partial₁_pairs {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    partial₁ (fun s t => force s * force t) s t = spinAt s * force t :=
  derivative_eq ((hasDeriv_force hs).mul_const (force t))

/-- **The differential equation, second variable:** and the derivative of that in `t` is the two
derived readings multiplied. -/
theorem partial₂_partial₁_pairs (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    partial₂ (fun s t => spinAt s * force t) s t = spinAt s * spinAt t :=
  derivative_eq ((hasDeriv_force ht).const_mul (spinAt s))

/-- The diagonal bound on this auxiliary integral of derived scalar readings.
This is not a definition of an integral of origin-meeting events. -/
def PairIntegralLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    integral₂ (fun a b => spinAt a * spinAt b) t t ≤ C * t ^ (1 + δ)

/-- **The pair law gives the Riemann Hypothesis.** -/
theorem RH_of_pairIntegralLaw (h : PairIntegralLaw) : RiemannHypothesis := by
  apply Benchmarks.rh_of_spin_bound
  intro e he
  obtain ⟨C, hC⟩ := h (2 * e) (by linarith)
  refine ⟨Real.sqrt |C|, fun n => ?_⟩
  rw [tickForce_eq_walk, Complex.norm_intCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [walk]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set p : ℝ := (n : ℝ) ^ (1 / 2 + e) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn0 _
  have hpp : p ^ 2 = (n : ℝ) ^ (1 + 2 * e) := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  have h1 := hC n hn1
  rw [integral₂_spin hn0 hn0, force_nat] at h1
  have hbound : ((walk n : ℤ) : ℝ) ^ 2 ≤ |C| * p ^ 2 := by
    rw [hpp, sq]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0 _))
  have := Real.abs_le_sqrt hbound
  rwa [Real.sqrt_mul (abs_nonneg C), Real.sqrt_sq hp0] at this

/-- The force is never more than the time. -/
theorem abs_force_le {t : ℝ} (ht : 0 ≤ t) : |force t| ≤ t := by
  rw [force_eq ht]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := spinAt) (C := 1) (fun x _ => by rw [Real.norm_eq_abs]; exact abs_spinAt_le x)
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, one_mul] at h

/-- **The two-variable integral is never negative.** So the law only has to hold from above. -/
theorem integral₂_spin_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ integral₂ (fun a b => spinAt a * spinAt b) t t := by
  rw [integral₂_spin ht ht]; exact mul_self_nonneg _

/-- **The part that is proved.** With room for a second power of time or more, the law holds:
plain counting. -/
theorem pairIntegral_of_one_le {δ : ℝ} (hδ : 1 ≤ δ) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    integral₂ (fun a b => spinAt a * spinAt b) t t ≤ C * t ^ (1 + δ) := by
  refine ⟨1, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [integral₂_spin ht0 ht0, one_mul]
  have h1 : force t * force t ≤ t ^ 2 := by
    have := abs_force_le ht0
    have h2 := abs_le.mp this
    nlinarith
  have h2 : t ^ 2 ≤ t ^ (1 + δ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
  linarith

end N

#print axioms N.integral₂_spin
#print axioms N.partial₂_partial₁_pairs
#print axioms N.RH_of_pairIntegralLaw
