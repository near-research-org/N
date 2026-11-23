import FTN
import SpinProjection

/-!
# The staircase of arrows and its first wave

The arrows of reach `T` are the fractions `a/n` of a turn with `0 < a ≤ n ≤ T` and `a`, `n`
strangers (`a.Coprime n`). The staircase counts the arrows in `(0, x]`.

* `staircase_eq`: the staircase is `∑ m, ⌊m·x⌋ · walk (T / m)`.
* `deviation_eq_sawtooth`: staircase minus the straight line is `−∑ m, walk (T / m) · frac (m·x)`.
* `wave_one`: the first sine wave of that deviation is the walk.

No new axioms; `FTN.lean` is unchanged.
-/

namespace N.Staircase

open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- The staircase: the number of arrows `a/n` of reach `T` in `(0, x]`. -/
noncomputable def staircase (T : ℕ) (x : ℝ) : ℕ :=
  ∑ n ∈ Ioc 0 T, ((Ioc 0 n).filter (fun a : ℕ => a.Coprime n ∧ (a : ℝ) / n ≤ x)).card

/-- The staircase against the straight line through its ends. -/
noncomputable def deviation (T : ℕ) (x : ℝ) : ℝ := (staircase T x : ℝ) - (staircase T 1 : ℝ) * x

theorem sum_divisors_moebius (m : ℕ) : ∑ d ∈ m.divisors, μ d = if m = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

/-- The strangers of `n` at or before `x`, counted through the divisors of `n`. -/
theorem count_eq (n : ℕ) (hn : 0 < n) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (((Ioc 0 n).filter (fun a : ℕ => a.Coprime n ∧ (a : ℝ) / n ≤ x)).card : ℤ)
      = ∑ d ∈ n.divisors, μ d * (⌊((n / d : ℕ) : ℝ) * x⌋₊ : ℤ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hset : (Ioc 0 n).filter (fun a : ℕ => a.Coprime n ∧ (a : ℝ) / n ≤ x)
      = (Ioc 0 ⌊(n : ℝ) * x⌋₊).filter (fun a : ℕ => a.Coprime n) := by
    ext a
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, -⟩, hc, hle⟩
      refine ⟨⟨h0, ?_⟩, hc⟩
      rw [Nat.le_floor_iff (by positivity)]
      have := (div_le_iff₀ hnR).mp hle
      linarith [mul_comm x (n : ℝ)]
    · rintro ⟨⟨h0, haM⟩, hc⟩
      have h1 : (a : ℝ) ≤ n * x := (Nat.le_floor_iff (by positivity)).mp haM
      refine ⟨⟨h0, ?_⟩, hc, ?_⟩
      · have : (a : ℝ) ≤ n := h1.trans (by nlinarith)
        exact_mod_cast this
      · rw [div_le_iff₀ hnR]
        linarith [mul_comm x (n : ℝ)]
  rw [hset, Finset.card_filter]
  push_cast
  have hind : ∀ a : ℕ, (if a.Coprime n then (1 : ℤ) else 0)
      = ∑ d ∈ n.divisors, if d ∣ a then μ d else 0 := by
    intro a
    have hdiv : (Nat.gcd a n).divisors = n.divisors.filter (· ∣ a) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩
        exact ⟨⟨h2, hn.ne'⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩
        exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right hn.ne'⟩
    rw [← Finset.sum_filter, ← hdiv, sum_divisors_moebius]
  simp_rw [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  congr 2
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Nat.floor_div_natCast]
  congr 1
  have : (n : ℝ) = d * ((n / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdn).symm
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  rw [this]
  field_simp

/-- The number of whole steps of `m·x`, as an arithmetic function of `m`. -/
noncomputable def steps (x : ℝ) : ArithmeticFunction ℤ :=
  ⟨fun m => (⌊(m : ℝ) * x⌋₊ : ℤ), by simp⟩

theorem walk_eq_sum_Ioc (t : ℕ) : walk t = ∑ m ∈ Ioc 0 t, μ m := by
  rw [walk_eq_moebius]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [mem_Icc, mem_Ioc]
  omega

/-- **The staircase is built from the walk.** For `0 ≤ x ≤ 1`, the number of arrows of reach `T`
in `(0, x]` is `∑ m ≤ T, ⌊m·x⌋ · walk (T / m)`. -/
theorem staircase_eq (T : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (staircase T x : ℤ) = ∑ m ∈ Ioc 0 T, (⌊(m : ℝ) * x⌋₊ : ℤ) * walk (T / m) := by
  unfold staircase
  push_cast
  have h1 : ∀ n ∈ Ioc 0 T, (((Ioc 0 n).filter (fun a : ℕ => a.Coprime n ∧ (a : ℝ) / n ≤ x)).card : ℤ)
      = (steps x * μ) n := by
    intro n hn
    rw [count_eq n (mem_Ioc.mp hn).1 x hx0 hx1, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun a b => steps x a * μ b)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_comm]
    rfl
  rw [Finset.sum_congr rfl h1, sum_Ioc_mul_eq_sum_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [walk_eq_sum_Ioc]
  rfl

/-- **The deviation is a sum of sawtooth waves.** For `0 ≤ x ≤ 1`, the staircase minus the straight
line is `−∑ m ≤ T, walk (T / m) · frac (m·x)`: sawtooth `m` has `m` teeth and height `walk (T / m)`. -/
theorem deviation_eq_sawtooth (T : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    deviation T x = -∑ m ∈ Ioc 0 T, (walk (T / m) : ℝ) * Int.fract ((m : ℝ) * x) := by
  have hx := congrArg (Int.cast : ℤ → ℝ) (staircase_eq T x hx0 hx1)
  have h1 := congrArg (Int.cast : ℤ → ℝ) (staircase_eq T 1 zero_le_one le_rfl)
  push_cast at hx h1
  unfold deviation
  rw [hx, h1, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfl : ((⌊(m : ℝ) * x⌋₊ : ℕ) : ℝ) = ((⌊(m : ℝ) * x⌋ : ℤ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.natCast_floor_eq_floor (by positivity))
  rw [Int.fract, hfl]
  simp only [mul_one, Nat.floor_natCast]
  ring

/-! ## The first wave -/

theorem tau_ne_zero : τ ≠ 0 := by
  unfold τ
  positivity

theorem cos_tau : Real.cos τ = 1 := by
  unfold τ
  exact Real.cos_two_pi

theorem sin_tau : Real.sin τ = 0 := by
  unfold τ
  exact Real.sin_two_pi

theorem continuous_sin_tau : Continuous fun x : ℝ => Real.sin (τ * x) := by fun_prop

/-- One arrow at `r`: its step minus its share of the straight line. -/
noncomputable def oneStep (r x : ℝ) : ℝ := (if r ≤ x then 1 else 0) - x

theorem integrable_x_sin : IntervalIntegrable (fun x : ℝ => x * Real.sin (τ * x)) volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ => x * Real.sin (τ * x)).intervalIntegrable 0 1

theorem integral_x_sin : ∫ x in (0 : ℝ)..1, x * Real.sin (τ * x) = -1 / τ := by
  have hτ := tau_ne_zero
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => -(x * Real.cos (τ * x)) / τ + Real.sin (τ * x) / τ ^ 2)
      (x * Real.sin (τ * x)) x := by
    intro x _
    have hcos : HasDerivAt (fun x => Real.cos (τ * x)) (-Real.sin (τ * x) * τ) x := by
      simpa using ((hasDerivAt_id' x).const_mul τ).cos
    have hsin : HasDerivAt (fun x => Real.sin (τ * x)) (Real.cos (τ * x) * τ) x := by
      simpa using ((hasDerivAt_id' x).const_mul τ).sin
    have h := ((((hasDerivAt_id' x).mul hcos).neg).div_const τ).add (hsin.div_const (τ ^ 2))
    convert h using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd integrable_x_sin]
  simp [cos_tau, sin_tau]

theorem integrable_indicator (r : ℝ) : IntervalIntegrable
    (fun x => (Set.Ici r).indicator (fun x => Real.sin (τ * x)) x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((continuous_sin_tau.continuousOn.integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self).indicator measurableSet_Ici

theorem oneStep_mul_sin (r x : ℝ) : oneStep r x * Real.sin (τ * x)
    = (Set.Ici r).indicator (fun x => Real.sin (τ * x)) x - x * Real.sin (τ * x) := by
  unfold oneStep
  by_cases h : r ≤ x
  · simp [h, Set.indicator, Set.mem_Ici]
    ring
  · simp [h, Set.indicator, Set.mem_Ici]

theorem integrable_oneStep (r : ℝ) :
    IntervalIntegrable (fun x => oneStep r x * Real.sin (τ * x)) volume 0 1 := by
  simp_rw [oneStep_mul_sin]
  exact (integrable_indicator r).sub integrable_x_sin

/-- One arrow's step, read against the first sine wave, is the arrow's projection. -/
theorem integral_oneStep (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ x in (0 : ℝ)..1, oneStep r x * Real.sin (τ * x) = Real.cos (τ * r) / τ := by
  have hτ := tau_ne_zero
  simp_rw [oneStep_mul_sin]
  rw [intervalIntegral.integral_sub (integrable_indicator r) integrable_x_sin, integral_x_sin]
  have hind : ∫ x in (0 : ℝ)..1, (Set.Ici r).indicator (fun x => Real.sin (τ * x)) x
      = ∫ x in r..1, Real.sin (τ * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ici,
      intervalIntegral.integral_of_le hr1, ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨hr0.trans_le h2, h1⟩, h2⟩
  rw [hind, intervalIntegral.integral_comp_mul_left (fun y => Real.sin y) hτ, integral_sin]
  simp only [mul_one, cos_tau, smul_eq_mul]
  field_simp
  ring

/-- The staircase as a sum of one step per arrow. -/
theorem staircase_cast (T : ℕ) (x : ℝ) : (staircase T x : ℝ)
    = ∑ n ∈ Ioc 0 T, ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n),
        (if (a : ℝ) / n ≤ x then (1 : ℝ) else 0) := by
  unfold staircase
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have hff : (Ioc 0 n).filter (fun a : ℕ => a.Coprime n ∧ (a : ℝ) / n ≤ x)
      = ((Ioc 0 n).filter (fun a : ℕ => a.Coprime n)).filter (fun a : ℕ => (a : ℝ) / n ≤ x) :=
    (Finset.filter_filter _ _ _).symm
  rw [hff, Finset.card_filter]
  push_cast
  rfl

theorem deviation_eq_sum (T : ℕ) (x : ℝ) : deviation T x
    = ∑ n ∈ Ioc 0 T, ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n), oneStep ((a : ℝ) / n) x := by
  have h1 : ∀ n ∈ Ioc 0 T, ∀ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n),
      (if (a : ℝ) / n ≤ 1 then (1 : ℝ) else 0) = 1 := by
    intro n hn a ha
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    have han : (a : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp ha).1).2
    simp [(div_le_one hn0).mpr han]
  unfold deviation oneStep
  rw [staircase_cast T x, staircase_cast T 1,
    Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (h1 n hn))]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, one_mul]

/-- The spin as the sum of projections, with the arrows indexed in `(0, n]`. -/
theorem spin_eq_sum_cos (n : ℕ) (hn : 1 ≤ n) : (spin n : ℝ)
    = ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n), Real.cos (τ * ((a : ℝ) / n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hI : Ioc 0 n = Ico 1 (n + 1) := by
    ext a
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [N.Projection.spin_eq_sum_cos n hn, Finset.sum_filter, Finset.sum_filter, hI,
    Finset.range_eq_Ico, Finset.sum_Ico_succ_top (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  have h0 : (if Nat.Coprime 0 n then Real.cos (τ * ((0 : ℕ) : ℝ) / n) else 0)
      = (if Nat.Coprime n n then Real.cos (τ * ((n : ℝ) / n)) else 0) := by
    simp [Nat.coprime_zero_left, Nat.coprime_self, div_self hn0, cos_tau]
  rw [h0, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc]

/-- **The walk is the first sine wave of the staircase.** -/
theorem wave_one (T : ℕ) :
    τ * ∫ x in (0 : ℝ)..1, deviation T x * Real.sin (τ * x) = walk T := by
  have hτ := tau_ne_zero
  have hint : ∀ n : ℕ, IntervalIntegrable (fun x => ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n),
      oneStep ((a : ℝ) / n) x * Real.sin (τ * x)) volume 0 1 := by
    intro n
    have h : IntervalIntegrable (∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n),
        fun x : ℝ => oneStep ((a : ℝ) / n) x * Real.sin (τ * x)) volume 0 1 :=
      IntervalIntegrable.sum _ (fun a _ => integrable_oneStep _)
    convert h using 1
    ext x
    simp [Finset.sum_apply]
  have hone : ∀ n ∈ Ioc 0 T, ∫ x in (0 : ℝ)..1, ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n),
      oneStep ((a : ℝ) / n) x * Real.sin (τ * x)
      = ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n), Real.cos (τ * ((a : ℝ) / n)) / τ := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    rw [intervalIntegral.integral_finsetSum (fun a _ => integrable_oneStep _)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := mem_Ioc.mp (mem_filter.mp ha).1
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha'.1
    have han : (a : ℝ) ≤ n := by exact_mod_cast ha'.2
    exact integral_oneStep _ (div_pos ha0 hnR) ((div_le_one hnR).mpr han)
  simp_rw [deviation_eq_sum, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun n _ => hint n), Finset.sum_congr rfl hone]
  have hI : Ioc 0 T = Icc 1 T := by
    ext a
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold walk
  push_cast
  rw [Finset.mul_sum, hI]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [spin_eq_sum_cos n (mem_Icc.mp hn).1, ← Finset.sum_div, mul_div_cancel₀ _ hτ]

end N.Staircase

#print axioms N.Staircase.staircase_eq
#print axioms N.Staircase.deviation_eq_sawtooth
#print axioms N.Staircase.wave_one
