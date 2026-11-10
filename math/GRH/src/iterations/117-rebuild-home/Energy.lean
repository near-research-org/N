import Cotangent
import Criterion

/-! **117: the energy of rebuilding home, as an exact finite gear-fraction formula.**

  energy K c = 1 − 2 Σ_k c_k (log k + 1 − γ)/k + Σ_{a,b} c_a c_b ⟨tick_a, tick_b⟩,
  ⟨tick_a, tick_b⟩ = (1/g)·Vasyunin(a/g, b/g),  g = gcd(a, b). -/

namespace N.Vasyunin

open MeasureTheory Filter Topology Real Finset

noncomputable section

/-- The tick of birth k. -/
def tick (k : ℕ) (x : ℝ) : ℝ := Int.fract (1 / ((k : ℝ) * x))

/-- ⟨tick_a, tick_b⟩. -/
def P (a b : ℕ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), tick a x * tick b x

/-- **Scaling:** ⟨tick_{da}, tick_{db}⟩ = (1/d)·⟨tick_a, tick_b⟩. -/
theorem P_scale {d a b : ℕ} (hd : 1 ≤ d) : P (d * a) (d * b) = P a b / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold P tick
  have h := integral_comp_mul_left_Ioi (fun y : ℝ => Int.fract (1 / ((a : ℝ) * y)) * Int.fract (1 / ((b : ℝ) * y)))
    0 hd0
  simp only [mul_zero, smul_eq_mul] at h
  rw [← div_eq_inv_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  push_cast; ring_nf

/-- **Every pair of ticks**, through the gcd and Vasyunin's formula. -/
theorem P_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    P a b = (1 / (Nat.gcd a b : ℝ)) *
      ((Real.log (2 * π) - eulerMascheroniConstant) * ((a / Nat.gcd a b : ℕ) + (b / Nat.gcd a b : ℕ)) /
          (2 * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ)) +
        (((b / Nat.gcd a b : ℕ) : ℝ) - (a / Nat.gcd a b : ℕ)) / (2 * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ)) *
          Real.log (((a / Nat.gcd a b : ℕ) : ℝ) / (b / Nat.gcd a b : ℕ)) -
        π / (2 * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ)) *
          (V (a / Nat.gcd a b) (b / Nat.gcd a b) + V (b / Nat.gcd a b) (a / Nat.gcd a b))) := by
  set g := Nat.gcd a b
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left b ha
  have hga : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha' : 1 ≤ a / g := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hb' : 1 ≤ b / g := Nat.div_pos (Nat.gcd_le_right (m := a) (n := b) hb) hg
  have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg
  conv_lhs => rw [← hga, ← hgb]
  rw [P_scale hg, div_eq_inv_mul, ← one_div]
  congr 1
  exact vasyunin hcop ha' hb'

/-! ### Home against a tick -/

def hf (t : ℝ) : ℝ := Int.fract t / t ^ 2

lemma hf_meas : Measurable hf := by
  unfold hf; exact measurable_fract.div (measurable_id.pow_const 2)

lemma integrableOn_hf : IntegrableOn hf (Set.Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).mono'
    hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold hf; have := Int.fract_nonneg t; positivity),
    Real.rpow_neg ht0.le, Real.rpow_two, ← one_div]
  unfold hf
  exact div_le_div_of_nonneg_right (Int.fract_lt_one t).le (by positivity)

lemma hpiece (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (m : ℝ)..(m + 1), hf t = Real.log ((m + 1) / m) - 1 / (m + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcongr : ∫ t in (m : ℝ)..(m + 1), hf t = ∫ t in (m : ℝ)..(m + 1), (t - m) / t ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hfin : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (m : ℝ) + 1 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hfin] with t ht hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hlt : t < (m : ℝ) + 1 := lt_of_le_of_ne hmem.2 ht
    have hfl : Int.floor t = (m : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hmem.1.le, hlt⟩
    simp only [hf, Int.fract, hfl]; push_cast; ring
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (m : ℝ) (m + 1),
      HasDerivAt (fun t => Real.log t + (m : ℝ) / t) ((t - m) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hm0 ht.1
    have h1 := (Real.hasDerivAt_log ht0.ne').add ((hasDerivAt_inv ht0.ne').const_mul (m : ℝ))
    convert h1 using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp; ring
  have hint : IntervalIntegrable (fun t : ℝ => (t - m) / t ^ 2) volume (m : ℝ) (m + 1) := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.pow 2) ?_)
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have : 0 < t := lt_of_lt_of_le hm0 ht.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div (by positivity) hm0.ne']
  field_simp; ring

lemma hpartial (N : ℕ) : ∫ t in (1 : ℝ)..((N : ℝ) + 1), hf t = Real.log ((N : ℝ) + 1) - ((harmonic (N + 1) : ℝ) - 1) := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    have hint : ∀ c d : ℝ, 1 ≤ c → c ≤ d → IntervalIntegrable hf volume c d := fun c d hc hcd =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
        (integrableOn_hf.mono_set fun t ht => lt_of_le_of_lt hc ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (N : ℝ) + 1)
      (hint _ _ le_rfl (by have := N.cast_nonneg (α := ℝ); linarith))
      (hint _ _ (by have := N.cast_nonneg (α := ℝ); linarith) (by push_cast; linarith)), ih]
    have := hpiece (N + 1) (by omega)
    push_cast at this ⊢
    rw [this, harmonic_succ (N + 1)]
    push_cast
    rw [Real.log_div (by positivity) (by positivity)]
    ring

lemma hf_integral : ∫ t in Set.Ioi (1 : ℝ), hf t = 1 - eulerMascheroniConstant := by
  have hlim := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop)
    (b := fun N : ℕ => (N : ℝ) + 1) 1 integrableOn_hf
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simp only [hpartial] at hlim
  have hH : Tendsto (fun N : ℕ => (harmonic (N + 1) : ℝ) - Real.log ((N : ℝ) + 1)) atTop
      (𝓝 eulerMascheroniConstant) := by
    have := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) - ((harmonic (N + 1) : ℝ) - 1)) atTop
      (𝓝 (1 - eulerMascheroniConstant)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hH
    refine this.congr fun N => ?_; ring
  exact tendsto_nhds_unique hlim h2

/-- ∫₀¹ {1/y} dy = 1 − γ. -/
lemma home_one : ∫ y in Set.Ioc (0 : ℝ) 1, Int.fract (1 / y) = 1 - eulerMascheroniConstant := by
  have hset : (∫ y in Set.Ioc (0 : ℝ) 1, Int.fract (1 / y)) =
      ∫ y in Set.Ioi (0 : ℝ), (Set.Iic (1 : ℝ)).indicator (fun y => Int.fract (1 / y)) y := by
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  rw [hset, ← integral_comp_rpow_Ioi _ (show (-1 : ℝ) ≠ 0 by norm_num)]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      (Set.Iic (1 : ℝ)).indicator (fun y => Int.fract (1 / y)) (x ^ (-1 : ℝ)) =
      (Set.Ici (1 : ℝ)).indicator hf x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul,
      show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx0.le, Real.rpow_two]
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, inv_le_one₀ hx0, one_div, inv_inv]
    split_ifs <;> simp [hf]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ici]
  rw [show Set.Ioi (0 : ℝ) ∩ Set.Ici 1 = Set.Ici 1 by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩]
  rw [integral_Ici_eq_integral_Ioi, hf_integral]

#print axioms home_one

lemma tick_meas (k : ℕ) : Measurable (tick k) := by
  unfold tick; exact measurable_fract.comp (measurable_const.div (measurable_const.mul measurable_id))

lemma fract_inv_intervalIntegrable (c d : ℝ) (hcd : c ≤ d) :
    IntervalIntegrable (fun y : ℝ => Int.fract (1 / y)) volume c d := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr ?_
  refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
    ((measurable_fract.comp (measurable_const.div measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

/-- **Home against a tick:** ∫₀¹ {1/(kx)} dx = (log k + 1 − γ)/k. -/
theorem home_tick {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ), (if x ≤ 1 then (1 : ℝ) else 0) * tick k x =
      (Real.log k + 1 - eulerMascheroniConstant) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hset : (∫ x in Set.Ioi (0 : ℝ), (if x ≤ 1 then (1 : ℝ) else 0) * tick k x) =
      ∫ x in (0 : ℝ)..1, Int.fract (1 / ((k : ℝ) * x)) := by
    have : (fun x : ℝ => (if x ≤ 1 then (1 : ℝ) else 0) * tick k x) =
        (Set.Iic (1 : ℝ)).indicator (fun x => Int.fract (1 / ((k : ℝ) * x))) := by
      funext x; simp only [Set.indicator_apply, Set.mem_Iic, tick]; split_ifs <;> simp
    rw [this, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one]
  rw [hset, intervalIntegral.integral_comp_mul_left (fun y => Int.fract (1 / y)) hk0.ne', mul_zero, mul_one,
    ← intervalIntegral.integral_add_adjacent_intervals (fract_inv_intervalIntegrable 0 1 zero_le_one)
      (fract_inv_intervalIntegrable 1 k hk1),
    intervalIntegral.integral_of_le zero_le_one, home_one]
  have h1k : ∫ y in (1 : ℝ)..k, Int.fract (1 / y) = Real.log k := by
    rw [intervalIntegral.integral_congr_ae (g := fun y => y⁻¹) ?_, integral_inv_of_pos one_pos hk0, div_one]
    refine Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le hk1] at hy
    have hy1 : 1 < y := hy.1
    rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by linarith)).mpr hy1⟩, one_div]
  rw [h1k, smul_eq_mul]
  field_simp
  ring

/-- Products of ticks are integrable. -/
lemma integrableOn_tick_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntegrableOn (fun x => tick a x * tick b x) (Set.Ioi 0) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hm : Measurable (fun x => tick a x * tick b x) := (tick_meas a).mul (tick_meas b)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _))]
    have h1 := (Int.fract_lt_one (1 / ((a : ℝ) * x))).le
    have h2 := (Int.fract_lt_one (1 / ((b : ℝ) * x))).le
    have h3 := Int.fract_nonneg (1 / ((a : ℝ) * x))
    have h4 := Int.fract_nonneg (1 / ((b : ℝ) * x))
    simp only [tick]; nlinarith
  · refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)),
      Real.rpow_neg hx0.le, Real.rpow_two]
    have hta : tick a x ≤ 1 / x := by
      unfold tick
      rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [ha1, hb1, hx1])⟩]
      exact one_div_le_one_div_of_le hx0 (by nlinarith [ha1, hb1, hx1])
    have htb : tick b x ≤ 1 / x := by
      unfold tick
      rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [ha1, hb1, hx1])⟩]
      exact one_div_le_one_div_of_le hx0 (by nlinarith [ha1, hb1, hx1])
    calc tick a x * tick b x ≤ (1 / x) * (1 / x) :=
          mul_le_mul hta htb (Int.fract_nonneg _) (by positivity)
      _ = (x ^ 2)⁻¹ := by field_simp

lemma integrableOn_home_tick (k : ℕ) :
    IntegrableOn (fun x : ℝ => (if x ≤ 1 then (1 : ℝ) else 0) * tick k x) (Set.Ioi 0) := by
  have : (fun x : ℝ => (if x ≤ 1 then (1 : ℝ) else 0) * tick k x) =
      (Set.Iic (1 : ℝ)).indicator (tick k) := by
    funext x; simp only [Set.indicator_apply, Set.mem_Iic]; split_ifs <;> simp
  rw [this, integrableOn_indicator_iff measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
  refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' (tick_meas k).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le

lemma integrableOn_home : IntegrableOn (fun x : ℝ => if x ≤ 1 then (1 : ℝ) else 0) (Set.Ioi 0) := by
  have : (fun x : ℝ => if x ≤ 1 then (1 : ℝ) else 0) = (Set.Iic (1 : ℝ)).indicator (fun _ => 1) := by
    funext x; simp [Set.indicator_apply]
  rw [this, integrableOn_indicator_iff measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
  exact integrableOn_const (by simp)

lemma home_integral : ∫ x in Set.Ioi (0 : ℝ), (if x ≤ 1 then (1 : ℝ) else 0) = 1 := by
  have : (fun x : ℝ => if x ≤ 1 then (1 : ℝ) else 0) = (Set.Iic (1 : ℝ)).indicator (fun _ => 1) := by
    funext x; simp [Set.indicator_apply]
  rw [this, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  simp

/-- **The energy of rebuilding home, exactly:**
energy K c = 1 − 2 Σ_k c_k (log k + 1 − γ)/k + Σ_{a,b} c_a c_b ⟨tick_a, tick_b⟩. -/
theorem energy_eq (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) :
    N.RebuildHome.energy K c = 1 - 2 * ∑ k ∈ K, c k * ((Real.log k + 1 - eulerMascheroniConstant) / k) +
      ∑ a ∈ K, ∑ b ∈ K, c a * c b * P a b := by
  unfold N.RebuildHome.energy N.RebuildHome.g
  have hpt : ∀ x, ((if x ≤ 1 then (1 : ℝ) else 0) - ∑ k ∈ K, c k * Int.fract (1 / ((k : ℝ) * x))) ^ 2 =
      (if x ≤ 1 then (1 : ℝ) else 0) - 2 * ∑ k ∈ K, c k * ((if x ≤ 1 then (1 : ℝ) else 0) * tick k x) +
        ∑ a ∈ K, ∑ b ∈ K, c a * c b * (tick a x * tick b x) := by
    intro x
    have hsq : (if x ≤ 1 then (1 : ℝ) else 0) ^ 2 = (if x ≤ 1 then (1 : ℝ) else 0) := by split_ifs <;> simp
    rw [sub_sq, hsq, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [tick]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
  simp_rw [hpt]
  have I1 : IntegrableOn (fun x => 2 * ∑ k ∈ K, c k * ((if x ≤ 1 then (1 : ℝ) else 0) * tick k x)) (Set.Ioi 0) :=
    (integrable_finsetSum _ fun k _ => (integrableOn_home_tick k).const_mul _).const_mul _
  have I2 : IntegrableOn (fun x => ∑ a ∈ K, ∑ b ∈ K, c a * c b * (tick a x * tick b x)) (Set.Ioi 0) :=
    integrable_finsetSum _ fun a ha => integrable_finsetSum _ fun b hb =>
      (integrableOn_tick_mul (hK a ha) (hK b hb)).const_mul _
  have I0 : IntegrableOn (fun x => (if x ≤ 1 then (1 : ℝ) else 0) -
      2 * ∑ k ∈ K, c k * ((if x ≤ 1 then (1 : ℝ) else 0) * tick k x)) (Set.Ioi 0) := integrableOn_home.sub I1
  rw [integral_add I0 I2, integral_sub integrableOn_home I1, home_integral, integral_const_mul,
    integral_finsetSum _ fun k _ => (integrableOn_home_tick k).const_mul _,
    integral_finsetSum _ fun a ha => integrable_finsetSum _ fun b hb =>
      (integrableOn_tick_mul (hK a ha) (hK b hb)).const_mul _]
  congr 1
  · congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, home_tick (hK k hk)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum _ fun b hb => (integrableOn_tick_mul (hK a ha) (hK b hb)).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]; rfl

#print axioms home_tick
#print axioms energy_eq
#print axioms P_pair

/-- Vasyunin's value for any pair of births (through the gcd). -/
def Vas (a b : ℕ) : ℝ :=
  (1 / (Nat.gcd a b : ℝ)) *
    ((Real.log (2 * π) - eulerMascheroniConstant) * ((a / Nat.gcd a b : ℕ) + (b / Nat.gcd a b : ℕ)) /
        (2 * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ)) +
      (((b / Nat.gcd a b : ℕ) : ℝ) - (a / Nat.gcd a b : ℕ)) / (2 * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ)) *
        Real.log (((a / Nat.gcd a b : ℕ) : ℝ) / (b / Nat.gcd a b : ℕ)) -
      π / (2 * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ)) *
        (V (a / Nat.gcd a b) (b / Nat.gcd a b) + V (b / Nat.gcd a b) (a / Nat.gcd a b)))

/-- **The energy of rebuilding home is a finite gear-fraction formula.** -/
theorem energy_gears (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) :
    N.RebuildHome.energy K c = 1 - 2 * ∑ k ∈ K, c k * ((Real.log k + 1 - eulerMascheroniConstant) / k) +
      ∑ a ∈ K, ∑ b ∈ K, c a * c b * Vas a b := by
  rw [energy_eq K hK c]
  congr 1
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [P_pair (hK a ha) (hK b hb)]; rfl

/-- **RH from gears alone:** if the finite gear-fraction energy can be made arbitrarily small,
the Riemann hypothesis holds. -/
theorem RH_of_gears
    (h : ∀ ε > 0, ∃ (K : Finset ℕ) (c : ℕ → ℝ), (∀ k ∈ K, 1 ≤ k) ∧
      1 - 2 * ∑ k ∈ K, c k * ((Real.log k + 1 - eulerMascheroniConstant) / k) +
        ∑ a ∈ K, ∑ b ∈ K, c a * c b * Vas a b < ε) :
    RiemannHypothesis := by
  apply N.RebuildHome.RH_of_rebuildsHome
  intro ε hε
  obtain ⟨K, c, hK, hlt⟩ := h ε hε
  exact ⟨K, c, hK, by rw [energy_gears K hK c]; exact hlt⟩

#print axioms energy_gears
#print axioms RH_of_gears

end
end N.Vasyunin
