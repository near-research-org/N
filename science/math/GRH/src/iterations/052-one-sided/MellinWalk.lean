import WalkSeries
import Mathlib.NumberTheory.LSeries.SumCoeff

/-! The one-sided gap. If the walk never rises above C·x^a, then
  f(x) = C·x^a − L(⌊x⌋) ≥ 0,
and its Mellin transform is C/(s − a) − (Σ λ(n) n^(−s))/s on Re s > 1. -/

open ArithmeticFunction Complex MeasureTheory Set Filter NoPriors

theorem abs_L_le (N : ℕ) : |(L N : ℝ)| ≤ N := by
  unfold L
  push_cast
  calc |∑ n ∈ Finset.Icc 1 N, ((liouville n : ℤ) : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 N, |((liouville n : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn0 : n ≠ 0 := by simp at hn; omega
        rw [liouville_apply hn0]; push_cast; simp
    _ = N := by simp

/-- The gap between the one-sided envelope C·x^a and the walk. -/
noncomputable def walkGap (C a : ℝ) (x : ℝ) : ℝ := C * x ^ a - (L ⌊x⌋₊ : ℝ)

theorem measurable_walk : Measurable (fun x : ℝ => (L ⌊x⌋₊ : ℝ)) :=
  (measurable_from_nat (f := fun n : ℕ => (L n : ℝ))).comp Nat.measurable_floor

theorem walk_integrableOn {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => ((L ⌊x⌋₊ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
  have hdom : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  refine (hdom.norm).mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    exact (measurable_ofReal.comp measurable_walk).mul (measurable_ofReal.pow_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [norm_mul, Complex.norm_real, norm_cpow_eq_rpow_re_of_pos hx0,
      norm_cpow_eq_rpow_re_of_pos hx0]
    have hL : |(L ⌊x⌋₊ : ℝ)| ≤ x := (abs_L_le _).trans (Nat.floor_le hx0.le)
    calc ‖(L ⌊x⌋₊ : ℝ)‖ * x ^ (-s - 1).re ≤ x * x ^ (-s - 1).re :=
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hL) (by positivity)
      _ = x ^ (-s).re := by
          rw [show (-s - 1).re = (-s).re - 1 by simp, Real.rpow_sub hx0, Real.rpow_one]
          field_simp

theorem walk_mellin {s : ℂ} (hs : 1 < s.re) :
    ∫ x : ℝ in Ioi (1 : ℝ), ((L ⌊x⌋₊ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      LSeries (fun n => (liouville n : ℂ)) s / s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    have h := abs_L_le n
    unfold L at h
    push_cast at h ⊢
    rw [Real.rpow_one, one_mul, Real.norm_natCast]
    have hc : (∑ k ∈ Finset.Icc 1 n, ((liouville k : ℤ) : ℂ)) =
        ((∑ k ∈ Finset.Icc 1 n, ((liouville k : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have hI := LSeries_eq_mul_integral (fun n => (liouville n : ℂ)) zero_le_one hs
    (liouville_LSeriesSummable hs) hO
  rw [hI, mul_div_cancel_left₀ _ hs0]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [L]
  push_cast
  ring_nf

theorem gap_mellin {C a : ℝ} {s : ℂ} (hs : 1 < s.re) (has : a < s.re) :
    ∫ x : ℝ in Ioi (1 : ℝ), (walkGap C a x : ℂ) * (x : ℂ) ^ (-s - 1) =
      C / (s - a) - LSeries (fun n => (liouville n : ℂ)) s / s := by
  have hpow : ∀ x ∈ Ioi (1 : ℝ), ((C * x ^ a : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      C * (x : ℂ) ^ ((a : ℂ) - s - 1) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    push_cast
    rw [ofReal_cpow hx0.le, mul_assoc, ← cpow_add _ _ hxc]
    ring_nf
  have hint1 : IntegrableOn (fun x : ℝ => ((C * x ^ a : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
    have h0 : IntegrableOn (fun x : ℝ => (C : ℂ) * (x : ℂ) ^ ((a : ℂ) - s - 1)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt (a := (a : ℂ) - s - 1) (by simp; linarith) one_pos).const_mul _
    exact h0.congr_fun (fun x hx => (hpow x hx).symm) measurableSet_Ioi
  have hsplit : ∀ x : ℝ, (walkGap C a x : ℂ) * (x : ℂ) ^ (-s - 1) =
      ((C * x ^ a : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) - ((L ⌊x⌋₊ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    intro x; simp only [walkGap]; push_cast; ring
  simp_rw [hsplit]
  rw [integral_sub hint1 (walk_integrableOn hs), walk_mellin hs,
    setIntegral_congr_fun measurableSet_Ioi hpow, integral_const_mul,
    integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  have hsa : (a : ℂ) - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [show (a : ℂ) - s - 1 + 1 = a - s by ring, ofReal_one, one_cpow]
  have hsa' : s - (a : ℂ) ≠ 0 := fun h => hsa (by linear_combination -h)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [show -(1 : ℂ) / (↑a - s) = 1 / (s - ↑a) by field_simp; ring]
  ring

#print axioms gap_mellin
