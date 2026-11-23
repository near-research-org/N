import PrimeNumberTheoremAnd.Erdos970.EulerMaclaurin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open Finset MeasureTheory Interval

namespace N.Semilocal.PoleCancellation

theorem euler_discrepancy_half (g : ℝ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (h_cont : ContinuousOn (deriv g) [[a, b]])
    (hga : g a = 0) (hgb : g b = 0) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g n) - ∫ x in a..b, g x| ≤
      (1 / 2) * ∫ x in a..b, |deriv g x| := by
  have he := Erdos970.sum_eq_integral_add_integral_deriv ha hab h_diff h_cont
  simp only [hga, hgb, zero_mul, sub_self, zero_add] at he
  rw [he, add_sub_cancel_left]
  have hb : IntervalIntegrable (fun x => |deriv g x| * (1 / 2)) volume a b :=
    (h_cont.abs.mul_const (1 / 2)).intervalIntegrable
  have hn : ‖∫ x in a..b, deriv g x * Erdos970.B1 x‖ ≤
      ∫ x in a..b, |deriv g x| * (1 / 2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ hb
    filter_upwards [] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Erdos970.abs_B1_le_half (le_trans ha hx.1.le)) (abs_nonneg _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at hn
  simpa [mul_comm] using hn

theorem euler_discrepancy_nat (g : ℝ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (h_diff : ∀ x ∈ Set.Icc 1 (M : ℝ), DifferentiableAt ℝ g x)
    (h_cont : ContinuousOn (deriv g) [[1, (M : ℝ)]])
    (hg1 : g 1 = 0) (hgM : g M = 0) :
    |(∑ n ∈ Icc 1 M, g n) - ∫ x in (1 : ℝ)..M, g x| ≤
      (1 / 2) * ∫ x in (1 : ℝ)..M, |deriv g x| := by
  have hs : (∑ n ∈ Ioc 1 M, g n) = ∑ n ∈ Icc 1 M, g n := by
    apply sum_subset
    · intro i hi
      simp only [mem_Ioc, mem_Icc] at hi ⊢
      omega
    · intro i hi hnot
      have hi1 : i = 1 := by
        simp only [mem_Icc, mem_Ioc] at hi hnot
        omega
      simpa [hi1] using hg1
  rw [← hs]
  simpa using euler_discrepancy_half g (a := 1) (b := M)
    (by norm_num) (by exact_mod_cast hM) h_diff h_cont hg1 hgM

theorem integral_log_weight (K : ℝ → ℝ) (hK : Continuous K) (a u d : ℝ) :
    (∫ x in Real.exp (u - d)..Real.exp u,
      Real.exp (a * Real.log x) * K (u - Real.log x)) =
      Real.exp ((a + 1) * u) * ∫ v in (0 : ℝ)..d,
        Real.exp (-(a + 1) * v) * K v := by
  have hs := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := d)
    (f := fun v => Real.exp (u - v))
    (f' := fun v => -Real.exp (u - v))
    (g := fun x => Real.exp (a * Real.log x) * K (u - Real.log x))
    (fun v _ => by simpa using ((hasDerivAt_id v).const_sub u).exp)
    (by fun_prop)
    (by
      apply ContinuousOn.mul
      · apply Real.continuous_exp.comp_continuousOn
        apply continuousOn_const.mul
        apply Real.continuousOn_log.mono
        rintro x ⟨v, hv, rfl⟩
        exact (Real.exp_pos _).ne'
      · apply hK.comp_continuousOn
        exact continuousOn_const.sub (Real.continuousOn_log.mono (by
          rintro x ⟨v, hv, rfl⟩
          exact (Real.exp_pos _).ne')))
  have hi : (∫ v in (0 : ℝ)..d,
      (Real.exp (a * Real.log (Real.exp (u - v))) *
        K (u - Real.log (Real.exp (u - v)))) * -Real.exp (u - v)) =
      -(Real.exp ((a + 1) * u) * ∫ v in (0 : ℝ)..d,
        Real.exp (-(a + 1) * v) * K v) := by
    calc
      _ = ∫ v in (0 : ℝ)..d,
          -(Real.exp ((a + 1) * u) * (Real.exp (-(a + 1) * v) * K v)) := by
        apply intervalIntegral.integral_congr
        intro v hv
        simp only [Real.log_exp, sub_sub_cancel]
        have he : Real.exp (a * (u - v)) * Real.exp (u - v) =
            Real.exp ((a + 1) * u) * Real.exp (-(a + 1) * v) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          _ = -(Real.exp (a * (u - v)) * Real.exp (u - v)) * K v := by ring
          _ = _ := by rw [he]; ring
      _ = _ := by rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  simp only [sub_zero, Function.comp_apply] at hs
  rw [hi] at hs
  conv_rhs at hs => rw [intervalIntegral.integral_symm]
  exact neg_injective hs.symm

noncomputable def logWeight (f : ℝ → ℝ) (u x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * Real.log x) * f (u - Real.log x)

theorem hasDerivAt_logWeight (f : ℝ → ℝ) {u x : ℝ} (hx : 0 < x)
    (hf : DifferentiableAt ℝ f (u - Real.log x)) :
    HasDerivAt (logWeight f u)
      (-Real.exp (-(3 / 2 : ℝ) * Real.log x) *
        (deriv f (u - Real.log x) + f (u - Real.log x) / 2)) x := by
  have hd := (((Real.hasDerivAt_log hx.ne').const_mul (-(1 / 2 : ℝ))).exp).mul
    (hf.hasDerivAt.comp x ((Real.hasDerivAt_log hx.ne').const_sub u))
  have he : Real.exp (-(1 / 2 : ℝ) * Real.log x) * x⁻¹ =
      Real.exp (-(3 / 2 : ℝ) * Real.log x) := by
    conv_lhs => rhs; rw [← Real.exp_log hx, ← Real.exp_neg]
    rw [← Real.exp_add]
    congr 1
    ring
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply]
    rw [← he]
    ring

theorem log_weight_discrepancy (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) {u d : ℝ} (hd : 0 ≤ d)
    (hf0 : f 0 = 0) (hfd : f d = 0) :
    |(∑ n ∈ Ioc ⌊Real.exp (u - d)⌋₊ ⌊Real.exp u⌋₊, logWeight f u (n : ℝ)) -
        Real.exp (u / 2) * ∫ v in (0 : ℝ)..d, Real.exp (-v / 2) * f v| ≤
      (1 / 2) * Real.exp (-u / 2) *
        ∫ v in (0 : ℝ)..d, Real.exp (v / 2) * |deriv f v + f v / 2| := by
  have hab : Real.exp (u - d) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  have hxpos : ∀ x ∈ [[Real.exp (u - d), Real.exp u]], 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (Real.exp_pos _).trans_le hx.1
  have hlog : ContinuousOn Real.log [[Real.exp (u - d), Real.exp u]] :=
    Real.continuousOn_log.mono (fun x hx => (hxpos x hx).ne')
  have hmap : ContinuousOn (fun x => u - Real.log x)
      [[Real.exp (u - d), Real.exp u]] := continuousOn_const.sub hlog
  have heq : ∀ x ∈ [[Real.exp (u - d), Real.exp u]],
      deriv (logWeight f u) x = -Real.exp (-(3 / 2 : ℝ) * Real.log x) *
        (deriv f (u - Real.log x) + f (u - Real.log x) / 2) := by
    intro x hx
    exact (hasDerivAt_logWeight f (hxpos x hx) (hf _)).deriv
  have hc : ContinuousOn (deriv (logWeight f u))
      [[Real.exp (u - d), Real.exp u]] := by
    apply ContinuousOn.congr
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)).neg.mul
        ((hf'.comp_continuousOn hmap).add ((hf.continuous.comp_continuousOn hmap).div_const 2)))
    intro x hx
    exact heq x hx
  have he := euler_discrepancy_half (logWeight f u) (Real.exp_pos _).le hab
    (fun x hx => (hasDerivAt_logWeight f ((Real.exp_pos _).trans_le hx.1) (hf _)).differentiableAt)
    hc (by simp [logWeight, hfd]) (by simp [logWeight, hf0])
  have hi : (∫ x in Real.exp (u - d)..Real.exp u, logWeight f u x) =
      Real.exp (u / 2) * ∫ v in (0 : ℝ)..d, Real.exp (-v / 2) * f v := by
    have h₁ : ∀ v : ℝ, (-(1 / 2 : ℝ) + 1) * v = v / 2 := by intro v; ring
    have h₂ : ∀ v : ℝ, -(-(1 / 2 : ℝ) + 1) * v = -v / 2 := by intro v; ring
    simpa only [logWeight, h₁, h₂] using
      integral_log_weight f hf.continuous (-(1 / 2)) u d
  have hj : (∫ x in Real.exp (u - d)..Real.exp u, |deriv (logWeight f u) x|) =
      Real.exp (-u / 2) *
        ∫ v in (0 : ℝ)..d, Real.exp (v / 2) * |deriv f v + f v / 2| := by
    calc
      _ = ∫ x in Real.exp (u - d)..Real.exp u,
          Real.exp (-(3 / 2 : ℝ) * Real.log x) *
            |deriv f (u - Real.log x) + f (u - Real.log x) / 2| := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [heq x hx, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      _ = _ := by
        have h₁ : ∀ v : ℝ, (-(3 / 2 : ℝ) + 1) * v = -v / 2 := by intro v; ring
        have h₂ : ∀ v : ℝ, -(-(3 / 2 : ℝ) + 1) * v = v / 2 := by intro v; ring
        simpa only [h₁, h₂] using
          integral_log_weight (fun v => |deriv f v + f v / 2|)
            ((hf'.add (hf.continuous.div_const 2)).abs) (-(3 / 2)) u d
  rw [hi, hj] at he
  simpa [mul_assoc] using he

theorem sum_logWeight_eq (f : ℝ → ℝ) {u d : ℝ}
    (hsupp : ∀ v, v ≤ 0 ∨ d ≤ v → f v = 0) :
    (∑ n ∈ Ioc ⌊Real.exp (u - d)⌋₊ ⌊Real.exp u⌋₊, logWeight f u (n : ℝ)) =
      ∑ n ∈ Icc 1 ⌈Real.exp u⌉₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) * f (u - Real.log n) := by
  have hs : (∑ n ∈ Ioc ⌊Real.exp (u - d)⌋₊ ⌊Real.exp u⌋₊,
      logWeight f u (n : ℝ)) = ∑ n ∈ Icc 1 ⌈Real.exp u⌉₊, logWeight f u (n : ℝ) := by
    apply sum_subset
    · intro n hn
      simp only [mem_Ioc, mem_Icc] at hn ⊢
      exact ⟨by omega, hn.2.trans (Nat.floor_le_ceil _)⟩
    · intro n hn hnot
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hn' : n ≤ ⌊Real.exp (u - d)⌋₊ ∨ ⌊Real.exp u⌋₊ < n := by
        simpa only [mem_Ioc, not_and_or, not_lt, not_le] using hnot
      have hz : f (u - Real.log n) = 0 := by
        apply hsupp
        rcases hn' with hn' | hn'
        · right
          have hnexp := (Nat.le_floor_iff (Real.exp_pos (u - d)).le).mp hn'
          have hln := Real.log_le_log hnpos hnexp
          rw [Real.log_exp] at hln
          linarith
        · left
          have hnexp := (Nat.floor_lt (Real.exp_pos u).le).mp hn'
          have hln := Real.log_lt_log (Real.exp_pos u) hnexp
          rw [Real.log_exp] at hln
          linarith
      simp [logWeight, hz]
  rw [hs]
  apply sum_congr rfl
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [Real.rpow_def_of_pos hnpos]
  simp only [logWeight, mul_comm (Real.log (n : ℝ)) (-(1 / 2 : ℝ))]

theorem weighted_discrepancy (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) {u d : ℝ} (hd : 0 ≤ d)
    (hsupp : ∀ v, v ≤ 0 ∨ d ≤ v → f v = 0) :
    |(∑ n ∈ Icc 1 ⌈Real.exp u⌉₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) * f (u - Real.log n)) -
        Real.exp (u / 2) * ∫ v in (0 : ℝ)..d, Real.exp (-v / 2) * f v| ≤
      (1 / 2) * Real.exp (-u / 2) *
        ∫ v in (0 : ℝ)..d, Real.exp (v / 2) * |deriv f v + f v / 2| := by
  have he := log_weight_discrepancy f hf hf' (u := u) hd
    (hsupp 0 (Or.inl le_rfl)) (hsupp d (Or.inr le_rfl))
  rwa [sum_logWeight_eq f hsupp] at he

theorem weighted_pole_cancellation (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) {u d : ℝ} (hd : 0 ≤ d)
    (hsupp : ∀ v, v ≤ 0 ∨ d ≤ v → f v = 0)
    (hpole : (∫ v in (0 : ℝ)..d, Real.exp (-v / 2) * f v) = 0) :
    |∑ n ∈ Icc 1 ⌈Real.exp u⌉₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) * f (u - Real.log n)| ≤
      (1 / 2) * Real.exp (-u / 2) *
        ∫ v in (0 : ℝ)..d, Real.exp (v / 2) * |deriv f v + f v / 2| := by
  simpa only [hpole, mul_zero, sub_zero] using weighted_discrepancy f hf hf' hd hsupp

#print axioms euler_discrepancy_half
#print axioms euler_discrepancy_nat
#print axioms integral_log_weight
#print axioms hasDerivAt_logWeight
#print axioms log_weight_discrepancy
#print axioms sum_logWeight_eq
#print axioms weighted_discrepancy
#print axioms weighted_pole_cancellation

end N.Semilocal.PoleCancellation
