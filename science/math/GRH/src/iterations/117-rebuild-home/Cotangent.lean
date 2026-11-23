import Vasyunin

/-! **117, Vasyunin milestone 3: the cotangent form.**

Three facts turn the digamma form into Vasyunin's formula:
* reflection: ψ(1 − z) − ψ(z) = π cot(πz)  (from Mathlib's cotangent series);
* Gauss's sum: Σ_{r=1}^{b} ψ(r/b) = −bγ − b log b  (from the harmonic numbers);
* the gear symmetry: {(b − m)a/b} = 1 − {ma/b} for coprime a, b and 0 < m < b. -/

namespace N.Vasyunin

open MeasureTheory Filter Topology Real Finset

noncomputable section

/-- Partial sums of the reflection, by induction. -/
lemma reflect_partial (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (N : ℕ) :
    ∑ m ∈ range (N + 1), 1 / ((m : ℝ) + z) - ∑ m ∈ range (N + 1), 1 / ((m : ℝ) + (1 - z)) =
      1 / z + ∑ n ∈ range N, (1 / (z - ((n : ℝ) + 1)) + 1 / (z + ((n : ℝ) + 1))) - 1 / ((N : ℝ) + 1 - z) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (fun m => 1 / ((m : ℝ) + z)), sum_range_succ (fun m => 1 / ((m : ℝ) + (1 - z))),
      sum_range_succ (fun n => 1 / (z - ((n : ℝ) + 1)) + 1 / (z + ((n : ℝ) + 1)))]
    have h1 : ((N : ℝ) + 1 - z) ≠ 0 := by have := N.cast_nonneg (α := ℝ); intro h; linarith
    have h2 : (((N + 1 : ℕ) : ℝ) + (1 - z)) ≠ 0 := by have := N.cast_nonneg (α := ℝ); push_cast; intro h; linarith
    have h3 : (z - ((N : ℝ) + 1)) ≠ 0 := by have := N.cast_nonneg (α := ℝ); intro h; linarith
    have h4 : (z + ((N : ℝ) + 1)) ≠ 0 := by have := N.cast_nonneg (α := ℝ); intro h; linarith
    have h5 : (((N + 1 : ℕ) : ℝ) + z) ≠ 0 := by have := N.cast_nonneg (α := ℝ); push_cast; intro h; linarith
    have h6 : (((N + 1 : ℕ) : ℝ) + 1 - z) ≠ 0 := by have := N.cast_nonneg (α := ℝ); push_cast; intro h; linarith
    linear_combination ih + (by push_cast; field_simp; ring : (1 / (((N + 1 : ℕ) : ℝ) + z) - 1 / (((N + 1 : ℕ) : ℝ) + (1 - z))) =
      (1 / (z - ((N : ℝ) + 1)) + 1 / (z + ((N : ℝ) + 1))) - 1 / (((N + 1 : ℕ) : ℝ) + 1 - z) + 1 / ((N : ℝ) + 1 - z))

/-- **Reflection:** ψ(1 − z) − ψ(z) = π cot(πz) for 0 < z < 1. -/
theorem psi_reflect {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : psi (1 - z) - psi z = π * Real.cot (π * z) := by
  have h1z : 0 < 1 - z := by linarith
  -- the psi side
  have hA : Tendsto (fun N : ℕ => ∑ m ∈ range N, 1 / ((m : ℝ) + z) - ∑ m ∈ range N, 1 / ((m : ℝ) + (1 - z)))
      atTop (𝓝 (psi (1 - z) - psi z)) := by
    have h := (tendsto_sum_inv_sub_log hz0).sub (tendsto_sum_inv_sub_log h1z)
    rw [show -psi z - -psi (1 - z) = psi (1 - z) - psi z by ring] at h
    refine h.congr fun N => ?_; ring
  -- the cotangent side (Mathlib's Mittag-Leffler series, read on the real line)
  have hzC : (z : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    simp at h
    have : (0 : ℝ) < n := by rw [h]; exact hz0
    have : (n : ℝ) < 1 := by rw [h]; exact hz1
    have h0 : (0 : ℤ) < n := by exact_mod_cast ‹(0 : ℝ) < n›
    have h1 : n < (1 : ℤ) := by exact_mod_cast ‹(n : ℝ) < 1›
    omega
  have hBC := (summable_cotTerm hzC).hasSum.tendsto_sum_nat
  have hts : ∑' n, cotTerm (z : ℂ) n = ↑π * Complex.cot (↑π * (z : ℂ)) - 1 / (z : ℂ) := by
    rw [cot_series_rep' hzC]
  rw [hts] at hBC
  have hB : Tendsto (fun N : ℕ => ∑ n ∈ range N, (1 / (z - ((n : ℝ) + 1)) + 1 / (z + ((n : ℝ) + 1))))
      atTop (𝓝 (π * Real.cot (π * z) - 1 / z)) := by
    have h := (Complex.continuous_re.tendsto _).comp hBC
    have hval : (↑π * Complex.cot (↑π * (z : ℂ)) - 1 / (z : ℂ)).re = π * Real.cot (π * z) - 1 / z := by
      rw [show (↑π * (z : ℂ)) = ((π * z : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cot]
      rw [show (↑π * ((Real.cot (π * z) : ℝ) : ℂ) - 1 / (z : ℂ)) = ((π * Real.cot (π * z) - 1 / z : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    rw [hval] at h
    refine h.congr fun N => ?_
    simp only [Function.comp_apply]
    rw [Complex.re_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold cotTerm
    rw [show (1 / ((z : ℂ) - ((n : ℂ) + 1)) + 1 / ((z : ℂ) + ((n : ℂ) + 1))) =
      ((1 / (z - ((n : ℝ) + 1)) + 1 / (z + ((n : ℝ) + 1)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  -- compare through the partial-sum identity
  have hA' := hA.comp (tendsto_add_atTop_nat 1)
  have hvan : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1 - z)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => (N : ℝ) + 1 - z) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine (this.inv_tendsto_atTop).congr fun N => ?_
    simp only [Pi.inv_apply, one_div]
  have hC := ((tendsto_const_nhds (x := 1 / z)).add hB).sub hvan
  have heq : ∀ N : ℕ, ((fun N : ℕ => ∑ m ∈ range N, 1 / ((m : ℝ) + z) -
      ∑ m ∈ range N, 1 / ((m : ℝ) + (1 - z))) ∘ fun N => N + 1) N =
      1 / z + ∑ n ∈ range N, (1 / (z - ((n : ℝ) + 1)) + 1 / (z + ((n : ℝ) + 1))) - 1 / ((N : ℝ) + 1 - z) :=
    fun N => reflect_partial z hz0 hz1 N
  have := tendsto_nhds_unique (hA'.congr heq) hC
  linarith

/-- **Gauss's sum:** Σ_{r<b} ψ((r+1)/b) = −bγ − b log b. -/
theorem gauss_sum {b : ℕ} (hb : 1 ≤ b) :
    ∑ r ∈ range b, psi (((r : ℝ) + 1) / b) = -(b * eulerMascheroniConstant) - b * Real.log b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hL := tendsto_finsetSum (range b) fun r _ => tendsto_sum_inv_sub_log (z := ((r : ℝ) + 1) / b) (by positivity)
  have hR : Tendsto (fun N : ℕ => (b : ℝ) * (((harmonic (N * b) : ℝ) - Real.log ((N * b : ℕ) : ℝ))) + b * Real.log b)
      atTop (𝓝 (b * eulerMascheroniConstant + b * Real.log b)) :=
    ((Real.tendsto_harmonic_sub_log.comp (tendsto_mul_nat hb)).const_mul _).add_const _
  have heq : ∀ N : ℕ, 1 ≤ N → ∑ r ∈ range b, (∑ m ∈ range N, 1 / ((m : ℝ) + ((r : ℝ) + 1) / b) - Real.log N) =
      (b : ℝ) * (((harmonic (N * b) : ℝ) - Real.log ((N * b : ℕ) : ℝ))) + b * Real.log b := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hH : (harmonic (N * b) : ℝ) = ∑ m ∈ range N, ∑ r ∈ range b, 1 / ((m : ℝ) * b + r + 1) := by
      rw [harmonic_eq_sum_Icc]; push_cast
      rw [sum_Icc_eq_range (fun i => ((i : ℝ))⁻¹), sum_range_mul_split]
      refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
      push_cast; rw [one_div]
    rw [hH, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
    have hterm : ∑ m ∈ range N, ∑ r ∈ range b, 1 / ((m : ℝ) + ((r : ℝ) + 1) / b) =
        (b : ℝ) * ∑ m ∈ range N, ∑ r ∈ range b, 1 / ((m : ℝ) * b + r + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
      field_simp; ring
    rw [hterm]
    push_cast
    rw [Real.log_mul hN0.ne' hb0.ne']
    ring
  have h := tendsto_nhds_unique (hL.congr' ((eventually_ge_atTop 1).mono fun N hN => heq N hN)) hR
  rw [sum_neg_distrib] at h
  linarith

lemma psi_one : psi 1 = -eulerMascheroniConstant := by
  unfold psi; simp

/-- A gear fraction of a coprime pair is never whole before the gear comes home. -/
lemma fract_ne_zero {a b m : ℕ} (hab : Nat.Coprime a b) (hm1 : 1 ≤ m) (hmb : m < b) :
    Int.fract ((m : ℝ) * a / b) ≠ 0 := by
  intro h
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hy : (m : ℝ) * a / b = ⌊(m : ℝ) * a / b⌋ := by
    have := Int.self_sub_floor ((m : ℝ) * a / b); rw [← this] at h; linarith
  have hz : ((m * a : ℕ) : ℤ) = ⌊(m : ℝ) * a / b⌋ * (b : ℤ) := by
    have : (m : ℝ) * a = (⌊(m : ℝ) * a / b⌋ : ℝ) * b := by rw [← hy]; field_simp
    exact_mod_cast this
  have hdvd : b ∣ m * a := by
    have : (b : ℤ) ∣ ((m * a : ℕ) : ℤ) := ⟨⌊(m : ℝ) * a / b⌋, by rw [hz]; ring⟩
    exact_mod_cast this
  have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_right hab.symm hdvd)
  omega

/-- **The gear symmetry:** {(b − m)a/b} = 1 − {ma/b}. -/
lemma fract_symm {a b m : ℕ} (hab : Nat.Coprime a b) (hm1 : 1 ≤ m) (hmb : m < b) :
    Int.fract (((b - m : ℕ) : ℝ) * a / b) = 1 - Int.fract ((m : ℝ) * a / b) := by
  have hb0 : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < b)).ne'
  have : ((b - m : ℕ) : ℝ) * a / b = -((m : ℝ) * a / b) + (a : ℕ) := by
    rw [Nat.cast_sub hmb.le]; field_simp; ring
  rw [this, Int.fract_add_natCast, Int.fract_neg (fract_ne_zero hab hm1 hmb)]

/-- Vasyunin's cotangent sum V(a, b) = Σ_{m<b} {ma/b} cot(πm/b). -/
def V (a b : ℕ) : ℝ := ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * Real.cot (π * (((r : ℝ) + 1) / b))

/-- **The gear-fraction digamma sum in cotangent form.** -/
theorem T_eq {a b : ℕ} (hab : Nat.Coprime a b) (hb : 1 ≤ b) :
    ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * psi (((r : ℝ) + 1) / b) =
      (-(((b : ℝ) - 1) * eulerMascheroniConstant) - b * Real.log b - π * V a b) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have hb0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set f : ℕ → ℝ := fun s => Int.fract (((s : ℝ) + 1) * a / ((n + 1 : ℕ) : ℝ))
  set z : ℕ → ℝ := fun s => ((s : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)
  have hlast : f n = 0 := by
    simp only [f]
    rw [show ((n : ℝ) + 1) * a / ((n + 1 : ℕ) : ℝ) = ((a : ℕ) : ℝ) by push_cast; field_simp]
    exact Int.fract_natCast a
  have hz1 : ∀ s ∈ range n, 0 < z s ∧ z s < 1 := by
    intro s hs; rw [mem_range] at hs
    have : (s : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hs
    refine ⟨by positivity, ?_⟩
    simp only [z]; rw [div_lt_one hb0]; push_cast; linarith
  have hrefl_z : ∀ s ∈ range n, z (n - 1 - s) = 1 - z s := by
    intro s hs; rw [mem_range] at hs
    simp only [z]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have hrefl_f : ∀ s ∈ range n, f (n - 1 - s) = 1 - f s := by
    intro s hs; rw [mem_range] at hs
    have h := fract_symm (a := a) (b := n + 1) (m := s + 1) hab (by omega) (by omega)
    simp only [f]
    rw [show ((n - 1 - s : ℕ) : ℝ) + 1 = ((n + 1 - (s + 1) : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring, h]
    push_cast; ring_nf
  -- the sum over range (n+1) drops its last term
  have hT : ∑ r ∈ range (n + 1), Int.fract (((r : ℝ) + 1) * a / ((n + 1 : ℕ) : ℝ)) *
      psi (((r : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) = ∑ s ∈ range n, f s * psi (z s) := by
    rw [sum_range_succ]
    have h0 : Int.fract (((n : ℝ) + 1) * a / ((n + 1 : ℕ) : ℝ)) = 0 := hlast
    rw [h0, zero_mul, add_zero]
  have hV : V a (n + 1) = ∑ s ∈ range n, f s * Real.cot (π * z s) := by
    unfold V; rw [sum_range_succ]
    have h0 : Int.fract (((n : ℝ) + 1) * a / ((n + 1 : ℕ) : ℝ)) = 0 := hlast
    rw [h0, zero_mul, add_zero]
  -- reflection of the index
  have hR1 : ∑ s ∈ range n, f s * psi (z s) = ∑ s ∈ range n, (1 - f s) * psi (1 - z s) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    rw [hrefl_f s hs, hrefl_z s hs]
  have hR2 : ∑ s ∈ range n, psi (1 - z s) = ∑ s ∈ range n, psi (z s) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    rw [hrefl_z s hs]
    congr 1; ring
  have hG : ∑ s ∈ range n, psi (z s) = -((n + 1 : ℕ) * eulerMascheroniConstant) -
      (n + 1 : ℕ) * Real.log ((n + 1 : ℕ) : ℝ) + eulerMascheroniConstant := by
    have h := gauss_sum (b := n + 1) (by omega)
    rw [sum_range_succ] at h
    have h1 : psi (((n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) = -eulerMascheroniConstant := by
      rw [show ((n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, psi_one]
    rw [h1] at h
    simp only [z]
    linarith
  -- 2T = Σ ψ(1−z) − π Σ f cot
  have h2T : 2 * ∑ s ∈ range n, f s * psi (z s) =
      ∑ s ∈ range n, psi (1 - z s) - π * ∑ s ∈ range n, f s * Real.cot (π * z s) := by
    have : ∀ s ∈ range n, f s * psi (z s) + (1 - f s) * psi (1 - z s) =
        psi (1 - z s) - π * (f s * Real.cot (π * z s)) := by
      intro s hs
      have := psi_reflect (hz1 s hs).1 (hz1 s hs).2
      linear_combination (-(f s)) * this
    calc 2 * ∑ s ∈ range n, f s * psi (z s)
        = ∑ s ∈ range n, f s * psi (z s) + ∑ s ∈ range n, (1 - f s) * psi (1 - z s) := by rw [← hR1]; ring
      _ = ∑ s ∈ range n, (psi (1 - z s) - π * (f s * Real.cot (π * z s))) := by
          rw [← sum_add_distrib]; exact sum_congr rfl this
      _ = _ := by rw [sum_sub_distrib, mul_sum]
  rw [hT, hV]
  have := h2T
  rw [hR2, hG] at this
  push_cast at this ⊢
  linarith

/-- **Vasyunin's formula** (1995): for coprime a, b ≥ 1,
⟨tick_a, tick_b⟩ = (log 2π − γ)(a + b)/(2ab) + (b − a)/(2ab)·log(a/b) − π/(2ab)·(V(a,b) + V(b,a)). -/
theorem vasyunin {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ x in Set.Ioi (0 : ℝ), Int.fract (1 / ((a : ℝ) * x)) * Int.fract (1 / ((b : ℝ) * x)) =
      (Real.log (2 * π) - eulerMascheroniConstant) * (a + b) / (2 * a * b) +
        (b - a) / (2 * a * b) * Real.log ((a : ℝ) / b) - π / (2 * a * b) * (V a b + V b a) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [pair_ticks hab ha hb, T_eq hab hb, T_eq hab.symm ha]
  rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by positivity) hb0.ne',
    Real.log_div ha0.ne' hb0.ne']
  field_simp
  ring

#print axioms psi_reflect
#print axioms gauss_sum
#print axioms T_eq
#print axioms vasyunin

end
end N.Vasyunin
