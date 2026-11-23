import NoZerosRight
import GRH
import CharacterStacking

open Complex Filter Topology Finset ArithmeticFunction Set

namespace N.CharacterWalk

noncomputable def partialSum (b : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, b n

def ThetaBound (θ : ℝ) (A : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    ‖A N‖ ≤ C * (N : ℝ) ^ (θ + ε)

noncomputable def twistedMu {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (moebius n : ℂ)

noncomputable def muWalk {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  partialSum (twistedMu χ)

section Abel
variable (b : ℕ → ℂ)

noncomputable def abelTerm (n : ℕ) (s : ℂ) : ℂ :=
  partialSum b (n + 1) * ((((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((n + 2 : ℕ) : ℝ) : ℂ) ^ (-s))

noncomputable def abelSum (s : ℂ) : ℂ := ∑' n, abelTerm b n s

theorem abelTerm_differentiable (n : ℕ) : Differentiable ℂ (abelTerm b n) := by
  intro s
  have h1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 : (((n + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))).const_mul _

section Bound

variable {a σ₀ C : ℝ} (ha : 0 < a) (haσ : a < σ₀) (hC : 0 ≤ C)
  (hM : ∀ n : ℕ, ‖partialSum b (n + 1)‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ a)
include ha haσ hC hM

theorem abelTerm_bound (R : ℝ) (n : ℕ) (s : ℂ) (hs : σ₀ < s.re) (hsR : ‖s‖ < R) :
    ‖abelTerm b n s‖ ≤ C * R * ((n + 1 : ℕ) : ℝ) ^ (a - σ₀ - 1) := by
  have hx : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hxpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hstep := cpow_step_bound ((n + 1 : ℕ) : ℝ) hx s (by linarith)
  rw [show (((n + 1 : ℕ) : ℝ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring] at hstep
  rw [abelTerm, norm_mul]
  calc ‖partialSum b (n + 1)‖ * ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((n + 2 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ a) * (R * ((n + 1 : ℕ) : ℝ) ^ (-σ₀ - 1)) := by
        refine mul_le_mul (hM n) (hstep.trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul hsR.le (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
          (by positivity) (by linarith [norm_nonneg s])
    _ = C * R * ((n + 1 : ℕ) : ℝ) ^ (a - σ₀ - 1) := by
        rw [show a - σ₀ - 1 = a + (-σ₀ - 1) by ring, Real.rpow_add hxpos]; ring

omit ha hC hM in
theorem abelBound_summable (R : ℝ) :
    Summable (fun n : ℕ => C * R * ((n + 1 : ℕ) : ℝ) ^ (a - σ₀ - 1)) := by
  refine Summable.mul_left _ ?_
  have := (Real.summable_nat_rpow (p := a - σ₀ - 1)).mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr this

theorem abelTerm_summable (s : ℂ) (hs : σ₀ < s.re) : Summable (fun n => abelTerm b n s) :=
  Summable.of_norm_bounded (abelBound_summable haσ (‖s‖ + 1))
    (fun n => abelTerm_bound b ha haσ hC hM _ n s hs (by linarith))

theorem abelSum_differentiableOn : DifferentiableOn ℂ (abelSum b) {s | σ₀ < s.re} := by
  intro s hs
  set U : Set ℂ := {w | σ₀ < w.re} ∩ {w | ‖w‖ < ‖s‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ (abelSum b) U :=
    differentiableOn_tsum_of_summable_norm (abelBound_summable haσ (‖s‖ + 1))
      (fun n => (abelTerm_differentiable b n).differentiableOn) hU
      (fun n w hw => abelTerm_bound b ha haσ hC hM _ n w hw.1 hw.2)
  exact (hd.differentiableAt (hU.mem_nhds ⟨hs, by simp⟩)).differentiableWithinAt

end Bound

theorem abel_partial (s : ℂ) (N : ℕ) :
    ∑ n ∈ range N, b (n + 1) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) =
      partialSum b N * (((N + 1 : ℕ) : ℝ) : ℂ) ^ (-s) + ∑ n ∈ range N, abelTerm b n s := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, abelTerm]
    have hM : partialSum b (N + 1) = partialSum b N + b (N + 1) := by
      simp only [partialSum]; rw [sum_Icc_succ_top (by omega)]
    rw [hM]; push_cast; ring

theorem abelSum_eq_LSeries {a C : ℝ} (ha : 0 < a) (ha1 : a < 1) (hC : 0 ≤ C)
    (hM : ∀ n : ℕ, ‖partialSum b (n + 1)‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ a)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable b s → abelSum b s = LSeries b s := by
  intro hsum
  have h1 : HasSum (fun n => LSeries.term b s (n + 1))
      (LSeries b s) := by
    have := (hasSum_nat_add_iff' 1).mpr hsum.LSeriesHasSum
    simpa using this
  have hterm : ∀ n : ℕ, LSeries.term b s (n + 1) =
      b (n + 1) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    intro n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpow_neg, div_eq_mul_inv]
    simp
  simp_rw [hterm] at h1
  have hlim := h1.tendsto_sum_nat
  simp_rw [abel_partial b] at hlim
  have hMall : ∀ N : ℕ, ‖partialSum b N‖ ≤ C * ((N + 1 : ℕ) : ℝ) ^ a := by
    intro N
    rcases N with _ | N
    · simp [partialSum]; positivity
    · refine (hM N).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) ha.le) hC)
  have hb : Tendsto (fun N : ℕ => partialSum b N * (((N + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => C * ((N + 1 : ℕ) : ℝ) ^ (-(s.re - a))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - a)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h.const_mul C
    refine squeeze_zero_norm (fun N => ?_) ht
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
    calc ‖partialSum b N‖ * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ C * ((N + 1 : ℕ) : ℝ) ^ a * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hMall N) (by positivity)
      _ = C * ((N + 1 : ℕ) : ℝ) ^ (-(s.re - a)) := by
          rw [mul_assoc, ← Real.rpow_add hpos]; ring_nf
  have hT : Tendsto (fun N => ∑ n ∈ range N, abelTerm b n s) atTop
      (𝓝 (LSeries b s)) := by
    have := hlim.sub hb
    simpa using this
  have hS := (abelTerm_summable b (σ₀ := (1 + a) / 2) ha (by linarith) hC hM s
    (by linarith)).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hS hT


end Abel

open scoped Classical in
noncomputable def lReg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q
  else fun s => (s - 1) * χ.LFunction s

theorem lReg_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (lReg χ) := by
  classical
  by_cases hχ : χ = 1
  · simpa [lReg, hχ] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simp only [lReg, ite_eq_right hχ]
    intro s
    exact (differentiableAt_id.sub_const 1).mul
      (DirichletCharacter.differentiable_LFunction hχ s)

theorem lReg_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    lReg χ s = (s - 1) * χ.LFunction s := by
  classical
  by_cases hχ : χ = 1
  · simp [lReg, hχ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar]
  · simp [lReg, hχ]

theorem no_zeros_right_of_muTheta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (h : ThetaBound θ (muWalk χ)) :
    ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 → χ.LFunction ρ ≠ 0 := by
  intro ρ hρ hρ1 hz
  set ε : ℝ := min ((ρ.re - θ) / 3) ((1 - θ) / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (ρ.re - θ) / 3 := min_le_left _ _
  have hε2 : ε ≤ (1 - θ) / 3 := min_le_right _ _
  obtain ⟨C₀, hC₀⟩ := h ε hε
  set C := max C₀ 0
  set a : ℝ := θ + ε
  set σ₀ : ℝ := θ + 2 * ε
  have ha : 0 < a := by simp only [a]; linarith
  have haσ : a < σ₀ := by simp only [a, σ₀]; linarith
  have hC : 0 ≤ C := le_max_right _ _
  have hM : ∀ n : ℕ, ‖partialSum (twistedMu χ) (n + 1)‖ ≤
      C * ((n + 1 : ℕ) : ℝ) ^ a := fun n =>
    (hC₀ (n + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set H : Set ℂ := {s | σ₀ < s.re}
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_re
  set F : ℂ → ℂ := fun s => abelSum (twistedMu χ) s * lReg χ s - (s - 1)
  have hF : AnalyticOnNhd ℂ F H := by
    refine DifferentiableOn.analyticOnNhd ?_ hHo
    exact ((abelSum_differentiableOn (twistedMu χ) ha haσ hC hM).mul
      (lReg_differentiable χ).differentiableOn).sub (differentiableOn_id.sub_const 1)
  have hρH : ρ ∈ H := by simp only [H, mem_ofPred_eq, σ₀]; linarith
  set z₀ : ℂ := ((ρ.re + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ H := by simp only [H, z₀, mem_ofPred_eq, ofReal_re, σ₀]; linarith
  have hFz₀ : F =ᶠ[𝓝 z₀] 0 := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp [z₀]; linarith)] with w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    have hsum : LSeriesSummable (twistedMu χ) w :=
      χ.LSeriesSummable_mul (LSeriesSummable_moebius_iff.mpr hw)
    have hinv := abelSum_eq_LSeries (twistedMu χ) ha
      (by simp only [a]; linarith) hC hM w hw hsum
    have hprod := DirichletCharacter.LSeries.mul_mu_eq_one χ hw
    rw [← χ.LFunction_eq_LSeries hw] at hprod
    change χ.LFunction w * LSeries (twistedMu χ) w = 1 at hprod
    simp only [F, lReg_eq χ hw1, Pi.zero_apply, hinv]
    linear_combination (w - 1) * hprod
  have hEq := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt σ₀).isPreconnected hz₀ hFz₀ hρH
  simp only [F, lReg_eq χ hρ1, hz, mul_zero, zero_sub, Pi.zero_apply,
    neg_eq_zero] at hEq
  exact hρ1 (sub_eq_zero.mp hEq)

theorem gammaFactor_ne_zero_of_pos_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)

theorem reflected_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : χ.LFunction s = 0) : (χ⁻¹).LFunction (1 - s) = 0 := by
  have hsne : s ≠ 0 := by intro he; simp [he] at hs0
  have hcomplete : χ.completedLFunction s = 0 := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl hsne)] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (gammaFactor_ne_zero_of_pos_re χ hs0)
  have hinv : (χ⁻¹).IsPrimitive := by
    change (χ⁻¹).conductor = q
    rw [χ.conductor_inv]
    exact hχ
  have heq := hinv.completedLFunction_one_sub s
  simp only [inv_inv, hcomplete, mul_zero] at heq
  rw [(χ⁻¹).LFunction_eq_completed_div_gammaFactor (1 - s) (.inl ?_), heq, zero_div]
  intro he
  have hre := congrArg Complex.re he
  simp only [sub_re, one_re, zero_re] at hre
  linarith

theorem muWalk_bound_implies_GRH
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ThetaBound (1 / 2) (muWalk χ)) : N.GRH := by
  apply N.grh_iff_primitive.mpr
  intro q _ χ hχ s hs0 hs1 hz
  rcases lt_trichotomy s.re (1 / 2) with hleft | heq | hright
  · have hzmirror := reflected_zero χ hχ hs0 hs1 hz
    have hrightmirror : (1 / 2 : ℝ) < (1 - s).re := by
      simp only [sub_re, one_re]; linarith
    have hsne : 1 - s ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp only [sub_re, one_re] at hre
      linarith
    exact False.elim ((no_zeros_right_of_muTheta (χ⁻¹) (by norm_num) (by norm_num)
      (h q χ⁻¹) (1 - s) hrightmirror hsne) hzmirror)
  · exact heq
  · have hsne : s ≠ 1 := by intro he; simp [he] at hs1
    exact False.elim ((no_zeros_right_of_muTheta χ (by norm_num) (by norm_num)
      (h q χ) s hright hsne) hz)


theorem muWalk_eq_mertens {q : ℕ} (χ : DirichletCharacter ℂ q) :
    muWalk χ = mertens χ := by
  funext N
  simp only [muWalk, partialSum, twistedMu, mertens]
  congr 1

theorem muTheta_iff_liouvilleTheta {q : ℕ} (χ : DirichletCharacter ℂ q)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ThetaBound θ (muWalk χ) ↔ ThetaBound θ (liouvilleWalk χ) := by
  rw [muWalk_eq_mertens]
  constructor
  · intro h ε hε
    exact liouvilleWalk_bound_of_mertens χ (by linarith) (h ε hε)
  · intro h ε hε
    exact mertens_bound_of_liouvilleWalk χ (by linarith) (h ε hε)

theorem liouvilleWalk_bound_implies_GRH
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ThetaBound (1 / 2) (liouvilleWalk χ)) : N.GRH := by
  apply muWalk_bound_implies_GRH
  intro q _ χ
  exact (muTheta_iff_liouvilleTheta χ le_rfl).mpr (h q χ)

theorem liouvilleWalk_bound_implies_RH
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ThetaBound (1 / 2) (liouvilleWalk χ)) : RiemannHypothesis :=
  N.grh_implies_RH (liouvilleWalk_bound_implies_GRH h)

#print axioms no_zeros_right_of_muTheta
#print axioms reflected_zero
#print axioms muWalk_bound_implies_GRH
#print axioms muTheta_iff_liouvilleTheta
#print axioms liouvilleWalk_bound_implies_GRH
#print axioms liouvilleWalk_bound_implies_RH

end N.CharacterWalk
