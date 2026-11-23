import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A finite Weil criterion. Hidden rings `γ` (a zero `ρ = 1/2 + iγ`), finitely many, closed under
`γ ↦ -γ` and `γ ↦ conj γ` like zeta's zeros. A spin puts weights `c` on rings at positions `pos`;
its square pulls `F(γ) F(-γ)` on each hidden ring. All hidden rings sit on the 1/2 line (`γ` real)
exactly when no square of spins has a negative pull. -/

namespace FiniteWeil

open Complex Polynomial Finset

/-- The transform of the spin with weights `c` at positions `pos`, read at `z`. -/
noncomputable def transform {n : ℕ} (c pos : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (c i : ℂ) * exp (I * z * pos i)

/-- The pull of the spin's square on the hidden rings `Z`. -/
noncomputable def pull (Z : Finset ℂ) {n : ℕ} (c pos : Fin n → ℝ) : ℂ :=
  ∑ γ ∈ Z, transform c pos γ * transform c pos (-γ)

theorem transform_neg_of_real {n : ℕ} (c pos : Fin n → ℝ) (γ : ℂ) (hγ : γ.im = 0) :
    transform c pos (-γ) = (starRingEnd ℂ) (transform c pos γ) := by
  unfold transform
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hγr : γ = (γ.re : ℂ) := Complex.ext (by simp) (by simp [hγ])
  rw [hγr]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- On the line, every square pulls a square: never negative. -/
theorem pull_nonneg_of_real (Z : Finset ℂ) (hZ : ∀ γ ∈ Z, γ.im = 0) {n : ℕ}
    (c pos : Fin n → ℝ) : 0 ≤ (pull Z c pos).re := by
  unfold pull
  rw [re_sum]
  refine Finset.sum_nonneg fun γ hγ => ?_
  rw [transform_neg_of_real c pos γ (hZ γ hγ), Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Spacing the spin's rings by a small enough `τ` keeps every hidden ring apart. -/
theorem exists_spacing (Z : Finset ℂ) :
    ∃ τ : ℝ, 0 < τ ∧ Set.InjOn (fun γ : ℂ => exp (I * τ * γ)) Z := by
  set M : ℝ := ∑ γ ∈ Z, ∑ γ' ∈ Z, ‖γ - γ'‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hτ : 0 < Real.pi / (M + 1) := by have := Real.pi_pos; positivity
  refine ⟨Real.pi / (M + 1), hτ, ?_⟩
  intro γ hγ γ' hγ' h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hle : ‖γ - γ'‖ ≤ M := by
    have h1 : ‖γ - γ'‖ ≤ ∑ g ∈ Z, ‖γ - g‖ :=
      Finset.single_le_sum (f := fun g => ‖γ - g‖) (fun _ _ => norm_nonneg _) hγ'
    have h2 : ∑ g ∈ Z, ‖γ - g‖ ≤ M :=
      Finset.single_le_sum (f := fun x => ∑ g ∈ Z, ‖x - g‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hγ
    linarith
  have key : ((Real.pi / (M + 1) : ℝ) : ℂ) * (γ - γ') = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
    have h0 : I * (((Real.pi / (M + 1) : ℝ) : ℂ) * (γ - γ') - ((m * (2 * Real.pi) : ℝ) : ℂ)) = 0 := by
      have hm' := hm
      push_cast at hm' ⊢
      linear_combination hm'
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 I_ne_zero
    · linear_combination h0
  have hn := congrArg norm key
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hτ, abs_mul, abs_of_pos (by have := Real.pi_pos; positivity : (0 : ℝ) < 2 * Real.pi)] at hn
  have hsmall : Real.pi / (M + 1) * ‖γ - γ'‖ < Real.pi := by
    calc Real.pi / (M + 1) * ‖γ - γ'‖ ≤ Real.pi / (M + 1) * M := by gcongr
      _ < Real.pi := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith [Real.pi_pos]
  have hm0 : m = 0 := by
    by_contra hm0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm0
    nlinarith [Real.pi_pos]
  rw [hm0] at key
  simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero] at key
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd (Complex.ofReal_eq_zero.mp h0) hτ.ne'
  · exact sub_eq_zero.mp h0

/-- Off the line, some square of spins pulls negative. -/
theorem exists_negative_square (Z : Finset ℂ) (hneg : ∀ γ ∈ Z, -γ ∈ Z)
    (hconj : ∀ γ ∈ Z, (starRingEnd ℂ) γ ∈ Z) (a : ℂ) (ha : a ∈ Z) (him : a.im ≠ 0) :
    ∃ (n : ℕ) (c pos : Fin n → ℝ), (pull Z c pos).re < 0 := by
  classical
  obtain ⟨τ, hτ, hinj⟩ := exists_spacing Z
  set w : ℂ → ℂ := fun γ => exp (I * τ * γ) with hw
  set r : ℂ → ℝ := fun γ => (if γ = a then 1 else 0) - (if γ = -a then 1 else 0) with hr
  have r_odd : ∀ γ, r (-γ) = -r γ := by
    intro γ
    simp only [hr, neg_eq_iff_eq_neg, neg_inj]
    ring
  set rt : ℂ → ℝ := fun γ => (r γ + r (-(starRingEnd ℂ) γ)) / 2 with hrt
  have rt_odd : ∀ γ, rt (-γ) = -rt γ := by
    intro γ
    have h1 : r ((starRingEnd ℂ) γ) = -r (-(starRingEnd ℂ) γ) := by
      rw [← r_odd, neg_neg]
    simp only [hrt, map_neg, neg_neg, r_odd γ, h1]
    ring
  set q : ℂ[X] := Lagrange.interpolate Z w (fun γ => (r γ : ℂ)) with hq
  have hq_node : ∀ γ ∈ Z, q.eval (w γ) = r γ := fun γ hγ =>
    Lagrange.eval_interpolate_at_node (fun γ => (r γ : ℂ)) hinj hγ
  have hconj_w : ∀ γ, (starRingEnd ℂ) (w γ) = w (-(starRingEnd ℂ) γ) := by
    intro γ
    simp only [hw, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    ring
  have hF : ∀ γ ∈ Z, transform (n := q.natDegree + 1) (fun k => (q.coeff k).re)
      (fun k => (k : ℝ) * τ) γ = (rt γ : ℂ) := by
    intro γ hγ
    have hlt : q.natDegree < q.natDegree + 1 := Nat.lt_succ_self _
    have hA := eval_eq_sum_range' hlt (w γ)
    have hB := eval_eq_sum_range' hlt ((starRingEnd ℂ) (w γ))
    have hmem : -(starRingEnd ℂ) γ ∈ Z := hneg _ (hconj γ hγ)
    have e1 : q.eval (w γ) = r γ := hq_node γ hγ
    have e2 : q.eval ((starRingEnd ℂ) (w γ)) = r (-(starRingEnd ℂ) γ) := by
      rw [hconj_w]
      exact hq_node _ hmem
    have hT : transform (n := q.natDegree + 1) (fun k => (q.coeff k).re) (fun k => (k : ℝ) * τ) γ
        = ∑ k ∈ range (q.natDegree + 1), ((q.coeff k).re : ℂ) * w γ ^ k := by
      unfold transform
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hw]
      rw [← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hsplit : ∑ k ∈ range (q.natDegree + 1), ((q.coeff k).re : ℂ) * w γ ^ k
        = (1 / 2 : ℂ) * (∑ k ∈ range (q.natDegree + 1), q.coeff k * w γ ^ k
          + (starRingEnd ℂ) (∑ k ∈ range (q.natDegree + 1),
              q.coeff k * ((starRingEnd ℂ) (w γ)) ^ k)) := by
      rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, Complex.conj_conj, Complex.re_eq_add_conj]
      ring
    rw [hT, hsplit, ← hA, ← hB, e1, e2, Complex.conj_ofReal]
    simp only [hrt]
    push_cast
    ring
  refine ⟨q.natDegree + 1, fun k => (q.coeff k).re, fun k => (k : ℝ) * τ, ?_⟩
  have hpull : pull Z (n := q.natDegree + 1) (fun k => (q.coeff k).re) (fun k => (k : ℝ) * τ)
      = ∑ γ ∈ Z, ((-(rt γ) ^ 2 : ℝ) : ℂ) := by
    unfold pull
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [hF γ hγ, hF (-γ) (hneg γ hγ), rt_odd]
    push_cast
    ring
  have ha0 : a ≠ -a := by
    intro h
    apply him
    have : a = 0 := by linear_combination h / 2
    simp [this]
  have hca : -(starRingEnd ℂ) a ≠ -a := by
    intro h
    exact him (Complex.conj_eq_iff_im.mp (neg_inj.mp h))
  have hra : r a = 1 := by simp [hr, ha0]
  have hrca : 0 ≤ r (-(starRingEnd ℂ) a) := by
    simp only [hr, if_neg hca]
    split_ifs <;> norm_num
  have hrta : 1 / 2 ≤ rt a := by
    simp only [hrt]
    linarith
  rw [hpull, re_sum]
  simp only [Complex.ofReal_re]
  have hsq : rt a ^ 2 ≤ ∑ γ ∈ Z, rt γ ^ 2 :=
    Finset.single_le_sum (f := fun γ => rt γ ^ 2) (fun _ _ => sq_nonneg _) ha
  have hpos2 : 0 < rt a ^ 2 := by positivity
  rw [Finset.sum_neg_distrib]
  linarith

/-- The finite Weil criterion. -/
theorem finite_weil (Z : Finset ℂ) (hneg : ∀ γ ∈ Z, -γ ∈ Z)
    (hconj : ∀ γ ∈ Z, (starRingEnd ℂ) γ ∈ Z) :
    (∀ γ ∈ Z, γ.im = 0) ↔ ∀ (n : ℕ) (c pos : Fin n → ℝ), 0 ≤ (pull Z c pos).re := by
  constructor
  · intro h n c pos
    exact pull_nonneg_of_real Z h c pos
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, ha, him⟩ := hcon
    obtain ⟨n, c, pos, hlt⟩ := exists_negative_square Z hneg hconj a ha him
    linarith [h n c pos]

end FiniteWeil

#print axioms FiniteWeil.pull_nonneg_of_real
#print axioms FiniteWeil.exists_negative_square
#print axioms FiniteWeil.finite_weil
