import Mathlib

/-! **117, Vasyunin milestone 2, parts A–C: a pair of ticks at a finite budget, exactly.**

With F(t) = {t/a}{t/b}/t² (the pair of ticks after x = 1/t) and X = N·a·b:

  ∫_{(0,X]} F = X/(ab) − (1/a)Σ_{k≤Na} (log X − log(kb)) − (1/b)Σ_{j≤Nb} (log X − log(ja))
               + Σ_{j≤Nb, k≤Na} (1/max(ja,kb) − 1/X).

Each tick is written through its floor, and each floor as a count of the gear's homecomings:
⌊t/a⌋ = #{j ≥ 1 : ja ≤ t}. -/

namespace N.Vasyunin

open MeasureTheory Filter Topology Real

noncomputable section

/-- The pair of ticks after x = 1/t. -/
def F (a b : ℕ) (t : ℝ) : ℝ := Int.fract (t / a) * Int.fract (t / b) / t ^ 2

lemma natFloor_cast {y : ℝ} (hy : 0 ≤ y) : ((⌊y⌋₊ : ℕ) : ℝ) = ((⌊y⌋ : ℤ) : ℝ) := by
  rw [← Int.natCast_floor_eq_floor hy]; rfl

/-- A floor as a count of homecomings, up to a budget. -/
lemma floor_eq_count {a M : ℕ} (ha : 1 ≤ a) {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M * a) :
    ((⌊t / a⌋₊ : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, (Set.Ici ((j : ℝ) * a)).indicator (fun _ => (1 : ℝ)) t := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hle : ⌊t / a⌋₊ ≤ M := Nat.floor_le_of_le (by rw [div_le_iff₀ ha0]; exact htM)
  have hset : (Finset.Icc 1 M).filter (fun j : ℕ => t ∈ Set.Ici ((j : ℝ) * a)) =
      Finset.Icc 1 ⌊t / a⌋₊ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ici]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, Nat.le_floor (by rw [le_div_iff₀ ha0]; exact h2)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans hle⟩, ?_⟩
      have := (Nat.le_floor_iff (div_nonneg ht0 ha0.le)).mp h2
      rwa [le_div_iff₀ ha0] at this
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

/-- The pointwise decomposition: F = 1/(ab) − (⌊t/b⌋/a + ⌊t/a⌋/b)/t + ⌊t/a⌋⌊t/b⌋/t². -/
lemma F_decomp {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {t : ℝ} (ht : 0 < t) :
    F a b t = 1 / (a * b) - ((⌊t / b⌋₊ : ℝ) / a + (⌊t / a⌋₊ : ℝ) / b) * (1 / t) +
      (⌊t / a⌋₊ : ℝ) * (⌊t / b⌋₊ : ℝ) * (1 / t ^ 2) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  unfold F
  rw [Int.fract, Int.fract, ← natFloor_cast (div_nonneg ht.le ha0.le),
    ← natFloor_cast (div_nonneg ht.le hb0.le)]
  field_simp
  ring

/-- ∫ over (0, X] of [c ≤ t]·h(t) is ∫_c^X h. -/
lemma indicator_integral {c X : ℝ} (hc : 0 < c) (hcX : c ≤ X) (h : ℝ → ℝ) :
    ∫ t in Set.Ioc 0 X, (Set.Ici c).indicator h t = ∫ t in c..X, h t := by
  rw [setIntegral_indicator measurableSet_Ici]
  have : Set.Ioc 0 X ∩ Set.Ici c = Set.Icc c X := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hc h1, h2⟩, h1⟩
  rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcX]

lemma integrableOn_ind {c X : ℝ} (hc : 0 < c) (p : ℕ) :
    IntegrableOn ((Set.Ici c).indicator (fun t : ℝ => 1 / t ^ p)) (Set.Ioc 0 X) := by
  rw [integrableOn_indicator_iff measurableSet_Ici]
  refine (ContinuousOn.integrableOn_compact (isCompact_Icc (a := c) (b := max c X)) ?_).mono_set ?_
  · refine continuousOn_const.div (continuousOn_id.pow p) fun t ht => ?_
    exact pow_ne_zero _ (lt_of_lt_of_le hc ht.1).ne'
  · intro t ht; exact ⟨ht.1, ht.2.2.trans (le_max_right _ _)⟩

lemma ind_inv {c X : ℝ} (hc : 0 < c) (hcX : c ≤ X) :
    ∫ t in Set.Ioc 0 X, (Set.Ici c).indicator (fun t : ℝ => 1 / t ^ 1) t = Real.log X - Real.log c := by
  rw [indicator_integral hc hcX]
  simp only [pow_one, one_div]
  rw [integral_inv_of_pos hc (lt_of_lt_of_le hc hcX), Real.log_div (lt_of_lt_of_le hc hcX).ne' hc.ne']

lemma ind_inv_sq {c X : ℝ} (hc : 0 < c) (hcX : c ≤ X) :
    ∫ t in Set.Ioc 0 X, (Set.Ici c).indicator (fun t : ℝ => 1 / t ^ 2) t = 1 / c - 1 / X := by
  rw [indicator_integral hc hcX]
  have hX : 0 < X := lt_of_lt_of_le hc hcX
  have : ∀ t : ℝ, 1 / t ^ 2 = t ^ (-2 : ℤ) := fun t => by rw [zpow_neg, zpow_ofNat, one_div]
  simp_rw [this]
  rw [integral_zpow (Or.inr ⟨by norm_num, fun h0 => by
    rw [Set.uIcc_of_le hcX] at h0; linarith [h0.1]⟩)]
  norm_num
  field_simp
  ring

lemma sum_log_Icc (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, Real.log k = Real.log (n.factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast; ring

/-- Shorthand for the indicator pieces. -/
def ind (c : ℝ) (p : ℕ) (t : ℝ) : ℝ := (Set.Ici c).indicator (fun t : ℝ => 1 / t ^ p) t

lemma ind_eq (c : ℝ) (p : ℕ) (t : ℝ) :
    ind c p t = (Set.Ici c).indicator (fun _ => (1 : ℝ)) t * (1 / t ^ p) := by
  unfold ind; simp only [Set.indicator_apply]; split_ifs <;> simp

lemma ind_max (x y t : ℝ) : (Set.Ici x).indicator (fun _ => (1 : ℝ)) t *
    (Set.Ici y).indicator (fun _ => (1 : ℝ)) t = (Set.Ici (max x y)).indicator (fun _ => (1 : ℝ)) t := by
  simp only [Set.indicator_apply, Set.mem_Ici, max_le_iff]; split_ifs <;> simp_all

/-- The integrand on (0, X]: constant − single sums + double sum of indicators. -/
lemma F_pieces {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {t : ℝ} (ht0 : 0 < t)
    (htX : t ≤ (N : ℝ) * a * b) :
    F a b t = 1 / (a * b)
      - (1 / a) * ∑ k ∈ Finset.Icc 1 (N * a), ind ((k : ℝ) * b) 1 t
      - (1 / b) * ∑ j ∈ Finset.Icc 1 (N * b), ind ((j : ℝ) * a) 1 t
      + ∑ j ∈ Finset.Icc 1 (N * b), ∑ k ∈ Finset.Icc 1 (N * a), ind (max ((j : ℝ) * a) ((k : ℝ) * b)) 2 t := by
  have hcb := floor_eq_count (a := b) (M := N * a) hb ht0.le (by push_cast; linarith)
  have hca := floor_eq_count (a := a) (M := N * b) ha ht0.le (by push_cast; linarith)
  rw [F_decomp ha hb ht0, hca, hcb]
  simp_rw [ind_eq, ← ind_max, ← Finset.sum_mul]
  rw [Finset.sum_mul_sum]
  ring

lemma ind_integrable {c X : ℝ} (hc : 0 < c) (p : ℕ) : IntegrableOn (ind c p) (Set.Ioc 0 X) :=
  integrableOn_ind hc p

lemma mem_bounds {M a : ℕ} (ha : 1 ≤ a) {X : ℝ} (hX : (M : ℝ) * a ≤ X) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 M) : (0 : ℝ) < (k : ℝ) * a ∧ (k : ℝ) * a ≤ X := by
  rw [Finset.mem_Icc] at hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) ≤ M := by exact_mod_cast hk.2
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  exact ⟨by positivity, le_trans (mul_le_mul_of_nonneg_right h2 ha0.le) hX⟩

/-- **Parts A–C (integral form).** -/
theorem pair_budget_sums {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 1 ≤ N) :
    ∫ t in Set.Ioc 0 ((N : ℝ) * a * b), F a b t =
      (N : ℝ) * a * b * (1 / (a * b))
      - (1 / a) * ∑ k ∈ Finset.Icc 1 (N * a), (Real.log ((N : ℝ) * a * b) - Real.log ((k : ℝ) * b))
      - (1 / b) * ∑ j ∈ Finset.Icc 1 (N * b), (Real.log ((N : ℝ) * a * b) - Real.log ((j : ℝ) * a))
      + ∑ j ∈ Finset.Icc 1 (N * b), ∑ k ∈ Finset.Icc 1 (N * a),
          (1 / max ((j : ℝ) * a) ((k : ℝ) * b) - 1 / ((N : ℝ) * a * b)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set X : ℝ := (N : ℝ) * a * b with hX
  have hX0 : 0 < X := by positivity
  have hkX : ((N * a : ℕ) : ℝ) * b ≤ X := by push_cast; rw [hX]
  have hjX : ((N * b : ℕ) : ℝ) * a ≤ X := by push_cast; rw [hX]; ring_nf; rfl
  have hk := fun k (h : k ∈ Finset.Icc 1 (N * a)) => mem_bounds hb hkX h
  have hj := fun j (h : j ∈ Finset.Icc 1 (N * b)) => mem_bounds ha hjX h
  have I1 : IntegrableOn (fun t => ∑ k ∈ Finset.Icc 1 (N * a), ind ((k : ℝ) * b) 1 t) (Set.Ioc 0 X) :=
    integrable_finsetSum _ fun k h => ind_integrable (hk k h).1 1
  have I2 : IntegrableOn (fun t => ∑ j ∈ Finset.Icc 1 (N * b), ind ((j : ℝ) * a) 1 t) (Set.Ioc 0 X) :=
    integrable_finsetSum _ fun j h => ind_integrable (hj j h).1 1
  have I3 : IntegrableOn (fun t => ∑ j ∈ Finset.Icc 1 (N * b), ∑ k ∈ Finset.Icc 1 (N * a),
      ind (max ((j : ℝ) * a) ((k : ℝ) * b)) 2 t) (Set.Ioc 0 X) :=
    integrable_finsetSum _ fun j h => integrable_finsetSum _ fun k _ =>
      ind_integrable (lt_max_of_lt_left (hj j h).1) 2
  have IC : IntegrableOn (fun _ : ℝ => 1 / ((a : ℝ) * b)) (Set.Ioc 0 X) := integrableOn_const (by simp)
  rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => F_pieces ha hb ht.1 ht.2]
  have I1' : IntegrableOn (fun t => 1 / (a : ℝ) * ∑ k ∈ Finset.Icc 1 (N * a), ind ((k : ℝ) * b) 1 t)
    (Set.Ioc 0 X) := I1.const_mul _
  have I2' : IntegrableOn (fun t => 1 / (b : ℝ) * ∑ j ∈ Finset.Icc 1 (N * b), ind ((j : ℝ) * a) 1 t)
    (Set.Ioc 0 X) := I2.const_mul _
  have IB : IntegrableOn (fun t => 1 / ((a : ℝ) * b) -
      1 / (a : ℝ) * ∑ k ∈ Finset.Icc 1 (N * a), ind ((k : ℝ) * b) 1 t) (Set.Ioc 0 X) := IC.sub I1'
  have IA : IntegrableOn (fun t => 1 / ((a : ℝ) * b) -
      1 / (a : ℝ) * ∑ k ∈ Finset.Icc 1 (N * a), ind ((k : ℝ) * b) 1 t -
      1 / (b : ℝ) * ∑ j ∈ Finset.Icc 1 (N * b), ind ((j : ℝ) * a) 1 t) (Set.Ioc 0 X) := IB.sub I2'
  rw [integral_add IA I3, integral_sub IB I2', integral_sub IC I1',
    integral_const, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k h => ind_integrable (hk k h).1 1,
    integral_finsetSum _ fun j h => ind_integrable (hj j h).1 1,
    integral_finsetSum _ fun j h => integrable_finsetSum _ fun k _ =>
      ind_integrable (lt_max_of_lt_left (hj j h).1) 2]
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, smul_eq_mul]
  rw [max_eq_left hX0.le]
  congr 1
  · congr 1
    · congr 2
      exact Finset.sum_congr rfl fun k h => ind_inv (hk k h).1 (hk k h).2
    · congr 1
      exact Finset.sum_congr rfl fun j h => ind_inv (hj j h).1 (hj j h).2
  · refine Finset.sum_congr rfl fun j h => ?_
    rw [integral_finsetSum _ fun k _ => ind_integrable (lt_max_of_lt_left (hj j h).1) 2]
    exact Finset.sum_congr rfl fun k h' =>
      ind_inv_sq (lt_max_of_lt_left (hj j h).1) (max_le (hj j h).2 (hk k h').2)

#print axioms pair_budget_sums

end
end N.Vasyunin
