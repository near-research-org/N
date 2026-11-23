import Mathlib

/-! **117, Vasyunin milestone 2, part D: the lattice sum through the gear fractions.**
For coprime a, b:  Σ_{j≤Nb, k≤Na} 1/max(ja, kb)
                 = 2N − (1/a)Σ_{j≤Nb} {ja/b}/j − (1/b)Σ_{k≤Na} {kb/a}/k − H_N/(ab). -/

namespace N.Vasyunin

open Finset

noncomputable section

lemma count_le {b M : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M * b) :
    ((Icc 1 M).filter (fun k : ℕ => (k : ℝ) * b ≤ y)).card = ⌊y / b⌋₊ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hle : ⌊y / b⌋₊ ≤ M := Nat.floor_le_of_le (by rw [div_le_iff₀ hb0]; exact hyM)
  have : (Icc 1 M).filter (fun k : ℕ => (k : ℝ) * b ≤ y) = Icc 1 ⌊y / b⌋₊ := by
    ext k; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, Nat.le_floor (by rw [le_div_iff₀ hb0]; exact h2)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans hle⟩, ?_⟩
      have := (Nat.le_floor_iff (div_nonneg hy0 hb0.le)).mp h2
      rwa [le_div_iff₀ hb0] at this
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

lemma count_eq {a b M : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) {j : ℕ} (hj : j * a ≤ M * b) :
    ((Icc 1 M).filter (fun k : ℕ => (k : ℝ) * b = (j : ℝ) * a)).card =
      if b ∣ j ∧ 1 ≤ j then 1 else 0 := by
  have hset : (Icc 1 M).filter (fun k : ℕ => (k : ℝ) * b = (j : ℝ) * a) =
      (Icc 1 M).filter (fun k : ℕ => k * b = j * a) := by
    ext k; simp only [mem_filter]; norm_cast
  rw [hset]
  split_ifs with h
  · obtain ⟨⟨m, rfl⟩, hj1⟩ := h
    have hm : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with h0 | h0 <;> [simp [h0] at hj1; exact h0]
    rw [card_eq_one]
    refine ⟨m * a, ?_⟩
    ext k; simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨_, hk⟩
      have : k * b = (m * a) * b := by rw [hk]; ring
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, by ring⟩
      · calc 1 = 1 * 1 := rfl
          _ ≤ m * a := Nat.mul_le_mul hm ha
      · have h1 : (m * a) * b ≤ M * b := by
          calc (m * a) * b = b * m * a := by ring
            _ ≤ M * b := hj
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro k hk hkj
    apply h
    have hdvd : b ∣ j * a := ⟨k, by rw [← hkj]; ring⟩
    refine ⟨(Nat.Coprime.dvd_of_dvd_mul_right hab.symm hdvd), ?_⟩
    rw [mem_Icc] at hk
    by_contra h0
    push Not at h0
    have : j = 0 := by omega
    subst this
    simp at hkj
    omega

lemma natFloor_eq_sub_fract {y : ℝ} (hy : 0 ≤ y) : ((⌊y⌋₊ : ℕ) : ℝ) = y - Int.fract y := by
  rw [Int.fract, sub_sub_cancel, ← Int.natCast_floor_eq_floor hy]; rfl

lemma sum_ite_const {s : Finset ℕ} (p : ℕ → Prop) [DecidablePred p] (c : ℝ) :
    ∑ x ∈ s, (if p x then c else 0) = (s.filter p).card * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The first half: Σ_j Σ_k [kb ≤ ja]/(ja) = N − (1/a)Σ_j {ja/b}/j. -/
lemma half_le {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 (N * b), ∑ k ∈ Icc 1 (N * a),
        (if (k : ℝ) * b ≤ (j : ℝ) * a then 1 / ((j : ℝ) * a) else 0) =
      N - (1 / a) * ∑ j ∈ Icc 1 (N * b), Int.fract ((j : ℝ) * a / b) / j := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hterm : ∀ j ∈ Icc 1 (N * b), ∑ k ∈ Icc 1 (N * a),
      (if (k : ℝ) * b ≤ (j : ℝ) * a then 1 / ((j : ℝ) * a) else 0) =
      1 / b - (1 / a) * (Int.fract ((j : ℝ) * a / b) / j) := by
    intro j hj
    rw [mem_Icc] at hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj.1
    have hjN : (j : ℝ) ≤ N * b := by exact_mod_cast hj.2
    rw [sum_ite_const, count_le hb (by positivity) (by push_cast; nlinarith),
      natFloor_eq_sub_fract (by positivity)]
    field_simp
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← mul_sum]
  push_cast
  field_simp

lemma harmonic_dvd {a N : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Icc 1 (N * a), (if a ∣ k ∧ 1 ≤ k then 1 / (k : ℝ) else 0) = (harmonic N : ℝ) / a := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  rw [← sum_filter]
  have hset : (Icc 1 (N * a)).filter (fun k => a ∣ k ∧ 1 ≤ k) = (Icc 1 N).image (fun m => a * m) := by
    ext k; simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩, _⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h0 | h0 <;> [simp [h0] at h1; exact h0]
      · rw [mul_comm] at h2; exact Nat.le_of_mul_le_mul_right h2 (by omega)
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_le_mul ha h1 |>.trans' (by simp), by rw [mul_comm]; exact Nat.mul_le_mul_right a h2⟩,
        ⟨m, rfl⟩, Nat.mul_le_mul ha h1 |>.trans' (by simp)⟩
  rw [hset, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h), harmonic_eq_sum_Icc]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun m _ => ?_
  field_simp

/-- The second half: Σ_k Σ_j [ja < kb]/(kb) = N − (1/b)Σ_k {kb/a}/k − H_N/(ab). -/
lemma half_lt {a b N : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ k ∈ Icc 1 (N * a), ∑ j ∈ Icc 1 (N * b),
        (if (j : ℝ) * a < (k : ℝ) * b then 1 / ((k : ℝ) * b) else 0) =
      N - (1 / b) * ∑ k ∈ Icc 1 (N * a), Int.fract ((k : ℝ) * b / a) / k - (harmonic N : ℝ) / (a * b) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hsplit : ∀ x y c : ℝ, (if x < y then c else 0) = (if x ≤ y then c else 0) - (if x = y then c else 0) := by
    intro x y c
    by_cases h1 : x < y
    · simp [h1, h1.le, h1.ne]
    · by_cases h2 : x = y
      · simp [h1, h2]
      · have h3 : ¬ x ≤ y := fun h => h1 (lt_of_le_of_ne h h2)
        simp [h1, h2, h3]
  have hterm : ∀ k ∈ Icc 1 (N * a), ∑ j ∈ Icc 1 (N * b),
      (if (j : ℝ) * a < (k : ℝ) * b then 1 / ((k : ℝ) * b) else 0) =
      1 / a - (1 / b) * (Int.fract ((k : ℝ) * b / a) / k) -
        (1 / b) * (if a ∣ k ∧ 1 ≤ k then 1 / (k : ℝ) else 0) := by
    intro k hk
    rw [mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hkN : (k : ℝ) ≤ N * a := by exact_mod_cast hk.2
    have hkb : k * b ≤ (N * b) * a := by
      calc k * b ≤ (N * a) * b := Nat.mul_le_mul_right b hk.2
        _ = (N * b) * a := by ring
    simp_rw [hsplit]
    rw [sum_sub_distrib, sum_ite_const, sum_ite_const, count_le ha (by positivity) (by push_cast; nlinarith),
      count_eq hab.symm hb ha hkb, natFloor_eq_sub_fract (by positivity)]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← mul_sum, ← mul_sum, harmonic_dvd ha]
  push_cast
  field_simp

/-- **Part D: the lattice sum through the gear fractions.** -/
theorem lattice_sum {a b N : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 (N * b), ∑ k ∈ Icc 1 (N * a), 1 / max ((j : ℝ) * a) ((k : ℝ) * b) =
      2 * N - (1 / a) * ∑ j ∈ Icc 1 (N * b), Int.fract ((j : ℝ) * a / b) / j
        - (1 / b) * ∑ k ∈ Icc 1 (N * a), Int.fract ((k : ℝ) * b / a) / k - (harmonic N : ℝ) / (a * b) := by
  have hpt : ∀ x y : ℝ, 1 / max x y = (if y ≤ x then 1 / x else 0) + (if x < y then 1 / y else 0) := by
    intro x y
    by_cases h : y ≤ x
    · rw [max_eq_left h, if_pos h, if_neg (not_lt.mpr h), add_zero]
    · push Not at h; rw [max_eq_right h.le, if_neg (not_le.mpr h), if_pos h, zero_add]
  simp_rw [hpt, sum_add_distrib]
  rw [half_le ha hb, sum_comm, half_lt hab ha hb]
  ring

#print axioms lattice_sum

end
end N.Vasyunin
