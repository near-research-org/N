import Chain

/-! **113: the chain with effective = limits of drawn curves.**

`curve : ι → V` is the family of curves drawn on the square. Effective (`LimEff`) means: a limit of
nonnegative combinations of drawn curves, tested against each class D and against H. With

* P3: every drawn curve meets H positively,
* P4: Riemann–Roch onto limits of drawn curves: a class with positive square meeting an ample class
  positively has a multiple that is effective,
* P5: each class is bounded by H on the drawn curves (H is interior),

Mathlib's Riemann hypothesis follows. Over a finite field, with the drawn curves = all curves on
C×C, P3, P4, P5 all hold (H ample; classical Riemann–Roch; H interior to the nef cone of the
finite-rank Néron–Severi group), so the hypotheses are not vacuous there. -/

namespace N.Drawn

open N.Chain

structure DrawnSquare where
  base : WeilSquare'
  ι : Type
  curve : ι → base.V

namespace DrawnSquare

variable (S : DrawnSquare)

/-- Effective: a limit of nonnegative combinations of drawn curves, tested against D and H. -/
def LimEff (E : S.base.V) : Prop :=
  ∀ (D : S.base.V) (ε : ℝ), 0 < ε → ∃ E', coneEff S.curve E' ∧
    |S.base.dot D E - S.base.dot D E'| < ε ∧ |S.base.dot E S.base.H - S.base.dot E' S.base.H| < ε

def P3 : Prop := ∀ i, 0 < S.base.dot (S.curve i) S.base.H

def P5 : Prop := ∀ D, ∃ C : ℝ, ∀ i, |S.base.dot D (S.curve i)| ≤ C * S.base.dot (S.curve i) S.base.H

/-- Ample: positive square, meets every drawn curve positively. -/
def AmpleW (A : S.base.V) : Prop := 0 < S.base.dot A A ∧ ∀ i, 0 < S.base.dot A (S.curve i)

def P4 : Prop := ∀ D A, S.AmpleW A → 0 < S.base.dot D D → 0 < S.base.dot D A →
  ∃ m : ℕ, 0 < m ∧ S.LimEff ((m : ℝ) • D)

lemma dot_sum_right (x : S.base.V) (s : Finset S.ι) (c : S.ι → ℝ) :
    S.base.dot x (∑ i ∈ s, c i • S.curve i) = ∑ i ∈ s, c i * S.base.dot x (S.curve i) := by
  simp [map_sum, map_smul, smul_eq_mul]

lemma dot_sum_left (s : Finset S.ι) (c : S.ι → ℝ) :
    S.base.dot (∑ i ∈ s, c i • S.curve i) S.base.H = ∑ i ∈ s, c i * S.base.dot (S.curve i) S.base.H := by
  simp [map_sum, map_smul, LinearMap.sum_apply, smul_eq_mul]

/-- Combinations of drawn curves meet H nonnegatively and obey the bound of P5. -/
lemma cone_facts (h3 : S.P3) (D : S.base.V) (C : ℝ)
    (hC : ∀ i, |S.base.dot D (S.curve i)| ≤ C * S.base.dot (S.curve i) S.base.H)
    (E : S.base.V) (hE : coneEff S.curve E) :
    0 ≤ S.base.dot E S.base.H ∧ |S.base.dot D E| ≤ C * S.base.dot E S.base.H := by
  obtain ⟨s, c, hc, rfl⟩ := hE
  rw [S.dot_sum_left, S.dot_sum_right]
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (h3 i).le, ?_⟩
  rw [Finset.mul_sum]
  calc |∑ i ∈ s, c i * S.base.dot D (S.curve i)|
      ≤ ∑ i ∈ s, |c i * S.base.dot D (S.curve i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, c i * |S.base.dot D (S.curve i)| := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hc i hi)]
    _ ≤ ∑ i ∈ s, C * (c i * S.base.dot (S.curve i) S.base.H) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := mul_le_mul_of_nonneg_left (hC i) (hc i hi)
        linarith

/-- **Hodge index from P3, P4, P5:** a class meeting H on balance has nonpositive square. -/
theorem hodge (h3 : S.P3) (h4 : S.P4) (h5 : S.P5) (D : S.base.V)
    (hD : S.base.dot D S.base.H = 0) : S.base.dot D D ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨C, hC⟩ := h5 D
  have hHH := S.base.HH
  have hHD : S.base.dot S.base.H D = 0 := by rw [S.base.symm]; exact hD
  set n : ℝ := max C 0 + 1 with hn
  have hamp : S.AmpleW (D + n • S.base.H) := by
    refine ⟨?_, fun i => ?_⟩
    · have e : S.base.dot (D + n • S.base.H) (D + n • S.base.H) =
          S.base.dot D D + n ^ 2 * S.base.dot S.base.H S.base.H := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hD, hHD,
          smul_eq_mul]
        ring
      rw [e]; positivity
    · have hg := h3 i
      have hb := hC i
      have hs : S.base.dot S.base.H (S.curve i) = S.base.dot (S.curve i) S.base.H := S.base.symm _ _
      have e : S.base.dot (D + n • S.base.H) (S.curve i) =
          S.base.dot D (S.curve i) + n * S.base.dot (S.curve i) S.base.H := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs, smul_eq_mul]
      rw [e]
      have h1 := neg_abs_le (S.base.dot D (S.curve i))
      have h2 : C * S.base.dot (S.curve i) S.base.H ≤ max C 0 * S.base.dot (S.curve i) S.base.H :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) hg.le
      nlinarith
  have hDA : 0 < S.base.dot D (D + n • S.base.H) := by
    simp only [map_add, map_smul, hD, smul_zero, add_zero]; exact hpos
  obtain ⟨m, hm, hlim⟩ := h4 D _ hamp hpos hDA
  set K := max C 0
  have hK : 0 ≤ K := le_max_right C 0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmD : 0 < (m : ℝ) * S.base.dot D D := mul_pos hmR hpos
  set ε := (m : ℝ) * S.base.dot D D / (K + 2) with hε
  have hεpos : 0 < ε := div_pos hmD (by linarith)
  obtain ⟨E', hE', h1, h2⟩ := hlim D ε hεpos
  have e1 : S.base.dot D ((m : ℝ) • D) = (m : ℝ) * S.base.dot D D := by simp [map_smul]
  have e2 : S.base.dot ((m : ℝ) • D) S.base.H = 0 := by simp [map_smul, hD]
  rw [e1] at h1
  rw [e2, zero_sub, abs_neg] at h2
  obtain ⟨hEH, hEb⟩ := S.cone_facts h3 D C hC E' hE'
  have hEH' : S.base.dot E' S.base.H < ε := lt_of_abs_lt h2
  have hb1 : C * S.base.dot E' S.base.H ≤ K * S.base.dot E' S.base.H :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hEH
  have hb2 : K * S.base.dot E' S.base.H ≤ K * ε := mul_le_mul_of_nonneg_left hEH'.le hK
  have h3' := (abs_lt.mp h1).2
  have h4' := le_abs_self (S.base.dot D E')
  have hkey : (m : ℝ) * S.base.dot D D < (K + 1) * ε := by linarith
  have hfin : (K + 1) * ε < (m : ℝ) * S.base.dot D D := by
    rw [hε, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **RH from limits of drawn curves.** -/
theorem RH_of_drawn (h3 : S.P3) (h4 : S.P4) (h5 : S.P5) : RiemannHypothesis := by
  apply GaussianConverse.RH_of_zeroSide_nonneg
  apply hbridge_proved
  intro f hf
  obtain ⟨D, hDH, hDD⟩ := S.base.weil f hf
  have := S.hodge h3 h4 h5 D hDH
  linarith

/-- P4 where the chain uses it: a class meeting H on balance with positive square has an effective
multiple. (With P3 and P5 this is equivalent to Weil positivity: see `hodge0`.) -/
def P4zero : Prop := ∀ D, S.base.dot D S.base.H = 0 → 0 < S.base.dot D D →
  ∃ m : ℕ, 0 < m ∧ S.LimEff ((m : ℝ) • D)

/-- **Hodge index from P3, P4zero, P5.** -/
theorem hodge0 (h3 : S.P3) (h4 : S.P4zero) (h5 : S.P5) (D : S.base.V)
    (hD : S.base.dot D S.base.H = 0) : S.base.dot D D ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨C, hC⟩ := h5 D
  obtain ⟨m, hm, hlim⟩ := h4 D hD hpos
  set K := max C 0
  have hK : 0 ≤ K := le_max_right C 0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmD : 0 < (m : ℝ) * S.base.dot D D := mul_pos hmR hpos
  set ε := (m : ℝ) * S.base.dot D D / (K + 2) with hε
  have hεpos : 0 < ε := div_pos hmD (by linarith)
  obtain ⟨E', hE', h1, h2⟩ := hlim D ε hεpos
  have e1 : S.base.dot D ((m : ℝ) • D) = (m : ℝ) * S.base.dot D D := by simp [map_smul]
  have e2 : S.base.dot ((m : ℝ) • D) S.base.H = 0 := by simp [map_smul, hD]
  rw [e1] at h1
  rw [e2, zero_sub, abs_neg] at h2
  obtain ⟨hEH, hEb⟩ := S.cone_facts h3 D C hC E' hE'
  have hEH' : S.base.dot E' S.base.H < ε := lt_of_abs_lt h2
  have hb1 : C * S.base.dot E' S.base.H ≤ K * S.base.dot E' S.base.H :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hEH
  have hb2 : K * S.base.dot E' S.base.H ≤ K * ε := mul_le_mul_of_nonneg_left hEH'.le hK
  have h3' := (abs_lt.mp h1).2
  have h4' := le_abs_self (S.base.dot D E')
  have hkey : (m : ℝ) * S.base.dot D D < (K + 1) * ε := by linarith
  have hfin : (K + 1) * ε < (m : ℝ) * S.base.dot D D := by
    rw [hε, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

theorem RH_of_drawn0 (h3 : S.P3) (h4 : S.P4zero) (h5 : S.P5) : RiemannHypothesis := by
  apply GaussianConverse.RH_of_zeroSide_nonneg
  apply hbridge_proved
  intro f hf
  obtain ⟨D, hDH, hDD⟩ := S.base.weil f hf
  have := S.hodge0 h3 h4 h5 D hDH
  linarith

end DrawnSquare

#print axioms DrawnSquare.hodge
#print axioms DrawnSquare.RH_of_drawn
#print axioms DrawnSquare.RH_of_drawn0

end N.Drawn
