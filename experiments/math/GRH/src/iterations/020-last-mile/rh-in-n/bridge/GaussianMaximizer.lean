import WeilZeroSideProved
import Mathlib.Data.Set.Finite.Lemmas

/-!
An off-line zeta zero gives a positive, attained, isolated maximum of the
Gaussian growth exponent. Only strip bounds and local finiteness of actual
zeta zeros are used. No positivity assertion or RH assumption is made.
-/

namespace GaussianMaximizer

open Complex Kadiri

noncomputable section

def score (c : ℝ) (ρ : NontrivialZeros) : ℝ :=
  (1 / 2 - (ρ : ℂ).re) ^ 2 - ((ρ : ℂ).im - c) ^ 2

def window (c : ℝ) : Set NontrivialZeros :=
  {ρ | |c - (ρ : ℂ).im| < 1}

def positiveScores (c : ℝ) : Set NontrivialZeros :=
  {ρ | 0 < score c ρ}

theorem window_finite (c : ℝ) : (window c).Finite := by
  simpa [window] using nontrivialZeros_shifted_abs_im_lt_one_finite ((c : ℂ) * I)

/-- The strict critical-strip bounds make the transverse square less than 1/4. -/
theorem transverse_sq_lt_quarter (ρ : NontrivialZeros) :
    (1 / 2 - (ρ : ℂ).re) ^ 2 < (1 / 4 : ℝ) := by
  have h := mul_pos ρ.property.1.1 (sub_pos.mpr ρ.property.1.2)
  nlinarith

/-- Outside the fixed height window the Gaussian exponent is strictly negative. -/
theorem score_neg_outside (c : ℝ) (ρ : NontrivialZeros) (hρ : ρ ∉ window c) :
    score c ρ < 0 := by
  have hd : 1 ≤ |c - (ρ : ℂ).im| := le_of_not_gt hρ
  have hsq : 1 ≤ ((ρ : ℂ).im - c) ^ 2 := by
    have hab := sq_abs (c - (ρ : ℂ).im)
    nlinarith [sq_nonneg (|c - (ρ : ℂ).im| - 1)]
  have ht := transverse_sq_lt_quarter ρ
  unfold score
  linarith

theorem positiveScores_finite (c : ℝ) : (positiveScores c).Finite := by
  apply (window_finite c).subset
  intro ρ hρ
  by_contra hn
  exact (not_lt_of_ge (le_of_lt (score_neg_outside c ρ hn))) hρ

theorem score_pos_at_off_line (ρ : NontrivialZeros) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    0 < score (ρ : ℂ).im ρ := by
  have hn : (1 / 2 : ℝ) - (ρ : ℂ).re ≠ 0 := sub_ne_zero.mpr (Ne.symm hoff)
  simpa [score] using sq_pos_of_ne_zero hn

/-- Any positive attained value forces a global positive maximum. -/
theorem exists_positive_maximum {c : ℝ} (ρ : NontrivialZeros) (hρ : 0 < score c ρ) :
    ∃ peak : NontrivialZeros, 0 < score c peak ∧ ∀ σ, score c σ ≤ score c peak := by
  obtain ⟨peak, hp, hmax⟩ := Set.exists_max_image (positiveScores c) (score c)
    (positiveScores_finite c) ⟨ρ, hρ⟩
  refine ⟨peak, hp, fun σ => ?_⟩
  by_cases hσ : 0 < score c σ
  · exact hmax σ hσ
  · exact (le_of_not_gt hσ).trans hp.le

theorem maximizers_finite {c : ℝ} (peak : NontrivialZeros) (hp : 0 < score c peak) :
    ({σ : NontrivialZeros | score c σ = score c peak} : Set NontrivialZeros).Finite := by
  apply (positiveScores_finite c).subset
  intro σ hσ
  change 0 < score c σ
  rwa [hσ]

/-- A positive global maximum is separated uniformly from every other score.
The nonpositive infinite tail is handled by zero; positive competitors form a finite set. -/
theorem maximum_gap {c : ℝ} (peak : NontrivialZeros) (hp : 0 < score c peak)
    (hmax : ∀ σ, score c σ ≤ score c peak) :
    ∃ η : ℝ, 0 < η ∧ ∀ σ : NontrivialZeros,
      score c σ ≠ score c peak → score c σ ≤ score c peak - η := by
  let competitors : Set NontrivialZeros :=
    {σ | 0 < score c σ ∧ score c σ ≠ score c peak}
  have hcfin : competitors.Finite := (positiveScores_finite c).subset (fun _ h => h.1)
  rcases competitors.eq_empty_or_nonempty with hempty | hnonempty
  · refine ⟨score c peak, hp, fun σ hσ => ?_⟩
    have hn : ¬ 0 < score c σ := by
      intro hpos
      have hm : σ ∈ competitors := ⟨hpos, hσ⟩
      rw [hempty] at hm
      exact Set.notMem_empty σ hm
    simpa using le_of_not_gt hn
  · obtain ⟨second, hs, hsecond⟩ :=
      Set.exists_max_image competitors (score c) hcfin hnonempty
    have hlt : score c second < score c peak := lt_of_le_of_ne (hmax second) hs.2
    refine ⟨score c peak - score c second, sub_pos.mpr hlt, fun σ hσ => ?_⟩
    have hb : score c σ ≤ score c second := by
      by_cases hpos : 0 < score c σ
      · exact hsecond σ ⟨hpos, hσ⟩
      · exact (le_of_not_gt hpos).trans hs.1.le
    linarith

/-- Choose the center to be the ordinate of the supplied off-line zero.
The maximum is positive, attained, has finitely many maximizers, and has a positive gap. -/
theorem off_line_has_gapped_maximum (ρ : NontrivialZeros)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ peak : NontrivialZeros,
      0 < score (ρ : ℂ).im peak ∧
      (∀ σ, score (ρ : ℂ).im σ ≤ score (ρ : ℂ).im peak) ∧
      ({σ : NontrivialZeros | score (ρ : ℂ).im σ = score (ρ : ℂ).im peak} :
        Set NontrivialZeros).Finite ∧
      ∃ η : ℝ, 0 < η ∧ ∀ σ : NontrivialZeros,
        score (ρ : ℂ).im σ ≠ score (ρ : ℂ).im peak →
          score (ρ : ℂ).im σ ≤ score (ρ : ℂ).im peak - η := by
  obtain ⟨peak, hp, hmax⟩ := exists_positive_maximum ρ (score_pos_at_off_line ρ hoff)
  exact ⟨peak, hp, hmax, maximizers_finite peak hp, maximum_gap peak hp hmax⟩

#print axioms window_finite
#print axioms score_neg_outside
#print axioms positiveScores_finite
#print axioms exists_positive_maximum
#print axioms maximizers_finite
#print axioms maximum_gap
#print axioms off_line_has_gapped_maximum

end
end GaussianMaximizer
