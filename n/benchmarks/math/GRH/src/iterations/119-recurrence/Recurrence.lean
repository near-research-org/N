import Rouche
import RHStrip
import PrimeNumberTheoremAnd.IEANTN.KadiriZeroCounting

/-! **119: the universe returning near itself implies RH (Bagchi's direction).**

* `StrongRecurrence`: on every closed disk in the strip ½ < Re s < 1, ζ(s + iτ) is ε-close to ζ(s)
  for a positive proportion of shifts τ ∈ [0, T].
* `Carlson`: for each σ > ½ the zeros with Re ≥ σ and |Im| ≤ T number o(T) (Carlson 1920,
  a named hypothesis here).

`RH_of_recurrence : StrongRecurrence → Carlson → RiemannHypothesis`. An off-line zero would be
copied (Rouché) to a positive proportion of heights, giving ≫ T zeros right of the line. -/

namespace N.Recurrence

open Complex Metric Filter Topology MeasureTheory

noncomputable section

def StrongRecurrence : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1} →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ENNReal.ofReal (δ * T) ≤
      volume {τ : ℝ | τ ∈ Set.Icc 0 T ∧ ∀ s ∈ closedBall c r, ‖riemannZeta (s + τ * I) - riemannZeta s‖ < ε}

def zeroBox (σ T : ℝ) : Set ℂ := {z : ℂ | riemannZeta z = 0 ∧ σ ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ T}

def Carlson : Prop :=
  ∀ σ > (1 / 2 : ℝ), ∀ ε > 0, ∀ᶠ T in atTop, (zeroBox σ T).Finite ∧ ((zeroBox σ T).ncard : ℝ) ≤ ε * T

lemma zeta_diffOn {c : ℂ} {r : ℝ} (h : ∀ s ∈ closedBall c r, s.re < 1) (τ : ℝ) :
    DifferentiableOn ℂ (fun s => riemannZeta (s + τ * I)) (closedBall c r) := by
  intro s hs
  refine (differentiableAt_riemannZeta ?_).comp s ((differentiableAt_id.add_const _)) |>.differentiableWithinAt
  intro h1
  have := congrArg Complex.re h1
  simp at this
  linarith [h s hs]

theorem no_zero_right (hR : StrongRecurrence) (hC : Carlson) {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : False := by
  set σ₀ := (1 / 2 + ρ.re) / 2
  -- isolation of the zero
  have hiso := Kadiri.riemannZeta_eventually_ne_zero_punctured_nontrivialZero
    ⟨ρ, ⟨⟨by linarith, h1⟩, Set.mem_univ _, hz⟩⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  set r := min (r₀ / 2) (min ((ρ.re - σ₀) / 2) ((1 - ρ.re) / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by simp only [σ₀]; linarith) (by linarith))
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrσ : r ≤ (ρ.re - σ₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr1 : r ≤ (1 - ρ.re) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdisk : ∀ s ∈ closedBall ρ r, σ₀ < s.re ∧ s.re < 1 := by
    intro s hs
    have h := abs_re_le_norm (s - ρ)
    rw [mem_closedBall, dist_eq_norm] at hs
    simp only [sub_re] at h
    have := abs_le.mp (h.trans hs)
    constructor <;> linarith
  have hsub : closedBall ρ r ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1} := fun s hs =>
    ⟨by have := (hdisk s hs).1; simp only [σ₀] at this; linarith, (hdisk s hs).2⟩
  -- the minimum of |ζ| on the circle
  have hne : ∀ s ∈ sphere ρ r, riemannZeta s ≠ 0 := by
    intro s hs
    have hd : dist s ρ = r := hs
    exact hball (by rw [hd]; exact hrr₀) (by intro e; rw [e, dist_self] at hd; linarith)
  have hcont : ContinuousOn (fun s => ‖riemannZeta s‖) (sphere ρ r) := by
    refine (ContinuousOn.norm ?_)
    have := (zeta_diffOn (c := ρ) (r := r) (fun s hs => (hdisk s hs).2) 0).continuousOn.mono sphere_subset_closedBall
    simpa using this
  obtain ⟨s₁, hs₁, hmin⟩ := (isCompact_sphere ρ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hcont
  set m := ‖riemannZeta s₁‖
  have hm : 0 < m := norm_pos_iff.mpr (hne s₁ hs₁)
  -- recurrence: a positive proportion of good shifts
  obtain ⟨δ, hδ, hgood⟩ := hR ρ r hr hsub m hm
  set R := |ρ.im| + r
  set ε' := δ / (4 * r)
  have hε' : 0 < ε' := by positivity
  have hcarl := (hC σ₀ (by simp only [σ₀]; linarith) ε' hε').filter_mono le_rfl
  have hcarl' : ∀ᶠ T in atTop, (zeroBox σ₀ (T + R)).Finite ∧ ((zeroBox σ₀ (T + R)).ncard : ℝ) ≤ ε' * (T + R) :=
    (tendsto_atTop_add_const_right atTop R tendsto_id).eventually hcarl
  obtain ⟨T, hTgood, hTcarl, hTR⟩ := (hgood.and (hcarl'.and (eventually_gt_atTop R))).exists
  obtain ⟨hfin, hcount⟩ := hTcarl
  -- each good shift lies within r of the height of a zero in the box
  set Z := hfin.toFinset
  have hcover : {τ : ℝ | τ ∈ Set.Icc 0 T ∧ ∀ s ∈ closedBall ρ r,
      ‖riemannZeta (s + τ * I) - riemannZeta s‖ < m} ⊆
      ⋃ z ∈ Z, Set.Icc (z.im - ρ.im - r) (z.im - ρ.im + r) := by
    rintro τ ⟨hτ, hτgood⟩
    obtain ⟨s, hs, hzero⟩ := rouche_light hr (zeta_diffOn (fun s hs => (hdisk s hs).2) τ)
      (by simpa using zeta_diffOn (c := ρ) (r := r) (fun s hs => (hdisk s hs).2) 0)
      (fun s hs => lt_of_lt_of_le (hτgood s (sphere_subset_closedBall hs)) (hmin hs))
      (mem_ball_self hr) hz
    have him := abs_im_le_norm (s - ρ)
    rw [mem_closedBall, dist_eq_norm] at hs
    simp only [sub_im] at him
    have hsim := abs_le.mp (him.trans hs)
    refine Set.mem_iUnion₂.mpr ⟨s + τ * I, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      refine ⟨hzero, ?_, ?_, ?_⟩
      · simp; exact (hdisk s (by rw [mem_closedBall, dist_eq_norm]; exact hs)).1.le
      · simp; exact (hdisk s (by rw [mem_closedBall, dist_eq_norm]; exact hs)).2
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
        have ha := le_abs_self ρ.im
        have hb := neg_abs_le ρ.im
        rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
      constructor <;> linarith
  have hvol := (measure_mono (μ := (volume : Measure ℝ)) hcover).trans
    (measure_biUnion_finset_le (μ := (volume : Measure ℝ)) Z fun z => Set.Icc (z.im - ρ.im - r) (z.im - ρ.im + r))
  simp only [Real.volume_Icc] at hvol
  rw [Finset.sum_congr rfl (fun z _ => show ENNReal.ofReal (z.im - ρ.im + r - (z.im - ρ.im - r)) =
    ENNReal.ofReal (2 * r) by ring_nf), Finset.sum_const, nsmul_eq_mul] at hvol
  have hlow := hTgood.trans hvol
  rw [show ((Z.card : ENNReal)) * ENNReal.ofReal (2 * r) = ENNReal.ofReal (Z.card * (2 * r)) by
    rw [ENNReal.ofReal_mul (by positivity)]; simp] at hlow
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlow
  have hcard : (Z.card : ℝ) = (zeroBox σ₀ (T + R)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hcard] at hlow
  have : δ * T ≤ ε' * (T + R) * (2 * r) := hlow.trans (mul_le_mul_of_nonneg_right hcount (by positivity))
  have he : ε' * (T + R) * (2 * r) = δ * (T + R) / 2 := by simp only [ε']; field_simp; ring
  rw [he] at this
  nlinarith

/-- **Returning near itself implies RH** (given Carlson's density bound). -/
theorem RH_of_recurrence (hR : StrongRecurrence) (hC : Carlson) : RiemannHypothesis := by
  apply RHSerialization.riemannHypothesis_iff_strip.mpr
  intro z h0 h1 hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz0 : z ≠ 0 := by intro e; rw [e] at h0; simp at h0
    have hΛ : completedRiemannZeta z = 0 := by
      have hd := riemannZeta_def_of_ne_zero hz0
      rw [hz, eq_comm, div_eq_zero_iff] at hd
      rcases hd with h | h
      · exact h
      · exact absurd h (Gammaℝ_ne_zero_of_re_pos h0)
    have h1z : (1 - z) ≠ 0 := by intro e; have := congrArg Complex.re e; simp at this; linarith
    have hz' : riemannZeta (1 - z) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1z, completedRiemannZeta_one_sub, hΛ, zero_div]
    exact no_zero_right hR hC (by simp; linarith) (by simp; linarith) hz'
  · exact no_zero_right hR hC hgt h1 hz

#print axioms RH_of_recurrence

end
end N.Recurrence
