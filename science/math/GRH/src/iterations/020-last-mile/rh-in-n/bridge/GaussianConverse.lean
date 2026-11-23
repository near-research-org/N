import GaussianMaximizer
import PhaseRecurrence
import RHStrip
import Mathlib.Analysis.Normed.Group.Tannery

/-! Gaussian positivity is equivalent to Mathlib's Riemann hypothesis.
An off-line zero creates a positive maximum growth exponent. Compact-group
recurrence aligns the finitely many maximizing phases at unbounded times.
Tannery's theorem controls all remaining zeros using the summable width-one
Gaussian. The normalized zero sum then has a strictly negative limit.
This establishes an equivalence; it does not prove its positivity premise. -/

namespace GaussianConverse
open Complex Kadiri Filter GaussianMaximizer WeilZetaProved
open scoped Topology
noncomputable section

def square (c : ℝ) (ρ : NontrivialZeros) : ℂ := (freq ρ.val - c) ^ 2

def phase (c : ℝ) (ρ : NontrivialZeros) : ℝ := -(square c ρ).im

lemma square_re (c : ℝ) (ρ : NontrivialZeros) : (square c ρ).re = -score c ρ := by
  simp [square, pow_two, Complex.mul_re, freq_re, freq_im, score]

/-- Remove the common positive growth factor x exp(x M), with x = a². -/
def normalized (c M x : ℝ) (ρ : NontrivialZeros) : ℂ :=
  square c ρ * exp (-(x : ℂ) * (square c ρ + M)) * (riemannZeta.order ρ.val : ℂ)

lemma normalized_norm (c M x : ℝ) (ρ : NontrivialZeros) :
    ‖normalized c M x ρ‖ = ‖square c ρ‖ * Real.exp (x * (score c ρ - M)) *
      |(riemannZeta.order ρ.val : ℝ)| := by
  rw [normalized, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_intCast]
  congr 2
  congr 1
  simp [Complex.mul_re, square_re]
  ring

lemma unit_probe_norm (c : ℝ) (ρ : NontrivialZeros) :
    ‖probe (freq ρ.val - c) * (riemannZeta.order ρ.val : ℂ)‖ =
      ‖square c ρ‖ * Real.exp (score c ρ) * |(riemannZeta.order ρ.val : ℝ)| := by
  change ‖square c ρ * exp (-square c ρ) * (riemannZeta.order ρ.val : ℂ)‖ = _
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_intCast]
  simp only [Complex.neg_re, square_re, neg_neg]

lemma normalized_bound (c M x : ℝ) (hx : 1 ≤ x) (ρ : NontrivialZeros)
    (hρ : score c ρ ≤ M) :
    ‖normalized c M x ρ‖ ≤ Real.exp (-M) *
      ‖probe (freq ρ.val - c) * (riemannZeta.order ρ.val : ℂ)‖ := by
  rw [normalized_norm, unit_probe_norm]
  have hx' : x * (score c ρ - M) ≤ score c ρ - M := by nlinarith
  calc
    _ ≤ ‖square c ρ‖ * Real.exp (score c ρ - M) *
        |(riemannZeta.order ρ.val : ℝ)| := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

lemma normalized_eq_phase (c M x : ℝ) (ρ : NontrivialZeros) (hρ : score c ρ = M) :
    normalized c M x ρ = square c ρ *
      exp (((x * phase c ρ : ℝ) : ℂ) * I) * (riemannZeta.order ρ.val : ℂ) := by
  unfold normalized
  congr 2
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, square_re, hρ, phase]

lemma normalized_tendsto_zero (c M : ℝ) (ρ : NontrivialZeros)
    (hρ : score c ρ < M) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun k ↦ normalized c M (u k) ρ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.tendsto_exp_atBot.comp (hu.atTop_mul_const_of_neg (sub_neg.mpr hρ))
  have ht := (hh.const_mul ‖square c ρ‖).mul_const |(riemannZeta.order ρ.val : ℝ)|
  simpa only [Function.comp_def, normalized_norm, mul_zero, zero_mul] using ht

def peakLimit (c M : ℝ) (ρ : NontrivialZeros) : ℂ :=
  if score c ρ = M then square c ρ * (riemannZeta.order ρ.val : ℂ) else 0

lemma normalized_sum_limit {c : ℝ} (peak : NontrivialZeros)
    (hp : 0 < score c peak) (hmax : ∀ρ, score c ρ ≤ score c peak) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun k ↦ ∑' ρ : NontrivialZeros, normalized c (score c peak) (u k) ρ)
        atTop (𝓝 (∑' ρ : NontrivialZeros, peakLimit c (score c peak) ρ)) := by
  let S : Set NontrivialZeros := {ρ | score c ρ = score c peak}
  have hS : S.Finite := maximizers_finite peak hp
  let : Fintype S := hS.fintype
  obtain ⟨u, hmono, hu⟩ := WeilPhaseRecurrence.exists_phase_sequence (fun ρ : S ↦ phase c ρ)
  refine ⟨u, hmono, ?_⟩
  have huTop : Tendsto (fun k ↦ (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hs : Summable (fun ρ : NontrivialZeros ↦ Real.exp (-score c peak) *
      ‖probe (freq ρ.val - c) * (riemannZeta.order ρ.val : ℂ)‖) := by
    simpa using (summable_zeroSide 1 c).norm.mul_left (Real.exp (-score c peak))
  apply tendsto_tsum_of_dominated_convergence hs
  · intro ρ
    by_cases heq : score c ρ = score c peak
    · have hh := ((hu ⟨ρ, heq⟩).const_mul (square c ρ)).mul_const
        (riemannZeta.order ρ.val : ℂ)
      simpa only [peakLimit, ite_eq_left heq, normalized_eq_phase c (score c peak) _ ρ heq,
        mul_one] using hh
    · simpa only [peakLimit, ite_eq_right heq] using
        normalized_tendsto_zero c (score c peak) ρ (lt_of_le_of_ne (hmax ρ) heq) huTop
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk ρ
    apply normalized_bound c (score c peak) (u k) _ ρ (hmax ρ)
    exact_mod_cast hk.trans (hmono.id_le k)

lemma peakLimit_sum_re_neg {c : ℝ} (peak : NontrivialZeros) (hp : 0 < score c peak) :
    (∑' ρ : NontrivialZeros, peakLimit c (score c peak) ρ).re < 0 := by
  have hs : Summable (peakLimit c (score c peak)) := by
    apply summable_of_hasFiniteSupport
    apply (maximizers_finite peak hp).subset
    intro ρ hρ
    by_contra heq
    change score c ρ ≠ score c peak at heq
    exact hρ (by simp [peakLimit, heq])
  have hr : Summable (fun ρ ↦ (peakLimit c (score c peak) ρ).re) := (Complex.reCLM.hasSum hs.hasSum).summable
  have hnonpos (ρ : NontrivialZeros) : (peakLimit c (score c peak) ρ).re ≤ 0 := by
    by_cases heq : score c ρ = score c peak
    · have hord : (0 : ℝ) ≤ (riemannZeta.order ρ.val : ℝ) := by
        exact_mod_cast (riemannZeta_order_pos_nontrivialZero ρ).le
      simpa [peakLimit, heq, Complex.mul_re, square_re] using
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hord
    · simp [peakLimit, heq]
  have hneg : (peakLimit c (score c peak) peak).re < 0 := by
    have hord : (0 : ℝ) < (riemannZeta.order peak.val : ℝ) := by
      exact_mod_cast riemannZeta_order_pos_nontrivialZero peak
    simpa [peakLimit, Complex.mul_re, square_re] using
      mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hord
  rw [Complex.re_tsum hs]
  have hh := Summable.tsum_lt_tsum (g := fun _ : NontrivialZeros ↦ (0 : ℝ))
    hnonpos hneg hr summable_zero
  simpa using hh

lemma probe_sqrt_eq (w : ℂ) (M x : ℝ) (hx : 0 ≤ x) :
    probe ((Real.sqrt x : ℂ) * w) = ((x * Real.exp (x * M) : ℝ) : ℂ) *
      (w ^ 2 * exp (-(x : ℂ) * (w ^ 2 + M))) := by
  rw [probe, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hx]
  rw [show -((x : ℂ) * w ^ 2) = ((x * M : ℝ) : ℂ) +
      (-(x : ℂ) * (w ^ 2 + M)) by push_cast; ring, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  ring

lemma zeroSide_sqrt_eq (c M x : ℝ) (hx : 0 ≤ x) :
    zeroSide (Real.sqrt x) c = ((x * Real.exp (x * M) : ℝ) : ℂ) *
      ∑' ρ : NontrivialZeros, normalized c M x ρ := by
  unfold zeroSide riemannZeta.zeroes_sum
  rw [← tsum_mul_left]
  congr 1
  funext ρ
  dsimp only
  rw [probe_sqrt_eq _ M x hx]
  simp only [normalized, square]
  ring

lemma normalized_sum_nonneg (c M x : ℝ) (hx : 0 < x)
    (h : 0 ≤ (zeroSide (Real.sqrt x) c).re) :
    0 ≤ (∑' ρ : NontrivialZeros, normalized c M x ρ).re := by
  rw [zeroSide_sqrt_eq c M x hx.le] at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact (mul_nonneg_iff_of_pos_left (mul_pos hx (Real.exp_pos _))).mp h

/-- Positivity of every positive-width Gaussian zero sum excludes every off-line zero.
The normalization uses x = a² and an unbounded simultaneous phase-return sequence. -/
theorem strip_zero_on_line_of_zeroSide_nonneg
    (h : ∀ a c : ℝ, 0 < a → 0 ≤ (zeroSide a c).re) (ρ : NontrivialZeros) :
    (ρ : ℂ).re = 1 / 2 := by
  by_contra hoff
  let c : ℝ := (ρ : ℂ).im
  obtain ⟨peak, hp, hmax⟩ := exists_positive_maximum ρ (score_pos_at_off_line ρ hoff)
  obtain ⟨u, hmono, hu⟩ := normalized_sum_limit peak hp hmax
  have huRe := (Complex.continuous_re.tendsto _).comp hu
  have hevent : ∀ᶠ k in atTop,
      0 ≤ (∑' σ : NontrivialZeros, normalized c (score c peak) (u k) σ).re := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hx : (0 : ℝ) < (u k : ℝ) := by
      have : 1 ≤ u k := hk.trans (hmono.id_le k)
      exact_mod_cast Nat.zero_lt_of_lt this
    exact normalized_sum_nonneg c (score c peak) (u k) hx
      (h (Real.sqrt (u k)) c (Real.sqrt_pos.mpr hx))
  have hlimit : 0 ≤ (∑' σ : NontrivialZeros, peakLimit c (score c peak) σ).re :=
    le_of_tendsto_of_tendsto tendsto_const_nhds huRe hevent
  exact not_lt_of_ge hlimit (peakLimit_sum_re_neg peak hp)

/-- The full converse for Mathlib's Riemann hypothesis, including exclusion of trivial zeros. -/
theorem RH_of_zeroSide_nonneg
    (h : ∀ a c : ℝ, 0 < a → 0 ≤ (zeroSide a c).re) : RiemannHypothesis := by
  apply RHSerialization.riemannHypothesis_iff_strip.mpr
  intro z h0 h1 hz
  exact strip_zero_on_line_of_zeroSide_nonneg h ⟨z, ⟨⟨h0, h1⟩, Set.mem_univ _, hz⟩⟩

/-- A criterion, not an unconditional RH proof: the Gaussian positivity premise remains. -/
theorem RH_iff_zeroSide_nonneg :
    RiemannHypothesis ↔ ∀ a c : ℝ, 0 < a → 0 ≤ (zeroSide a c).re :=
  ⟨fun h a c _ ↦ zeroSide_nonneg_of_RH h a c, RH_of_zeroSide_nonneg⟩

/-- info: 'GaussianConverse.normalized_sum_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalized_sum_limit
/-- info: 'GaussianConverse.peakLimit_sum_re_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms peakLimit_sum_re_neg
/-- info: 'GaussianConverse.normalized_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalized_sum_nonneg
/-- info: 'GaussianConverse.strip_zero_on_line_of_zeroSide_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strip_zero_on_line_of_zeroSide_nonneg
/-- info: 'GaussianConverse.RH_of_zeroSide_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH_of_zeroSide_nonneg
/-- info: 'GaussianConverse.RH_iff_zeroSide_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH_iff_zeroSide_nonneg
end
end GaussianConverse
