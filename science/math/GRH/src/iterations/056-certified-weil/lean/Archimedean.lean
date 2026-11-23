import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open scoped BigOperators
open Complex Finset

namespace CertifiedWeil

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def gammaPoint (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) / 2 * I

noncomputable def digammaTerm (a t : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) - (a + n) / ((a + n) ^ 2 + (t / 2) ^ 2)

theorem hasSum_re_digamma (a t : ℝ) (ha : 0 < a) :
    HasSum (digammaTerm a t)
      ((Complex.digamma (gammaPoint a t)).re + Real.eulerMascheroniConstant) := by
  have hz : 0 < (gammaPoint a t).re := by simpa [gammaPoint] using ha
  have hs := Complex.hasSum_re (Complex.hasSum_digamma_of_re_pos hz)
  convert hs using 1
  · ext n
    simp [digammaTerm, gammaPoint, Complex.inv_re, Complex.normSq_apply,
      pow_two, one_div]

theorem digammaTerm_nonneg {a t : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    0 ≤ digammaTerm a t n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < (a + n) ^ 2 + (t / 2) ^ 2 := by positivity
  have hd₁ : 0 < (n : ℝ) + 1 := by positivity
  unfold digammaTerm
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ hd hd₁).mpr
  nlinarith [sq_nonneg (t / 2)]

theorem digammaTerm_mono {a t T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (ht : T ≤ t) (n : ℕ) :
    digammaTerm a T n ≤ digammaTerm a t n := by
  unfold digammaTerm
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by positivity)
  · positivity
  · nlinarith [sq_nonneg (t - T)]

theorem digamma_partial_lower (a t : ℝ) (ha : 1 ≤ a) (K : ℕ) :
    (∑ n ∈ range K, digammaTerm a t n) - Real.eulerMascheroniConstant ≤
      (Complex.digamma (gammaPoint a t)).re := by
  have hs := hasSum_re_digamma a t (by linarith)
  have hb := hs.summable.sum_le_tsum (range K) (fun n _ => digammaTerm_nonneg ha n)
  rw [hs.tsum_eq] at hb
  linarith

theorem digamma_re_mono {a T t : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (ht : T ≤ t) :
    (Complex.digamma (gammaPoint a T)).re ≤
      (Complex.digamma (gammaPoint a t)).re := by
  have hTsum := hasSum_re_digamma a T ha
  have htsum := hasSum_re_digamma a t ha
  have h := hTsum.summable.tsum_le_tsum
    (fun n => digammaTerm_mono ha hT ht n) htsum.summable
  rw [hTsum.tsum_eq, htsum.tsum_eq] at h
  linarith

theorem gammaPoint_shift (t : ℝ) : gammaPoint (1 / 4) t + 1 = gammaPoint (5 / 4) t := by
  unfold gammaPoint
  push_cast
  ring

theorem digamma_shift_re (t : ℝ) :
    (Complex.digamma (gammaPoint (1 / 4) t)).re =
      (Complex.digamma (gammaPoint (5 / 4) t)).re -
        (1 / 4) / ((1 / 4 : ℝ) ^ 2 + (t / 2) ^ 2) := by
  have hpoles : ∀ n : ℕ, gammaPoint (1 / 4) t ≠ -(n : ℂ) := by
    intro n heq
    have hre := congrArg Complex.re heq
    simp [gammaPoint] at hre
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have h := congrArg Complex.re
    (Complex.digamma_apply_add_one (gammaPoint (1 / 4) t) hpoles)
  rw [gammaPoint_shift] at h
  simp only [Complex.add_re] at h
  have hi : ((gammaPoint (1 / 4) t)⁻¹).re =
      (1 / 4) / ((1 / 4 : ℝ) ^ 2 + (t / 2) ^ 2) := by
    simp [gammaPoint, Complex.inv_re, Complex.normSq_apply, pow_two]
  rw [hi] at h
  linarith

theorem digamma_tail_of_finite_certificate (T γ c : ℝ) (K : ℕ)
    (hT : 0 ≤ T) (hγ : Real.eulerMascheroniConstant ≤ γ)
    (hcert : c ≤ (∑ n ∈ range K, digammaTerm (5 / 4) T n) - γ -
      (1 / 4) / ((1 / 4 : ℝ) ^ 2 + (T / 2) ^ 2)) :
    ∀ t : ℝ, T ≤ t → c ≤ (Complex.digamma (gammaPoint (1 / 4) t)).re := by
  have hbase : c ≤ (Complex.digamma (gammaPoint (1 / 4) T)).re := by
    rw [digamma_shift_re]
    have hsum := digamma_partial_lower (5 / 4) T (by norm_num) K
    linarith
  intro t ht
  exact hbase.trans (digamma_re_mono (by norm_num) hT ht)

theorem euler_le_583 : Real.eulerMascheroniConstant ≤ (583 : ℝ) / 1000 := by
  have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  have hH : (harmonic 128 : ℝ) ≤ 54332 / 10000 := by
    norm_num [harmonic, sum_range_succ]
  have hlog : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
  norm_num [Real.eulerMascheroniSeq'] at hγ
  rw [hlog] at hγ
  linarith [Real.log_two_gt_d9]

theorem pilot_series_bound :
    (56 : ℝ) / 25 ≤
      (∑ n ∈ range 32, digammaTerm (5 / 4) 20 n) - 583 / 1000 - 4 / 1601 := by
  norm_num [digammaTerm, sum_range_succ]

theorem pilot_digamma_envelope {t : ℝ} (ht : 20 ≤ t) :
    (56 : ℝ) / 25 ≤ (Complex.digamma (gammaPoint (1 / 4) t)).re := by
  apply digamma_tail_of_finite_certificate 20 (583 / 1000) (56 / 25) 32
    (by norm_num) euler_le_583 ?_ t ht
  convert pilot_series_bound using 1
  norm_num

#print axioms digamma_tail_of_finite_certificate
#print axioms pilot_digamma_envelope

end CertifiedWeil
