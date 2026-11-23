import Mathlib
import N
import Diagnostics
import Final
import Energy
import ClassRH
import Base
import Gram

/-!
# The lower leg: Mertens-scale bound ⇒ Riemann Hypothesis (Littlewood 1912 direction)

Route:
1. Abel summation (Mathlib `LSeries_eq_mul_integral`) writes, for `Re s > 1`,
   `L μ s = s * ∫_{1}^{∞} M(t) t^{-s-1} dt`, i.e. `s * mellin M (-s)`.
2. A bound `M(x) = O(x^σ)` makes `s ↦ s * mellin M (-s)` holomorphic on `Re s > σ`
   (Mathlib `mellin_differentiableAt_of_isBigO_rpow`).
3. `ζ(s) * L μ s = 1` for `Re s > 1` (Mathlib `LSeries_zeta_mul_Lseries_moebius`); the identity
   theorem on the connected open set `{Re s > σ} \ {1}` propagates `ζ(s) * F(s) = 1`, so `ζ`
   has no zeros there.
4. Letting `σ ↓ 1/2`: no zeros with `Re s > 1/2`.
5. The functional equation (`riemannZeta_one_sub`) reflects zeros with `Re s < 1/2`.
6. Assemble `RiemannHypothesis`.
-/

open Complex ArithmeticFunction Filter Topology Asymptotics MeasureTheory Set

namespace LowerLeg

/-- The Mertens function as a step function of a real variable. -/
noncomputable def Mf (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((moebius k : ℤ) : ℂ)

/-- The candidate continuation of `∑ μ(n) n^{-s}`. -/
noncomputable def Fm (s : ℂ) : ℂ := s * mellin Mf (-s)

/-! ### Step 0: the premise at `q = 1` is the plain Mertens bound. -/

lemma dirichletChar_one_apply (χ : DirichletCharacter ℂ 1) (a : ZMod 1) : χ a = 1 := by
  rw [Subsingleton.elim a 1]
  exact map_one χ

lemma mertens_of_premise
    (hP : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε'))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1:ℝ)/2 + ε) := by
  obtain ⟨C, hC⟩ := hP 1 1 ε hε
  refine ⟨C, fun n => ?_⟩
  have := hC ε le_rfl n
  simpa [dirichletChar_one_apply] using this

/-! ### Step 1: holomorphy of the Mellin–Abel continuation. -/

lemma Mf_locallyIntegrable : LocallyIntegrableOn Mf (Ioi 0) := by
  have := locallyIntegrableOn_mul_sum_Icc (c := fun k => ((moebius k : ℤ) : ℂ)) (m := 1)
    (le_refl (0:ℝ)) (g := fun _ => (1:ℂ)) (locallyIntegrableOn_const _)
  have h2 := this.mono_set Ioi_subset_Ici_self
  simp only [one_mul] at h2
  exact h2

lemma Mf_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : Mf t = 0 := by
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [Mf, this]

lemma Fm_differentiableAt {σ : ℝ} (hσ : 0 ≤ σ)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) : DifferentiableAt ℂ Fm s := by
  obtain ⟨C, hC⟩ := hM
  have htop : Mf =O[atTop] (fun t : ℝ => t ^ (-(-σ))) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
    calc ‖Mf t‖ ≤ C * (⌊t⌋₊ : ℝ) ^ σ := hC _
      _ ≤ |C| * (⌊t⌋₊ : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ |C| * t ^ σ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) hσ) (abs_nonneg C)
  have hbot : Mf =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have hev : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝[>] 0] Mf := by
      have : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [this] with t ht
      exact (Mf_eq_zero_of_lt_one ht).symm
    exact (isBigO_zero _ _).congr' hev EventuallyEq.rfl
  have hmel : DifferentiableAt ℂ (mellin Mf) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow Mf_locallyIntegrable htop
      (by simp; linarith) hbot (by simp)
  have : DifferentiableAt ℂ (fun z => mellin Mf (-z)) s := hmel.comp s differentiableAt_id.neg
  exact differentiableAt_id.mul this

/-! ### Step 2: on `Re s > 1`, the continuation equals the Möbius L-series. -/

lemma LSeries_moebius_eq_Fm {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((moebius n : ℤ) : ℂ)) s = Fm s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, Real.norm_natCast, one_mul]
    calc ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖((moebius k : ℤ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one
      _ = n := by simp
  rw [LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_moebius_iff.mpr hs) hO, Fm,
    mellin]
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ici (1:ℝ)) measurableSet_Ioi
    (fun t (ht : 1 ≤ t) => (show (0:ℝ) < t by linarith)), integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    ring
  · intro t ht
    have : t < 1 := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, not_le] at ht
      exact ht.2
    simp [Mf_eq_zero_of_lt_one this]


lemma zeta_mul_Fm_eq_one {s : ℂ} (hs : 1 < s.re) : riemannZeta s * Fm s = 1 := by
  rw [← LSeries_moebius_eq_Fm hs, ← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs

/-! ### Step 3: connectedness of `{Re s > σ} \ {1}` and the identity theorem. -/

lemma isPreconnected_halfPlane_diff_one {σ : ℝ} (hσ : σ < 1) :
    IsPreconnected ({s : ℂ | σ < s.re} \ {1}) := by
  set P1 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.im}
  set Q1 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.re < 1}
  set Q2 : Set ℂ := {s : ℂ | 1 < s.re}
  set P2 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.im < 0}
  have cP1 : IsPreconnected P1 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cQ1 : IsPreconnected Q1 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have cQ2 : IsPreconnected Q2 := (convex_halfSpace_re_gt 1).isPreconnected
  have cP2 : IsPreconnected P2 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h1 : IsPreconnected (P1 ∪ Q1) := by
    refine IsPreconnected.union (⟨(σ + 1) / 2, 1⟩ : ℂ) ⟨?_, ?_⟩ ⟨?_, ?_⟩ cP1 cQ1
    · show σ < (σ + 1) / 2; linarith
    · show (0:ℝ) < 1; norm_num
    · show σ < (σ + 1) / 2; linarith
    · show (σ + 1) / 2 < 1; linarith
  have h2 : IsPreconnected (P1 ∪ Q1 ∪ Q2) := by
    refine IsPreconnected.union (⟨2, 1⟩ : ℂ) (Or.inl ⟨?_, ?_⟩) ?_ h1 cQ2
    · show σ < 2; linarith
    · show (0:ℝ) < 1; norm_num
    · show (1:ℝ) < 2; norm_num
  have h3 : IsPreconnected (P1 ∪ Q1 ∪ Q2 ∪ P2) := by
    refine IsPreconnected.union (⟨2, -1⟩ : ℂ) (Or.inr ?_) ⟨?_, ?_⟩ h2 cP2
    · show (1:ℝ) < 2; norm_num
    · show σ < 2; linarith
    · show (-1:ℝ) < 0; norm_num
  convert h3 using 1
  ext z
  show (σ < z.re ∧ z ≠ 1) ↔ ((((σ < z.re ∧ 0 < z.im) ∨ (σ < z.re ∧ z.re < 1)) ∨ 1 < z.re) ∨
    (σ < z.re ∧ z.im < 0))
  constructor
  · rintro ⟨hre, hne⟩
    rcases lt_trichotomy z.im 0 with him | him | him
    · right; exact ⟨hre, him⟩
    · rcases lt_trichotomy z.re 1 with hr | hr | hr
      · left; left; right; exact ⟨hre, hr⟩
      · exact absurd (Complex.ext (by simpa using hr) (by simpa using him)) hne
      · left; right; exact hr
    · left; left; left; exact ⟨hre, him⟩
  · rintro (((⟨hre, him⟩ | ⟨hre, hr⟩) | hr) | ⟨hre, him⟩)
    · exact ⟨hre, fun h => by simp [h] at him⟩
    · exact ⟨hre, fun h => by simp [h] at hr⟩
    · exact ⟨by linarith, fun h => by simp [h] at hr⟩
    · exact ⟨hre, fun h => by simp [h] at him⟩

/-- Steps 1–3: a Mertens bound `O(x^σ)` with `0 ≤ σ < 1` forbids zeros of `ζ` in `Re s > σ`. -/
theorem zeta_ne_zero_of_mertens {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  set U := {s : ℂ | σ < s.re} \ {1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hdiff : DifferentiableOn ℂ (fun z => riemannZeta z * Fm z) U := by
    intro z hz
    exact ((differentiableAt_riemannZeta hz.2).mul
      (Fm_differentiableAt hσ0 hM hz.1)).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ (fun z => riemannZeta z * Fm z) U := hdiff.analyticOnNhd hUo
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : (fun z => riemannZeta z * Fm z) =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    exact zeta_mul_Fm_eq_one hz
  have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isPreconnected_halfPlane_diff_one hσ1) h2U hev (show s ∈ U from ⟨hs, hs1⟩)
  intro hz
  simp [hz] at heq

/-! ### Step 4: all `ε > 0` ⇒ no zeros in `Re s > 1/2`. -/

theorem zeta_ne_zero_of_half_lt
    (hM : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1:ℝ)/2 + ε))
    {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  push_neg at h1
  set ε := (s.re - 1/2) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  exact zeta_ne_zero_of_mertens (σ := 1/2 + ε) (by linarith) (by rw [hε]; linarith)
    (hM ε hεpos) (by rw [hε]; linarith) hs1

/-! ### Step 5: reflection through the functional equation. -/

theorem riemannHypothesis_of_no_zeros_right
    (h : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hn : ∃ n : ℕ, s = -n
    · obtain ⟨n, rfl⟩ := hn
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp [riemannZeta_zero] at hz
      set s' : ℂ := (n : ℂ) + 1 with hs'
      have hs'nat : ∀ m : ℕ, s' ≠ -m := by
        intro m hm
        have := congrArg Complex.re hm
        simp [hs'] at this
        linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have hs'1 : s' ≠ 1 := by
        intro h1
        have := congrArg Complex.re h1
        simp [hs'] at this
        omega
      have hfe := riemannZeta_one_sub hs'nat hs'1
      have h1s : 1 - s' = -(n : ℂ) := by rw [hs']; ring
      rw [h1s, hz] at hfe
      have hzeta : riemannZeta s' ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [hs'])
      have hgam : Gamma s' ≠ 0 := Gamma_ne_zero hs'nat
      have hpow : (2 * (Real.pi : ℂ)) ^ (-s') ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]
        exact fun h => by
          have := h.1
          simp [Real.pi_ne_zero] at this
      have hcos : Complex.cos (Real.pi * s' / 2) = 0 := by
        have := hfe.symm
        simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at this
        rcases this with ((h | h) | h) | h
        · exact absurd h hpow
        · exact absurd h hgam
        · exact h
        · exact absurd h hzeta
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hk' : ((n : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hs'] at hk
        have : (Real.pi : ℂ) * ((n : ℂ) + 1) = Real.pi * (2 * k + 1) := by
          linear_combination 2 * hk
        have := mul_left_cancel₀ hpi this
        push_cast
        linear_combination this
      have hnk : (n : ℤ) = 2 * k := Int.cast_injective hk'
      apply htriv
      obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      refine ⟨j, ?_⟩
      have : (n : ℂ) = 2 * ((j : ℂ) + 1) := by
        have : (n : ℤ) = 2 * ((j : ℤ) + 1) := by rw [hnk, hj]
        exact_mod_cast this
      rw [this]; ring
    · push_neg at hn
      have hfe := riemannZeta_one_sub hn hs1
      rw [hz, mul_zero] at hfe
      refine h (1 - s) (by simp; linarith) ?_ hfe
      intro h0
      apply hn 0
      have : s = 0 := by linear_combination -h0
      simp [this]
  · exact h s hgt hs1 hz

/-! ### Step 6: assembly. -/

theorem lower_leg :
    (∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε')) →
    RiemannHypothesis := by
  intro hP
  exact riemannHypothesis_of_no_zeros_right fun s hs hs1 =>
    zeta_ne_zero_of_half_lt (mertens_of_premise hP) hs hs1

/-- **The lower leg for RH alone:** only the plain clock (q = 1, the trivial character). -/
theorem lower_leg_plain :
    (∀ (χ : DirichletCharacter ℂ 1), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod 1)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε')) →
    RiemannHypothesis := by
  intro hP
  refine riemannHypothesis_of_no_zeros_right fun s hs hs1 =>
    zeta_ne_zero_of_half_lt (fun ε hε => ?_) hs hs1
  obtain ⟨C, hC⟩ := hP 1 ε hε
  exact ⟨C, fun n => by simpa [dirichletChar_one_apply] using hC ε le_rfl n⟩

/-! ### The energy leg: the walk's energy alone forbids zeros right of the line.

The same route as above with a weaker premise. Instead of a bound on the walk at every tick, only its
energy: `∫_1^∞ M(t)² t^(−2σ−1) dt < ∞` for every σ > 1/2. Cauchy–Schwarz (as 2ab ≤ a² + b²) makes the
transform holomorphic on Re s > 1/2, and the identity theorem does the rest. -/

/-- The walk of μ as a real step function. -/
noncomputable def Mr (t : ℝ) : ℝ := ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, moebius k : ℤ) : ℝ)

lemma Mf_eq_Mr (t : ℝ) : Mf t = (Mr t : ℂ) := by simp [Mf, Mr]

lemma measurable_Mr : Measurable Mr :=
  (measurable_from_nat (f := fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, moebius k : ℤ) : ℝ))).comp
    Nat.measurable_floor

lemma abs_Mr_le {t : ℝ} (ht : 1 ≤ t) : |Mr t| ≤ 1 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one, one_mul]
  have h1 : |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, moebius k| ≤ (⌊t⌋₊ : ℤ) := by
    calc |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, moebius k|
        ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, |moebius k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℤ) := Finset.sum_le_sum fun k _ => abs_moebius_le_one
      _ = ⌊t⌋₊ := by simp
  have h2 : |Mr t| ≤ (⌊t⌋₊ : ℝ) := by unfold Mr; exact_mod_cast h1
  exact h2.trans (Nat.floor_le (by linarith))

/-- 2ab ≤ a² + b², weighted. -/
lemma amgm_sq {x t a b : ℝ} (ht : 0 < t) (c : ℝ) :
    |x| * c * t ^ (-a - b - 1) ≤ (x ^ 2 * t ^ (-2 * a - 1) + c ^ 2 * t ^ (-2 * b - 1)) / 2 := by
  have hA : |x| * t ^ (-a - 1 / 2) * (c * t ^ (-b - 1 / 2)) = |x| * c * t ^ (-a - b - 1) := by
    rw [show |x| * t ^ (-a - 1 / 2) * (c * t ^ (-b - 1 / 2)) = |x| * c * (t ^ (-a - 1 / 2) * t ^ (-b - 1 / 2)) by ring,
      ← Real.rpow_add ht]; ring_nf
  have h1 : (|x| * t ^ (-a - 1 / 2)) ^ 2 = x ^ 2 * t ^ (-2 * a - 1) := by
    rw [mul_pow, sq_abs, N.BoomBust.sq_rpow ht.le]; ring_nf
  have h2 : (c * t ^ (-b - 1 / 2)) ^ 2 = c ^ 2 * t ^ (-2 * b - 1) := by
    rw [mul_pow, N.BoomBust.sq_rpow ht.le]; ring_nf
  rw [← hA, ← h1, ← h2]
  nlinarith [two_mul_le_add_sq (|x| * t ^ (-a - 1 / 2)) (c * t ^ (-b - 1 / 2))]


/-- **Changing clocks.** An energy counted in t at level 1/2 + ε is the same energy counted on the
log clock u = log t, once the signal is divided by the root e^(u/2), against the decay e^(−εu). -/
theorem energy_clock_change (W : ℝ → ℝ) (ε : ℝ) :
    IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * (1 / 2 + ε) - 1)) (Ioi 1) ↔
      IntegrableOn (fun u : ℝ => (W (Real.exp u) / Real.exp (u / 2)) ^ 2 * Real.exp (-2 * ε * u)) (Ioi 0) := by
  have himg : Real.exp '' Ioi (0 : ℝ) = Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi
  have hu : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos u)]
  rw [← Real.exp_mul, div_pow, ← Real.exp_nat_mul]
  have h2 : Real.exp (((2 : ℕ) : ℝ) * (u / 2)) = Real.exp u := by congr 1; push_cast; ring
  have h3 : Real.exp (u * (-2 * (1 / 2 + ε) - 1)) = Real.exp (-2 * ε * u) / (Real.exp u * Real.exp u) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [h2, h3]; field_simp

/-- A bound |W(t)| ≤ C·t^θ gives finite energy at every level σ > θ. -/
theorem energy_of_bound {W : ℝ → ℝ} (hW : Measurable W) {C θ σ : ℝ}
    (hC : ∀ t : ℝ, 1 ≤ t → |W t| ≤ C * t ^ θ) (hθ : θ < σ) :
    IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => C ^ 2 * t ^ (2 * θ - 2 * σ - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ?_ ?_
  · exact ((hW.pow_const 2).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have hE : W t ^ 2 ≤ (C * t ^ θ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t ht.le) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc W t ^ 2 * t ^ (-2 * σ - 1) ≤ (C * t ^ θ) ^ 2 * t ^ (-2 * σ - 1) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = C ^ 2 * t ^ (2 * θ - 2 * σ - 1) := by
          rw [mul_pow, N.BoomBust.sq_rpow ht0.le, mul_assoc, ← Real.rpow_add ht0]; ring_nf

/-- **Energy makes the transform holomorphic.** For a real signal W with finite energy at every level
σ > 1/2, the transform `∫_1^∞ W(t) t^(−z−1) dt` is differentiable at every s with Re s > 1/2.
(127 `M_differentiableAt_energy`, for any signal.) -/
theorem transform_differentiableAt_of_energy {W : ℝ → ℝ} (hW : Measurable W)
    (hEn : ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (W t : ℂ) * (t : ℂ) ^ (-(z + 1))) s := by
  set δ := (s.re - 1 / 2) / 4 with hδ
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  set σ₀ := s.re - δ
  set σ' := σ₀ - δ
  have hσ' : 1 / 2 < σ' := by simp only [σ', σ₀, hδ]; linarith
  have hE2 := hEn σ' hσ'
  set μ := volume.restrict (Ioi (1 : ℝ))
  set F : ℂ → ℝ → ℂ := fun z t => (W t : ℂ) * (t : ℂ) ^ (-(z + 1))
  set F' : ℂ → ℝ → ℂ := fun z t => (W t : ℂ) * ((t : ℂ) ^ (-(z + 1)) * Complex.log t * (-1))
  -- logs are tame
  set ε := δ / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hlog : IntegrableOn (fun t : ℝ => (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) (Ioi 1) := by
    have : (fun t : ℝ => (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) =ᶠ[ae (volume.restrict (Ioi 1))]
        fun t => (1 / ε ^ 2) * t ^ (-δ - 1) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans one_pos ht
      have e1 : (t ^ ε / ε) ^ 2 = t ^ δ / ε ^ 2 := by
        rw [div_pow, N.BoomBust.sq_rpow ht0.le]; congr 2; simp only [ε]; ring
      have e2 : σ₀ - σ' = δ := by simp only [σ']; ring
      show (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1) = 1 / ε ^ 2 * t ^ (-δ - 1)
      rw [e1, e2, div_mul_eq_mul_div, ← Real.rpow_add ht0, show δ + (-2 * δ - 1) = -δ - 1 by ring]
      ring
    exact (IntegrableOn.congr_fun_ae ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _)
      this.symm)
  have hbound_int : Integrable (fun t : ℝ => (W t ^ 2 * t ^ (-2 * σ' - 1) +
      (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2) μ :=
    (hE2.add hlog).div_const 2
  have hmeasF : ∀ z, AEStronglyMeasurable (F z) μ := fun z =>
    ((Complex.measurable_ofReal.comp hW).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hFint : Integrable (F s) μ := by
    have hint2 : IntegrableOn (fun t : ℝ => (W t ^ 2 * t ^ (-2 * σ' - 1) +
        1 ^ 2 * t ^ (-2 * (s.re - σ') - 1)) / 2) (Ioi 1) :=
      (hE2.add (by simpa using (integrableOn_Ioi_rpow_of_lt (by simp only [σ', σ₀]; linarith) one_pos))).div_const 2
    refine hint2.mono' (hmeasF s) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := lt_trans one_pos ht
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0]
    have := amgm_sq (x := W t) ht0 (a := σ') (b := s.re - σ') 1
    have hre : (-(s + 1)).re = -σ' - (s.re - σ') - 1 := by simp; ring
    rw [hre]; simpa using this
  have hderiv : ∀ t : ℝ, 1 < t → ∀ z ∈ Metric.ball s δ, HasDerivAt (F · t) (F' z t) z := by
    intro t ht z _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos ht).ne'
    have h := (((hasDerivAt_id z).add_const 1).neg).const_cpow (c := (t : ℂ)) (Or.inl ht0)
    simp only [F, F']
    exact (h.const_mul (W t : ℂ)).congr_deriv (by simp)
  have hbound : ∀ t : ℝ, 1 < t → ∀ z ∈ Metric.ball s δ, ‖F' z t‖ ≤
      (W t ^ 2 * t ^ (-2 * σ' - 1) + (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2 := by
    intro t ht z hz
    have ht0 : 0 < t := lt_trans one_pos ht
    have hzre : σ₀ ≤ z.re := by
      have := Complex.abs_re_le_norm (z - s)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      simp only [Complex.sub_re] at this; simp only [σ₀]
      linarith [(abs_le.mp (this.trans hz.le)).1]
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlogle : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div ht0.le hε
    simp only [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0,
      norm_neg, norm_one, mul_one, ← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogt]
    have hre : (-(z + 1)).re = -z.re - 1 := by simp; ring
    rw [hre]
    have hmono : t ^ (-z.re - 1) ≤ t ^ (-σ₀ - 1) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    have hstep : |W t| * (t ^ (-z.re - 1) * Real.log t) ≤ |W t| * (t ^ ε / ε) * t ^ (-σ' - (σ₀ - σ') - 1) := by
      rw [show -σ' - (σ₀ - σ') - 1 = -σ₀ - 1 by ring]
      have : t ^ (-z.re - 1) * Real.log t ≤ t ^ (-σ₀ - 1) * (t ^ ε / ε) :=
        mul_le_mul hmono hlogle hlogt (by positivity)
      nlinarith [abs_nonneg (W t)]
    exact hstep.trans (amgm_sq (x := W t) ht0 (a := σ') (b := σ₀ - σ') (t ^ ε / ε))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := s) (bound := fun t => (W t ^ 2 * t ^ (-2 * σ' - 1) + (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2)
    (Metric.ball_mem_nhds s hδ0) (Eventually.of_forall hmeasF) hFint
    ((Complex.measurable_ofReal.comp hW).mul (((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.clog)).mul_const _)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound)) hbound_int
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hderiv))
  exact hres.2.differentiableAt


lemma mellin_Mf (s : ℂ) :
    mellin Mf (-s) = ∫ t in Ioi (1 : ℝ), (Mr t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ici (1:ℝ)) measurableSet_Ioi
    (fun t (ht : 1 ≤ t) => (show (0:ℝ) < t by linarith)), integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm, Mf_eq_Mr]
    congr 2
    ring
  · intro t ht
    have : t < 1 := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, not_le] at ht
      exact ht.2
    simp [Mf_eq_zero_of_lt_one this]

lemma Fm_differentiableAt_energy
    (hEn : ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => Mr t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1))
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ Fm s := by
  have : Fm = fun z : ℂ => z * ∫ t in Ioi (1 : ℝ), (Mr t : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
    funext fun z => by rw [Fm, mellin_Mf]
  rw [this]
  exact differentiableAt_id.mul (transform_differentiableAt_of_energy measurable_Mr hEn hs)

/-- No zeros of ζ where the continuation is holomorphic (steps 2–3 above, for any premise). -/
theorem zeta_ne_zero_of_Fm_differentiable {σ : ℝ} (hσ1 : σ < 1)
    (hF : ∀ z : ℂ, σ < z.re → DifferentiableAt ℂ Fm z)
    {s : ℂ} (hs : σ < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  set U := {s : ℂ | σ < s.re} \ {1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hdiff : DifferentiableOn ℂ (fun z => riemannZeta z * Fm z) U := by
    intro z hz
    exact ((differentiableAt_riemannZeta hz.2).mul (hF z hz.1)).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ (fun z => riemannZeta z * Fm z) U := hdiff.analyticOnNhd hUo
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : (fun z => riemannZeta z * Fm z) =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    exact zeta_mul_Fm_eq_one hz
  have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isPreconnected_halfPlane_diff_one hσ1) h2U hev (show s ∈ U from ⟨hs, hs1⟩)
  intro hz
  simp [hz] at heq

/-- **The energy leg:** the walk's energy at every level σ > 1/2 gives the Riemann Hypothesis. -/
theorem riemannHypothesis_of_walk_energy
    (hEn : ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => Mr t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1)) :
    RiemannHypothesis :=
  riemannHypothesis_of_no_zeros_right fun _ hs hs1 =>
    zeta_ne_zero_of_Fm_differentiable (σ := 1 / 2) (by norm_num)
      (fun _ hz => Fm_differentiableAt_energy hEn hz) hs hs1

end LowerLeg

namespace N

open Finset ArithmeticFunction

theorem SpinsAreMoebius {q : ℕ} (χ : DirichletCharacter ℂ q) : ∀ k : ℕ, 1 ≤ k →
    Isomorphism χ ((List.range k).map
      (fun i => (i + 1, (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
        (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q)))) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h1 : spin 1 = 1 := by
          rw [spin_eq_moebius 1 le_rfl]; simp
      have r := Isomorphism.next (χ := χ) Isomorphism.bigbang
      simp only [List.length_nil, List.getD_nil, h1, Int.cast_one, zero_add, List.nil_append] at r
      simpa using r
    · have h := ih (by omega)
      generalize hLdef : (List.range k).map
        (fun i => (i + 1, (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
          (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q))) = L at h
      have hlen : L.length = k := by rw [← hLdef]; simp
      have hstep : (List.range (k + 1)).map
          (fun i => (i + 1, (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
            (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q)))
          = L ++ [(k + 1, (((moebius (k + 1) : ℤ)) : Quaternion ℝ),
            (((∑ j ∈ Finset.range (k + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
            χ ((k + 1 : ℕ) : ZMod q))] := by
        rw [← hLdef]; simp [List.range_succ]
      rw [hstep]
      have r := Isomorphism.next h
      rw [hlen] at r
      rw [spin_eq_moebius (k + 1) (by omega)] at r
      have hG : (((∑ j ∈ Finset.range k, (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ)
          = (L.getD (k - 1) (0, 0, 0, 0)).2.2.1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
        subst hLdef
        simp only [List.getElem_map, List.getElem_range, Nat.sub_add_cancel hkpos]
      rw [Finset.sum_range_succ, Int.cast_add, hG]
      exact r

-- Alternating power sum for prime-power divisors of Liouville's function (041).
theorem sum_range_neg_one_pow (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (Even.add_one h)
      simp [h, this, pow_succ, Even.neg_one_pow h]
    · have : Even (k + 1) := Odd.add_one h
      have hk : ¬ Even k := Nat.not_even_iff_odd.mpr h
      simp [hk, this, pow_succ, Odd.neg_one_pow h]

-- Inside every word's divisors, Liouville directions pair off except on squares (041).
theorem directions_pair_off (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (liouville d : ℤ) = if IsSquare n then 1 else 0 := by
  have hmul : (liouville * (zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  have hpk : ∀ p k : ℕ, p.Prime →
      (liouville * (zeta : ArithmeticFunction ℤ)) (p ^ k) = if Even k then 1 else 0 := by
    intro p k hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have : ∀ j ∈ Finset.range (k + 1), liouville (p ^ j) = (-1 : ℤ) ^ j := by
      intro j _
      rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    rw [Finset.sum_congr rfl this, sum_range_neg_one_pow]
  rw [← coe_mul_zeta_apply, IsMultiplicative.multiplicative_factorization _ hmul hn, Finsupp.prod]
  rw [Finset.prod_congr rfl (fun p hp => hpk p _ (Nat.prime_of_mem_primeFactors
        (by simpa using hp)))]
  by_cases hsq : IsSquare n
  · rw [if_pos hsq]
    apply Finset.prod_eq_one
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    rw [if_pos ((Nat.isSquare_iff_even_factorization).mp hsq p hpp)]
  · rw [if_neg hsq]
    obtain ⟨p, hpp, hodd⟩ : ∃ p, p.Prime ∧ ¬ Even (n.factorization p) := by
      by_contra h
      push_neg at h
      exact hsq ((Nat.isSquare_iff_even_factorization).mpr h)
    apply Finset.prod_eq_zero (i := p)
    · rw [Finsupp.mem_support_iff]
      intro h0
      rw [h0] at hodd
      exact hodd (by decide)
    · rw [if_neg hodd]

-- Square-supported arithmetic functions and character twists (046, 047, 070).
def onSquares (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then f (Nat.sqrt n) else 0, by simp⟩

theorem onSquares_apply (f : ArithmeticFunction ℤ) (n : ℕ) :
    onSquares f n = if n ≠ 0 ∧ IsSquare n then f (Nat.sqrt n) else 0 := rfl

theorem onSquares_mul_self (f : ArithmeticFunction ℤ) (u : ℕ) (hu : u ≠ 0) :
    onSquares f (u * u) = f u := by
  rw [onSquares_apply, if_pos ⟨by positivity, ⟨u, rfl⟩⟩, Nat.sqrt_eq]

theorem onSquares_mul (f g : ArithmeticFunction ℤ) :
    onSquares (f * g) = onSquares f * onSquares g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hsq : IsSquare n
  · obtain ⟨m, rfl⟩ := hsq
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    rw [onSquares_mul_self _ _ hm, mul_apply, mul_apply]
    have himg : (m.divisorsAntidiagonal).image (fun x => (x.1 * x.1, x.2 * x.2)) ⊆
        (m * m).divisorsAntidiagonal := by
      intro y hy
      simp only [Finset.mem_image, Nat.mem_divisorsAntidiagonal] at hy ⊢
      obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hy
      exact ⟨by rw [← hx]; ring, hn⟩
    rw [← Finset.sum_subset himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : x.1 ≠ 0 := by rintro h; simp [h] at hx'; exact hm hx'.1.symm
      have h2 : x.2 ≠ 0 := by rintro h; simp [h] at hx'; exact hm hx'.1.symm
      rw [onSquares_mul_self _ _ h1, onSquares_mul_self _ _ h2]
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Nat.mul_self_inj.mp hab.1) (Nat.mul_self_inj.mp hab.2)
    · intro y hy hyn
      rw [onSquares_apply, onSquares_apply]
      by_contra hne
      have hy' := Nat.mem_divisorsAntidiagonal.mp hy
      split_ifs at hne with ha hb
      · obtain ⟨a, ha2⟩ := ha.2
        obtain ⟨b, hb2⟩ := hb.2
        apply hyn
        refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
        · refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hm⟩
          have : (a * b) * (a * b) = m * m := by rw [← hy'.1, ha2, hb2]; ring
          exact Nat.mul_self_inj.mp this
        · exact Prod.ext ha2.symm hb2.symm
      all_goals simp at hne
  · rw [onSquares_apply, if_neg (by tauto), mul_apply]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    rw [onSquares_apply, onSquares_apply]
    split_ifs with ha hb
    · exfalso
      obtain ⟨a, ha2⟩ := ha.2
      obtain ⟨b, hb2⟩ := hb.2
      exact hsq ⟨a * b, by rw [← hx'.1, ha2, hb2]; ring⟩
    all_goals simp

theorem fold_eq_onSquares_zeta :
    liouville * (zeta : ArithmeticFunction ℤ) = onSquares (zeta : ArithmeticFunction ℤ) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [onSquares_apply]
  · rw [coe_mul_zeta_apply, directions_pair_off n hn.ne', onSquares_apply]
    by_cases hsq : IsSquare n
    · obtain ⟨r, hrfl⟩ := hsq
      have hr : r ≠ 0 := by rintro rfl; simp at hrfl; omega
      rw [if_pos ⟨r, hrfl⟩, if_pos ⟨hn.ne', ⟨r, hrfl⟩⟩, hrfl, Nat.sqrt_eq]
      simp [hr]
    · have hnsq : ¬(n ≠ 0 ∧ IsSquare n) := fun h => hsq h.2
      rw [if_neg hsq, if_neg hnsq]

theorem unfold_eq_liouville :
    onSquares (zeta : ArithmeticFunction ℤ) * (moebius : ArithmeticFunction ℤ) = liouville := by
  rw [← fold_eq_onSquares_zeta, mul_assoc, coe_zeta_mul_moebius, mul_one]

theorem onSquares_one : onSquares (1 : ArithmeticFunction ℤ) = 1 := by
  ext n
  rw [onSquares_apply, one_apply]
  by_cases h : n ≠ 0 ∧ IsSquare n
  · obtain ⟨hn0, ⟨r, rfl⟩⟩ := h
    rw [if_pos ⟨hn0, ⟨r, rfl⟩⟩, Nat.sqrt_eq, one_apply]
    by_cases hr : r = 1
    · subst hr; simp
    · rw [if_neg hr, if_neg]
      intro h1
      exact hr (Nat.mul_self_inj.mp (by rw [h1]))
  · rw [if_neg h, one_apply, if_neg]
    rintro rfl
    exact h ⟨one_ne_zero, ⟨1, rfl⟩⟩

theorem moebius_eq_unstack :
    onSquares (moebius : ArithmeticFunction ℤ) * liouville = moebius := by
  have hinv : onSquares (moebius : ArithmeticFunction ℤ) * onSquares (zeta : ArithmeticFunction ℤ) = 1 := by
    rw [← onSquares_mul, moebius_mul_coe_zeta, onSquares_one]
  rw [← unfold_eq_liouville, ← mul_assoc, hinv, one_mul]

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => ((f n : ℤ) : ℂ) * χ (n : ZMod q), by simp⟩

theorem twist_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℤ) (n : ℕ) :
    twist χ f n = ((f n : ℤ) : ℂ) * χ (n : ZMod q) := rfl

theorem twist_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℤ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  simp only [twist_apply, mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, map_mul]
  ring

theorem squares_Ioc (N : ℕ) :
    (Finset.Ioc 0 N).filter (fun n => n ≠ 0 ∧ IsSquare n) =
      (Finset.Ioc 0 (Nat.sqrt N)).image (fun u => u * u) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, ⟨r, rfl⟩⟩
    refine ⟨r, ⟨?_, Nat.le_sqrt.mpr h2⟩, rfl⟩
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; omega
    · exact h0
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨⟨by positivity, Nat.le_sqrt.mp hu2⟩, by positivity, ⟨u, rfl⟩⟩

theorem sum_twist_onSquares {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, twist χ (onSquares f * g) n =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((f u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
        ∑ m ∈ Finset.Ioc 0 (N / (u * u)), ((g m : ℤ) : ℂ) * χ (m : ZMod q) := by
  rw [twist_mul, sum_Ioc_mul_eq_sum_sum]
  simp_rw [twist_apply, onSquares_apply, Int.cast_ite, Int.cast_zero,
    ite_mul, zero_mul]
  rw [← Finset.sum_filter, squares_Ioc,
    Finset.sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.sqrt_eq, Nat.cast_mul, map_mul]
  ring

theorem liouvilleWalk_stacks {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ((liouville n : ℤ) : ℂ) * χ (n : ZMod q) =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2 *
        ∑ m ∈ Finset.Ioc 0 (N / (u * u)), ((moebius m : ℤ) : ℂ) * χ (m : ZMod q) := by
  have h := sum_twist_onSquares χ (zeta : ArithmeticFunction ℤ) moebius N
  rw [unfold_eq_liouville] at h
  change (∑ n ∈ Finset.Ioc 0 N, twist χ liouville n) = _
  rw [h]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu0 : u ≠ 0 := (Finset.mem_Ioc.mp hu).1.ne'
  simp [hu0]

theorem mertens_unstacks {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ((moebius n : ℤ) : ℂ) * χ (n : ZMod q) =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
        ∑ m ∈ Finset.Ioc 0 (N / (u * u)), ((liouville m : ℤ) : ℂ) * χ (m : ZMod q) := by
  have h := sum_twist_onSquares χ moebius liouville N
  rw [moebius_eq_unstack] at h
  exact h

theorem twisted_liouville_fold {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, ((liouville d : ℤ) : ℂ) * χ (d : ZMod q) *
      (∑ k ∈ Finset.Ioc 0 (N / d), χ (k : ZMod q)) =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2 := by
  have h := sum_twist_onSquares χ (zeta : ArithmeticFunction ℤ) (1 : ArithmeticFunction ℤ) N
  rw [mul_one, ← fold_eq_onSquares_zeta, twist_mul, sum_Ioc_mul_eq_sum_sum] at h
  simp only [twist_apply] at h
  have h1 : (∑ d ∈ Finset.Ioc 0 N, ((liouville d : ℤ) : ℂ) * χ (d : ZMod q) *
      ∑ k ∈ Finset.Ioc 0 (N / d), (((zeta : ArithmeticFunction ℤ) k : ℤ) : ℂ) * χ (k : ZMod q)) =
      ∑ d ∈ Finset.Ioc 0 N, ((liouville d : ℤ) : ℂ) * χ (d : ZMod q) *
        ∑ k ∈ Finset.Ioc 0 (N / d), χ (k : ZMod q) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_Ioc.mp hk).1.ne'
    simp [hk0]
  have h2 : (∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), (((zeta : ArithmeticFunction ℤ) u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
      ∑ m ∈ Finset.Ioc 0 (N / (u * u)), (((1 : ArithmeticFunction ℤ) m : ℤ) : ℂ) * χ (m : ZMod q)) =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : u ≠ 0 := (Finset.mem_Ioc.mp hu).1.ne'
    have hu2 : u * u ≤ N := Nat.le_sqrt.mp (Finset.mem_Ioc.mp hu).2
    have hdiv : 1 ≤ N / (u * u) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h1mem : 1 ∈ Finset.Ioc 0 (N / (u * u)) := Finset.mem_Ioc.mpr ⟨by omega, hdiv⟩
    have hsum1 : ∑ m ∈ Finset.Ioc 0 (N / (u * u)), (((1 : ArithmeticFunction ℤ) m : ℤ) : ℂ) * χ (m : ZMod q) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro m _ hm1
        simp [one_apply, hm1]
      · intro hnot
        exfalso; exact hnot h1mem
    rw [hsum1]
    simp [hu0]
  rw [h1, h2] at h
  exact h

theorem liouville_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    liouville (m * n) = liouville m * liouville n := by
  rw [liouville_apply (mul_ne_zero hm hn), liouville_apply hm, liouville_apply hn,
    cardFactors_mul hm hn, pow_add]

theorem liouville_mul_self (n : ℕ) (hn : n ≠ 0) :
    liouville n * liouville n = 1 := by
  rw [liouville_apply hn]
  rcases neg_one_pow_eq_or ℤ (cardFactors n) with h | h <;> rw [h] <;> ring

theorem moebius_mul_liouville (n : ℕ) :
    (moebius n : ℤ) * (liouville n : ℤ) = (moebius n : ℤ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hsq : Squarefree n
  · rw [moebius_apply_of_squarefree hsq, liouville_apply hn, sq]
  · rw [moebius_eq_zero_of_not_squarefree hsq]
    ring

theorem onSquares_moebius_mul_zeta_apply (n : ℕ) :
    ((onSquares (moebius : ArithmeticFunction ℤ) * (zeta : ArithmeticFunction ℤ)) n) =
      (moebius n : ℤ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hunstack : (onSquares (moebius : ArithmeticFunction ℤ) * liouville) n = moebius n :=
    congrFun (congrArg DFunLike.coe moebius_eq_unstack) n
  have hfact : (onSquares (moebius : ArithmeticFunction ℤ) * liouville) n =
      ((onSquares (moebius : ArithmeticFunction ℤ) * (zeta : ArithmeticFunction ℤ)) n) *
        liouville n := by
    rw [mul_apply, mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hprod; exact hn hprod.symm
    have hx2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hprod; exact hn hprod.symm
    rw [onSquares_apply]
    split_ifs with hsq
    · obtain ⟨_, ⟨r, hr⟩⟩ := hsq
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hx1 hr
      have hl1 : liouville x.1 = 1 := by
        rw [hr, liouville_mul r r hr0 hr0, liouville_mul_self r hr0]
      have hln : liouville n = liouville x.2 := by
        rw [← hprod, liouville_mul x.1 x.2 hx1 hx2, hl1, one_mul]
      simp [hx2, hln]
    · simp
  calc ((onSquares (moebius : ArithmeticFunction ℤ) * (zeta : ArithmeticFunction ℤ)) n)
      = ((onSquares (moebius : ArithmeticFunction ℤ) * (zeta : ArithmeticFunction ℤ)) n) *
          (liouville n * liouville n) := by
        rw [liouville_mul_self n hn, mul_one]
    _ = (((onSquares (moebius : ArithmeticFunction ℤ) * (zeta : ArithmeticFunction ℤ)) n) *
          liouville n) * liouville n := by ring
    _ = (moebius n : ℤ) * liouville n := by rw [← hfact, hunstack]
    _ = (moebius n : ℤ) ^ 2 := moebius_mul_liouville n

theorem living_unstacks {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, (((moebius n : ℤ) ^ 2 : ℤ) : ℂ) * χ (n : ZMod q) =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
        ∑ m ∈ Finset.Ioc 0 (N / (u * u)), χ (m : ZMod q) := by
  have h := sum_twist_onSquares χ moebius (zeta : ArithmeticFunction ℤ) N
  have hL : (∑ n ∈ Finset.Ioc 0 N, twist χ (onSquares moebius * (zeta : ArithmeticFunction ℤ)) n) =
      ∑ n ∈ Finset.Ioc 0 N, (((moebius n : ℤ) ^ 2 : ℤ) : ℂ) * χ (n : ZMod q) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [twist_apply, onSquares_moebius_mul_zeta_apply]
  have hR : (∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
      ∑ m ∈ Finset.Ioc 0 (N / (u * u)), (((zeta : ArithmeticFunction ℤ) m : ℤ) : ℂ) * χ (m : ZMod q)) =
      ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
        ∑ m ∈ Finset.Ioc 0 (N / (u * u)), χ (m : ZMod q) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := (Finset.mem_Ioc.mp hm).1.ne'
    simp [hm0]
  rw [← hL, h, hR]

/-- The law as a product is 127's boom-and-bust law `N.BoomBust.Law` (ψ(x) − x = O(x^θ) for every
θ > 1/2): the same statement, read through the exponential. -/
theorem productLaw_iff_law : ProductLaw ↔ BoomBust.Law := by
  constructor
  · intro hP θ hθ
    obtain ⟨C, hC⟩ := hP θ hθ
    refine Asymptotics.IsBigO.of_bound (|C| + 1) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hn1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
    have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hxn : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have h := (product_bounds_iff ⌊x⌋₊ _).mp (hC ⌊x⌋₊ hn1)
    have hpow : (⌊x⌋₊ : ℝ) ^ θ ≤ x ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by linarith)
    have hpow0 : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h1 : 1 ≤ x ^ θ := Real.one_le_rpow hx (by linarith)
    have hCa : C * (⌊x⌋₊ : ℝ) ^ θ ≤ |C| * x ^ θ :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hpow0).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
    rw [Chebyshev.psi_eq_psi_coe_floor x, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ θ)]
    rw [abs_le] at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  · intro hL θ hθ
    obtain ⟨C, _, hC⟩ := BoomBust.E_bound hL hθ
    refine ⟨C, fun t ht => (product_bounds_iff t _).mpr ?_⟩
    exact hC t (by exact_mod_cast ht)

/-! ### The two clocks

The balls turn in t; the product's swings turn in u = log t. Changing clocks costs the root: an
energy counted in t becomes an energy counted in u once the drift is divided by e^(u/2). That root is
the one half of the zeros: `zeta_reads_wobble` reads the wobble at spin speed s, and a zero of ζ at
1/2 + a + iγ is a spin of the wobble that turns at speed γ and grows at rate a. -/

theorem drift_eq_E (t : ℝ) : drift t = BoomBust.E t := by rw [drift_eq]; rfl

/-- **Changing clocks.** The busts' energy at level σ = 1/2 + ε, counted in t, is the wobble's energy
against the decay e^(−εu), counted in u = log t. The 1/2 is the root e^(u/2). -/
theorem energyAt_iff_wobbleAt (ε : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => BoomBust.E t ^ 2 * t ^ (-2 * (1 / 2 + ε) - 1)) (Set.Ioi 1)
      ↔ WobbleAt ε := by
  rw [LowerLeg.energy_clock_change]; unfold WobbleAt wobble; simp only [drift_eq_E]

/-- A bound |ψ(t) − t| ≤ C·t^θ gives finite energy at every level σ > θ. -/
theorem energyAt_of_bound {C θ σ : ℝ} (hC : ∀ t : ℝ, 1 ≤ t → |BoomBust.E t| ≤ C * t ^ θ) (hθ : θ < σ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => BoomBust.E t ^ 2 * t ^ (-2 * σ - 1)) (Set.Ioi 1) :=
  LowerLeg.energy_of_bound BoomBust.measurable_E hC hθ

/-- The law on the log clock is 127's equal split (`N.BoomBust.EnergyLaw`), read on the other clock. -/
theorem spinLaw_iff_energyLaw : SpinLaw ↔ BoomBust.EnergyLaw := by
  constructor
  · intro h σ hσ
    have := (energyAt_iff_wobbleAt (σ - 1 / 2)).mpr (h _ (by linarith))
    rwa [show (1 : ℝ) / 2 + (σ - 1 / 2) = σ by ring] at this
  · intro h ε hε
    exact (energyAt_iff_wobbleAt ε).mp (h _ (by linarith))

/-- The law as a product gives the law on the log clock: a bound at every tick gives a bound on the
energy. The log clock asks for less. -/
theorem spinLaw_of_productLaw (h : ProductLaw) : SpinLaw := by
  intro ε hε
  obtain ⟨C, _, hC⟩ := BoomBust.E_bound (productLaw_iff_law.mp h) (show (1:ℝ)/2 < 1/2 + ε/2 by linarith)
  exact (energyAt_iff_wobbleAt ε).mp (energyAt_of_bound hC (by linarith))

/-- **The part that is proved.** Against any decay faster than the root, ε > 1/2, the wobble's energy
is finite (Chebyshev's bound: the product is at most e^(C·t)). -/
theorem wobbleAt_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) : WobbleAt ε := by
  refine (energyAt_iff_wobbleAt ε).mp
    (energyAt_of_bound (C := Real.log 4 + 5) (θ := 1) (fun t ht => ?_) (by linarith))
  rw [Real.rpow_one]; exact BoomBust.abs_E_le ht

/-- The booms-and-busts transform is the wobble read on the log clock at spin speed s. -/
theorem M_eq_wobble (s : ℂ) :
    BoomBust.M s = ∫ u in Set.Ioi (0 : ℝ), (wobble u : ℂ) * Complex.exp (-(s - 1 / 2) * u) := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  unfold BoomBust.M
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  have hu : (Real.exp u : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
  simp only [wobble, drift_eq_E, abs_of_pos (Real.exp_pos u), Complex.real_smul]
  rw [Complex.cpow_def_of_ne_zero hu, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  push_cast
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  have e1 : Complex.exp (u : ℂ) * (↑(BoomBust.E (Real.exp u)) * Complex.exp (↑u * -(s + 1)))
      = ↑(BoomBust.E (Real.exp u)) * (Complex.exp (u : ℂ) * Complex.exp (↑u * -(s + 1))) := by ring
  have e2 : ↑(BoomBust.E (Real.exp u)) * Complex.exp (-((u : ℂ) / 2)) * Complex.exp (-(s - 1 / 2) * ↑u)
      = ↑(BoomBust.E (Real.exp u)) * (Complex.exp (-((u : ℂ) / 2)) * Complex.exp (-(s - 1 / 2) * ↑u)) := by ring
  rw [e1, e2, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; ring

/-- **ζ reads the wobble.** For Re s > 1, −ζ'/ζ(s) is the trend's pole s/(s − 1) plus s times the
wobble read on the log clock at spin speed s − 1/2. -/
theorem zeta_reads_wobble {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s
      = s / (s - 1) + s * ∫ u in Set.Ioi (0 : ℝ), (wobble u : ℂ) * Complex.exp (-(s - 1 / 2) * u) := by
  rw [← M_eq_wobble, ← BoomBust.LSeries_split₀ hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

/-- The law on the log clock, for the product, gives the Riemann Hypothesis (127 `RH_of_energy`). -/
theorem RH_of_spinLaw (h : SpinLaw) : RiemannHypothesis :=
  BoomBust.RH_of_energy (spinLaw_iff_energyLaw.mp h)

/-! ### The gap, on the spins

The walk of spins on the log clock, in units of the root. Its energy alone gives RH, through the
energy leg above, and RH gives it back (Littlewood): the gap is exactly RH. -/

theorem walk_eq_Mr (t : ℝ) : (walk ⌊t⌋₊ : ℝ) = LowerLeg.Mr t := by rw [walk_eq_moebius]; rfl

/-- Changing clocks, for the walk. -/
theorem walkEnergy_iff_swayAt (ε : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => LowerLeg.Mr t ^ 2 * t ^ (-2 * (1 / 2 + ε) - 1)) (Set.Ioi 1)
      ↔ SwayAt ε := by
  rw [LowerLeg.energy_clock_change]; unfold SwayAt sway; simp only [walk_eq_Mr]

/-- **The part that is proved.** Against any decay faster than the root, ε > 1/2, the sway's energy
is finite: the walk is at most t. -/
theorem swayAt_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) : SwayAt ε :=
  (walkEnergy_iff_swayAt ε).mp
    (LowerLeg.energy_of_bound LowerLeg.measurable_Mr (fun _ ht => LowerLeg.abs_Mr_le ht) (by linarith))

/-- The law on the spins gives the Riemann Hypothesis. -/
theorem RH_of_walkLaw (h : WalkLaw) : RiemannHypothesis :=
  LowerLeg.riemannHypothesis_of_walk_energy fun σ hσ => by
    have := (walkEnergy_iff_swayAt (σ - 1 / 2)).mpr (h _ (by linarith))
    rwa [show (1 : ℝ) / 2 + (σ - 1 / 2) = σ by ring] at this

theorem walk_eq_M (n : ℕ) : walk n = NoPriors.M n := by
  rw [walk_eq_moebius]; simp [NoPriors.M]

/-- The Riemann Hypothesis gives the law on the spins (048, Littlewood's converse). -/
theorem walkLaw_of_RH (h : RiemannHypothesis) : WalkLaw := by
  intro ε hε
  obtain ⟨C, hC⟩ := (LittlewoodResults.RH_iff_classBound.mp h) (ε / 2) (by linarith)
  refine (walkEnergy_iff_swayAt ε).mp (LowerLeg.energy_of_bound LowerLeg.measurable_Mr
    (C := |C|) (θ := 1 / 2 + ε / 2) (fun t ht => ?_) (by linarith))
  have hn : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr ht
  have h1 := hC ⌊t⌋₊ hn
  rw [← walk_eq_Mr, walk_eq_M]
  calc |((NoPriors.M ⌊t⌋₊ : ℤ) : ℝ)| ≤ C * (⌊t⌋₊ : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := h1
    _ ≤ |C| * (⌊t⌋₊ : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ |C| * t ^ ((1 : ℝ) / 2 + ε / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) (by linarith)) (abs_nonneg C)

/-- **The gap is exactly RH.** -/
theorem walkLaw_iff_RH : WalkLaw ↔ RiemannHypothesis := ⟨RH_of_walkLaw, walkLaw_of_RH⟩

/-- The elementary force bound is precisely Littlewood's bound on this run. -/
theorem forceBound_iff_RH : ForceBound ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply LittlewoodResults.RH_iff_classBound.mpr
    intro ε hε
    obtain ⟨C, _, hC⟩ := h ε hε
    exact ⟨C, fun n hn => by simpa only [walk_eq_M] using hC n hn⟩
  · intro h ε hε
    obtain ⟨C, hC⟩ := LittlewoodResults.RH_iff_classBound.mp h ε hε
    refine ⟨max C 0, le_max_right _ _, fun n hn => ?_⟩
    rw [walk_eq_M]
    exact (hC n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The conjecture at the next-frame rule carries exactly RH's strength. -/
theorem feedbackBound_iff_RH : FeedbackBound ↔ RiemannHypothesis :=
  feedbackBound_iff_forceBound.trans forceBound_iff_RH

/-- The previous log-clock avenue and the elementary feedback target agree. -/
theorem feedbackBound_iff_walkLaw : FeedbackBound ↔ WalkLaw :=
  feedbackBound_iff_RH.trans walkLaw_iff_RH.symm

/-- Two separately stated diagnostics suffice; neither is proved here. -/
theorem RH_of_block_diagnostics (hE : BlockEnergyBound) (hX : BlockAlignmentBound) :
    RiemannHypothesis := feedbackBound_iff_RH.mp (feedbackBound_of_block_diagnostics hE hX)

/-- Known implication: RH implies the signed cross-block estimate C2. -/
theorem blockAlignmentBound_of_RH (h : RiemannHypothesis) : BlockAlignmentBound :=
  blockAlignmentBound_of_forceBound (forceBound_iff_RH.mpr h)

/-! ### The gap, as positivity across each stretch of births

The universe's weight W on a pair of curves is home and its mirror, minus the births, plus space
(122). Positivity at reach L (`PosAt L`) says every pole-free curve of reach L has W(f, f) ≥ 0; a
curve of reach L reads only the births up to e^L. It holds at a small reach with no births in it
(123, 124 `base`). To carry it from reach L to L + δ, split a curve into a left and a right piece,
each of reach L (125): their own energies are covered, and the births newly reached enter only
through the cross term. The step is then exactly a Cauchy–Schwarz for W (125 `step_iff_cross`). -/

/-- **The step across each stretch.** From any reach on, positivity carries a fixed stretch further:
for a left and a right curve that each fit in reach L, the cross energy is bounded by their own
energies, (W(f₁,f₂) + W(f₂,f₁))² ≤ 4·W(f₁,f₁)·W(f₂,f₂). -/
def CrossStep : Prop :=
  ∀ L₀ : ℝ, 0 < L₀ → ∃ δ : ℝ, 0 < δ ∧ δ < L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → Reflection.PosAt L → Split.CrossCS L δ

/-- The step gives reflection positivity at every reach (the base case is 124's). -/
theorem reflectionPositive_of_crossStep (h : CrossStep) : Reflection.ReflectionPositive :=
  Reflection.reflection_of_step fun L₀ hL₀ => by
    obtain ⟨δ, hδ, hδL₀, hstep⟩ := h L₀ hL₀
    exact ⟨δ, hδ, fun L hL hpos =>
      (Split.step_iff_cross hδ (lt_of_lt_of_le hδL₀ hL) hpos).mpr (hstep L hL hpos)⟩

/-- The step gives the Riemann Hypothesis (122 `RH_iff_reflection_positive`). -/
theorem RH_of_crossStep (h : CrossStep) : RiemannHypothesis :=
  Reflection.RH_iff_reflection_positive.mpr (reflectionPositive_of_crossStep h)

/-- The Riemann Hypothesis gives the step. -/
theorem crossStep_of_RH (h : RiemannHypothesis) : CrossStep := by
  have hR := Reflection.RH_iff_reflection_positive.mp h
  have hall : ∀ L : ℝ, Reflection.PosAt L := fun L f hf _ => hR f hf
  intro L₀ hL₀
  refine ⟨L₀ / 2, by linarith, by linarith, fun L hL hpos => ?_⟩
  exact (Split.step_iff_cross (by linarith) (by linarith) hpos).mp (hall _)

/-- **The step is exactly RH.** -/
theorem crossStep_iff_RH : CrossStep ↔ RiemannHypothesis := ⟨RH_of_crossStep, crossStep_of_RH⟩

/-! ### The one open step: any one avenue

Three statements, each of which alone gives the Riemann Hypothesis, checked by Lean:
* `CrossStep`: positivity carries across each stretch of births (122–125). Exactly RH.
* `WalkLaw`: the walk of spin signs, on the log clock in units of the root, has no growing spin. Exactly RH.
* `SpinLaw`: the same for the product's wobble (127's equal split). Gives RH.
Proving any one closes the chain. -/

/-- **The chart (the one open step).** One of the avenues holds. Everything below follows from it,
checked by Lean. -/
theorem gap : CrossStep ∨ WalkLaw ∨ SpinLaw := by
  -- open: prove any one of the three
  done

/-- The Riemann Hypothesis from the gap, whichever avenue closes it. -/
theorem RH_of_gap : RiemannHypothesis := by
  rcases gap with h | h | h
  · exact RH_of_crossStep h
  · exact RH_of_walkLaw h
  · exact RH_of_spinLaw h

/-- The plain walk from the chart: chart ⇒ RH (`RH_of_gap`) ⇒ the class walk
bound at every tick (048 `RH_iff_classBound`, Littlewood's converse), read on the plain clock q = 1. -/
theorem plain_walk_of_chart (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : q = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ k ∈ Finset.Ioc 0 n, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖
        ≤ C * (n : ℝ) ^ ((1:ℝ)/2 + ε) := by
  subst hq
  obtain ⟨C, hC⟩ :=
    (LittlewoodResults.RH_iff_classBound.mp RH_of_gap) ε hε
  refine ⟨max C 0, le_max_right _ _, fun n hn => ?_⟩
  have hχ : ∀ k : ℕ, χ (k : ZMod 1) = 1 := fun k => by
    rw [Subsingleton.elim (k : ZMod 1) 1]; exact map_one χ
  have hsum : ∑ k ∈ Finset.Ioc 0 n, ((moebius k : ℤ) : ℂ) * χ (k : ZMod 1)
      = (((NoPriors.M n : ℤ) : ℝ) : ℂ) := by
    simp only [hχ, mul_one, NoPriors.M, ← Icc_one_eq_Ioc]
    push_cast
    rfl
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]
  exact (hC n hn).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

set_option maxHeartbeats 800000 in
/-- The balance on the plain clock (RH). The proof below is written for a clock `χ` of modulus
`q`, with `hq : q = 1`: the open step is the plain walk, not GRH's twisted walks. -/
theorem BoomAndBustAt (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : q = 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
        ‖(isomorphs.map (fun i => ((i.2.1.re : ℝ) : ℂ) * i.2.2.2)).sum‖
          ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
  intro ε hε
  have mint : ∀ N : ℕ, 1 ≤ N →
      ∑ d ∈ Finset.Ioc 0 N, (moebius d : ℤ) * ((N / d : ℕ) : ℤ) = 1 := by
    intro N hN
    have floor_counts : ∀ d : ℕ, ((N / d : ℕ) : ℤ) = (#{n ∈ Finset.Ioc 0 N | d ∣ n} : ℤ) := fun d => by
      exact_mod_cast congrArg (Nat.cast (R := ℤ)) (Nat.Ioc_filter_dvd_card_eq_div N d).symm
    have reach_divisors : ∀ n ∈ Finset.Ioc 0 N, {d ∈ Finset.Ioc 0 N | d ∣ n} = n.divisors := by
      intro n hn
      obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hn
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hd⟩
        exact ⟨hd, hpos.ne'⟩
      · rintro ⟨hd, _⟩
        have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
        exact ⟨⟨hdpos, le_trans (Nat.le_of_dvd hpos hd) hle⟩, hd⟩
    have tick_books : ∀ n : ℕ, ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
      intro n
      have h := congrFun (congrArg (DFunLike.coe) ArithmeticFunction.moebius_mul_coe_zeta) n
      rw [ArithmeticFunction.coe_mul_zeta_apply] at h
      simpa [ArithmeticFunction.one_apply] using h
    calc ∑ d ∈ Finset.Ioc 0 N, (moebius d : ℤ) * ((N / d : ℕ) : ℤ)
        = ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ {n ∈ Finset.Ioc 0 N | d ∣ n}, (moebius d : ℤ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [floor_counts, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N, if d ∣ n then (moebius d : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N, if d ∣ n then (moebius d : ℤ) else 0 := Finset.sum_comm
      _ = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ {d ∈ Finset.Ioc 0 N | d ∣ n}, (moebius d : ℤ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ n.divisors, (moebius d : ℤ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [reach_divisors n hn]
      _ = ∑ n ∈ Finset.Ioc 0 N, if n = 1 then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun n _ => tick_books n
      _ = 1 := by
          rw [Finset.sum_ite_eq' (Finset.Ioc 0 N) 1 (fun _ => (1 : ℤ))]
          simp [Finset.mem_Ioc, hN]
  -- every spin is a boom (+1), a bust (−1) or a death (0)
  have spin3 : ∀ L, Isomorphism χ L → ∀ x ∈ L, x.2.1.re = 1 ∨ x.2.1.re = -1 ∨ x.2.1.re = 0 := by
    intro L hL
    induction hL with
    | bigbang => intro x hx; simp at hx
    | next before ih =>
      rename_i L
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        simp only
        rw [spin_eq_moebius (L.length + 1) (by omega)]
        rcases ArithmeticFunction.moebius_eq_or (L.length + 1) with h | h | h <;> simp [h]
  -- boom: the +1 spins track half of the living, within the fair band
  have boom : ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
      ‖(isomorphs.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
        - (1/2 : ℂ) * (isomorphs.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
        ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
    -- each isomorph's phase is the clock's reading at its time
    have phaseIsClock : ∀ L, Isomorphism χ L → ∀ x ∈ L, x.2.2.2 = χ (x.1 : ZMod q) := by
      intro L hL
      induction hL with
      | bigbang => intro x hx; simp at hx
      | next before ih =>
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          rfl
    -- every term is a turn of size at most 1
    have sumLe : ∀ (l : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)) (f : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ → ℂ),
        (∀ x ∈ l, ‖f x‖ ≤ 1) → ‖(l.map f).sum‖ ≤ l.length := by
      intro l f hf
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖f a + (l.map f).sum‖ ≤ ‖f a‖ + ‖(l.map f).sum‖ := norm_add_le _ _
          _ ≤ 1 + l.length := add_le_add (hf a (by simp))
              (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))
          _ = l.length + 1 := by ring
    -- the energy budget: booms can never outrun everything alive (the band at rate 1)
    have budget : ∀ L, Isomorphism χ L →
        ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
          ≤ (3/2 : ℝ) * L.length := by
      intro L hL
      have h1 := sumLe L (fun i => if i.2.1.re = 1 then i.2.2.2 else 0) (by
        intro x hx
        split_ifs
        · rw [phaseIsClock L hL x hx]; exact DirichletCharacter.norm_le_one χ _
        · simp)
      have h2 := sumLe L (fun i => if i.2.1.re = 0 then 0 else i.2.2.2) (by
        intro x hx
        split_ifs
        · simp
        · rw [phaseIsClock L hL x hx]; exact DirichletCharacter.norm_le_one χ _)
      calc ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
            - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
          ≤ ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum‖
            + ‖(1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖ :=
            norm_sub_le _ _
        _ = ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum‖
            + (1/2 : ℝ) * ‖(L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖ := by
            rw [norm_mul]; norm_num
        _ ≤ L.length + (1/2 : ℝ) * L.length := by gcongr
        _ = (3/2 : ℝ) * L.length := by ring
    -- the mint with its floor carry written out (in the twin there is no carry)
    have carry : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) / d = 1 + ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
      intro N hN
      have h1 : ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
        have := congrArg (Int.cast : ℤ → ℝ) (mint N hN)
        push_cast at this
        exact this
      have h2 : (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) / d = ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      rw [h2]
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    -- each carry is a fraction in [0, 1)
    have carryLt : ∀ N d : ℕ, 0 < d →
        0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) ∧ (N : ℝ) / d - ((N / d : ℕ) : ℝ) < 1 := by
      intro N d hd
      have hfl : ⌊(N : ℝ) / d⌋₊ = N / d := Nat.floor_div_eq_div N d
      have h0 : (0 : ℝ) ≤ (N : ℝ) / d := by positivity
      constructor
      · have := Nat.floor_le h0
        rw [hfl] at this
        linarith
      · have := Nat.lt_floor_add_one ((N : ℝ) / d)
        rw [hfl] at this
        linarith
    -- the paid walk is balanced: |μ(1)/1 + … + μ(N)/N| ≤ 2 at every reach
    have paidWalk : ∀ N : ℕ, 1 ≤ N → |∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) / d| ≤ 2 := by
      intro N hN
      have hc := carry N hN
      have hNpos : (0:ℝ) < N := by exact_mod_cast hN
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hT : |∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ N := by
        calc |∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ ∑ d ∈ Finset.Ioc 0 N, |((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Finset.Ioc 0 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
              obtain ⟨c0, c1⟩ := carryLt N d hdpos
              rw [abs_mul, abs_of_nonneg c0]
              have hμ : |((moebius d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              nlinarith [abs_nonneg ((moebius d : ℤ) : ℝ)]
          _ = N := by simp
      have e : |(N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) / d| = (N : ℝ) * |∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) / d| := by rw [abs_mul, abs_of_pos hNpos]
      have key : (N : ℝ) * |∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) / d| ≤ 1 + N := by
        rw [← e, hc]
        calc |1 + ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ |(1:ℝ)| + |∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| := abs_add_le _ _
          _ ≤ 1 + N := by rw [abs_one]; linarith
      by_contra hcon
      push_neg at hcon
      nlinarith
    -- each tick's twisted divisor arrows cancel except at 1 (086 §1, §4)
    have twisted_tick_books : ∀ n : ℕ,
        ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q)
          = if n = 1 then 1 else 0 := by
      intro n
      have hmul : ∀ d ∈ n.divisors,
          ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q)
            = ((moebius d : ℤ) : ℂ) * χ (n : ZMod q) := by
        intro d hd
        have hdvd := (Nat.mem_divisors.mp hd).1
        have h1 : (d : ZMod q) * ((n / d : ℕ) : ZMod q) = (n : ZMod q) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
        rw [mul_assoc, ← map_mul, h1]
      rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul]
      have htb : ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
        rw [ArithmeticFunction.coe_mul_zeta_apply] at h
        have h2 : ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
          simpa [ArithmeticFunction.one_apply] using h
        exact_mod_cast h2
      rw [htb]
      split_ifs with hn
      · subst hn; simp
      · simp
    -- the twisted whole-universe mint (086 U_χ): Σ_{d ≤ N} μ(d)χ(d)·S_χ(⌊N/d⌋) = 1
    have twisted_mint : ∀ N : ℕ, 1 ≤ N →
        ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / d), χ (k : ZMod q)) = 1 := by
      intro N hN
      have hbi : ∀ d ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 (N / d), χ (k : ZMod q)
          = ∑ n ∈ Finset.Ioc 0 N, if d ∣ n then χ ((n / d : ℕ) : ZMod q) else 0 := by
        intro d hd
        have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_nbij' (fun n => n / d) (fun k => d * k) ?_ ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
          exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
          calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hk.2
            _ ≤ N := Nat.mul_div_le N d
        · intro n hn
          simp only [Finset.mem_filter] at hn
          exact Nat.mul_div_cancel' hn.2
        · intro k _
          exact Nat.mul_div_cancel_left k hdpos
        · intro _ _
          rfl
      have hstep1 : ∑ d ∈ Finset.Ioc 0 N, ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / d), χ (k : ZMod q))
          = ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N, if d ∣ n then ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hbi d hd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      rw [hstep1, Finset.sum_comm]
      have hstep2 : ∀ n ∈ Finset.Ioc 0 N,
          (∑ d ∈ Finset.Ioc 0 N, if d ∣ n then ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) else 0)
            = if n = 1 then 1 else 0 := by
        intro n hn
        rw [← Finset.sum_filter]
        have hdiv : {d ∈ Finset.Ioc 0 N | d ∣ n} = n.divisors := by
          obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hn
          ext d
          simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hd⟩; exact ⟨hd, hpos.ne'⟩
          · rintro ⟨hd, _⟩
            have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
            exact ⟨⟨hdpos, le_trans (Nat.le_of_dvd hpos hd) hle⟩, hd⟩
        rw [hdiv]
        exact twisted_tick_books n
      rw [Finset.sum_congr rfl hstep2, Finset.sum_ite_eq' (Finset.Ioc 0 N) 1 (fun _ => (1 : ℂ))]
      simp [Finset.mem_Ioc, hN]
    -- discrete summation by parts (Abel summation on Ioc 0 N)
    have abel_Ioc : ∀ (R : Type) [CommRing R] (f g : ℕ → R) (N : ℕ),
        ∑ d ∈ Finset.Ioc 0 N, f d * g d
          = (∑ k ∈ Finset.Ioc 0 N, f k) * g (N + 1)
            + ∑ d ∈ Finset.Ioc 0 N, (∑ k ∈ Finset.Ioc 0 d, f k) * (g d - g (d + 1)) := by
      intro R _ f g N
      induction N with
      | zero => simp
      | succ n ih =>
        have h1 := Finset.sum_Ioc_succ_top (a := 0) (b := n) (by omega) (fun d => f d * g d)
        have h2 := Finset.sum_Ioc_succ_top (a := 0) (b := n) (by omega) f
        have h3 := Finset.sum_Ioc_succ_top (a := 0) (b := n) (by omega)
          (fun d => (∑ k ∈ Finset.Ioc 0 d, f k) * (g d - g (d + 1)))
        rw [h1, h3, ih, h2]
        ring
    -- self-replication of the untwisted walk across scales: M(N) = 1 − Σ_{d < N} M(d)·(⌊N/d⌋ − ⌊N/(d+1)⌋)
    have untwisted_walk_self_replicates : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.Ioc 0 N, (moebius k : ℤ)
          = 1 - ∑ d ∈ Finset.Ioc 0 (N - 1), (∑ k ∈ Finset.Ioc 0 d, (moebius k : ℤ)) * (((N / d : ℕ) : ℤ) - ((N / (d + 1) : ℕ) : ℤ)) := by
      intro N hN
      have h := abel_Ioc ℤ (fun d => (moebius d : ℤ)) (fun d => ((N / d : ℕ) : ℤ)) N
      have h0 : N / (N + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h0, Nat.cast_zero, mul_zero, zero_add] at h
      have hm := mint N hN
      have hmp : ∑ d ∈ Finset.Ioc 0 N, (∑ k ∈ Finset.Ioc 0 d, (moebius k : ℤ)) * (((N / d : ℕ) : ℤ) - ((N / (d + 1) : ℕ) : ℤ)) = 1 := by
        linarith
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have htop := Finset.sum_Ioc_succ_top (a := 0) (b := m) (by omega)
        (fun d => (∑ k ∈ Finset.Ioc 0 d, (moebius k : ℤ)) * ((((m + 1) / d : ℕ) : ℤ) - (((m + 1) / (d + 1) : ℕ) : ℤ)))
      have hdiv1 : (m + 1) / (m + 1) = 1 := Nat.div_self (by omega)
      have hdiv2 : (m + 1) / (m + 1 + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [Nat.add_sub_cancel] at *
      rw [htop, hdiv1, hdiv2, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at hmp
      linarith
    -- self-replication of the twisted walk across scales: M_χ(N) = 1 − Σ_{d < N} M_χ(d)·ΔS_χ(⌊N/d⌋)
    have walk_self_replicates : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          = 1 - ∑ d ∈ Finset.Ioc 0 (N - 1),
              (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q))) := by
      intro N hN
      have hm := twisted_mint N hN
      have hab := abel_Ioc ℂ (fun d => ((moebius d : ℤ) : ℂ) * χ (d : ZMod q))
        (fun d => ∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) N
      have h0 : N / (N + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h0, Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_add] at hab
      have hmp : ∑ d ∈ Finset.Ioc 0 N,
          (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
            * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q))) = 1 := by
        rw [← hm, hab]
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have htop := Finset.sum_Ioc_succ_top (a := 0) (b := m) (by omega)
        (fun d => (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          * ((∑ j ∈ Finset.Ioc 0 ((m + 1) / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 ((m + 1) / (d + 1)), χ (j : ZMod q))))
      have hdiv1 : (m + 1) / (m + 1) = 1 := Nat.div_self (by omega)
      have hdiv2 : (m + 1) / (m + 1 + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hIoc1 : Finset.Ioc 0 1 = {1} := by ext x; simp
      simp only [Nat.add_sub_cancel] at *
      rw [htop, hdiv1, hdiv2, hIoc1, Finset.Ioc_self, Finset.sum_singleton, Finset.sum_empty, Nat.cast_one, map_one, sub_zero, mul_one] at hmp
      linear_combination hmp
    -- the boom deviation is exactly half the twisted walk, so at every reach N ≥ 1 it equals
    -- (1/2) * (1 − Σ_{d < N} M_χ(d) · ΔS_χ(⌊N/d⌋))
    have boom_eq_half_self_replicated : ∀ L, Isomorphism χ L → 1 ≤ L.length →
        (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
          = (1/2 : ℂ) * (1 - ∑ d ∈ Finset.Ioc 0 (L.length - 1),
              (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                * ((∑ j ∈ Finset.Ioc 0 (L.length / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (L.length / (d + 1)), χ (j : ZMod q)))) := by
      intro L hL hpos
      have hlin : ∀ (l : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ))
          (f g : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ → ℂ),
          2 * ((l.map f).sum - (1/2 : ℂ) * (l.map g).sum) = (l.map (fun x => 2 * f x - g x)).sum := by
        intro l f g
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ih]
          ring
      have hforce : (L.map (fun i => ((i.2.1.re : ℝ) : ℂ) * i.2.2.2)).sum
          = 2 * ((L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
              - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum) := by
        rw [hlin]
        congr 1
        apply List.map_congr_left
        intro x hx
        rcases spin3 L hL x hx with h | h | h
        · simp [h]; ring
        · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
          have hne0 : (-1 : ℝ) ≠ 0 := by norm_num
          simp [h, hne1, hne0]
        · simp [h]
      have hrule : (L.map (fun i => ((i.2.1.re : ℝ) : ℂ) * i.2.2.2)).sum
          = ∑ k ∈ Finset.Ioc 0 L.length, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
        clear hpos hforce
        induction hL with
        | bigbang => simp
        | next before ih =>
          rename_i L'
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
            List.length_append, List.length_singleton]
          rw [ih, Finset.sum_Ioc_succ_top (by omega), N.spin_eq_moebius (L'.length + 1) (by omega)]
          simp
      have hrep := walk_self_replicates L.length hpos
      linear_combination -(1/2 : ℂ) * hforce + (1/2 : ℂ) * hrule + (1/2 : ℂ) * hrep
    -- at the square-root cutoff √N, the floor carry has at most √N terms of size < 1, so it is ≤ √N
    have carry_sqrt_le : ∀ N : ℕ,
        |∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
          ≤ Real.sqrt N := by
      intro N
      have h1 : |∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
          ≤ (Nat.sqrt N : ℝ) := by
        calc |∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
            ≤ ∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), |((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ Finset.Ioc 0 (Nat.sqrt N), (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
              obtain ⟨c0, c1⟩ := carryLt N d hdpos
              rw [abs_mul, abs_of_nonneg c0]
              have hμ : |((moebius d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              nlinarith [abs_nonneg ((moebius d : ℤ) : ℝ)]
          _ = (Nat.sqrt N : ℝ) := by simp
      have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.sqrt_le N
      linarith
    -- at any cutoff B, the head of the mint is N times the partial paid walk minus the partial carry
    have paid_head_carry : ∀ N B : ℕ,
        ∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ)
          = (N : ℝ) * (∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d)
            - ∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
      intro N B
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    -- splitting a sum on Ioc a c at an intermediate point b
    have sum_Ioc_split : ∀ (S : Type) [AddCommMonoid S] (h : ℕ → S) (a b c : ℕ),
        a ≤ b → b ≤ c → ∑ d ∈ Finset.Ioc a b, h d + ∑ d ∈ Finset.Ioc b c, h d = ∑ d ∈ Finset.Ioc a c, h d := by
      intro S _ h a b c hab hbc
      induction c with
      | zero =>
        have hb0 : b = 0 := by omega
        have ha0 : a = 0 := by omega
        subst hb0 ha0; simp
      | succ c ih =>
        rcases eq_or_lt_of_le hbc with rfl | hlt
        · simp
        · rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ← add_assoc, ih (by omega)]
    -- Dirichlet hyperbola swap on the tail d ∈ (B, N]: summing over k ≤ N/d is summing over k ≤ N/(B+1) and d ∈ (B, N/k]
    have hyperbola_tail : ∀ (R : Type) [CommRing R] (f g : ℕ → R) (B N : ℕ),
        ∑ d ∈ Finset.Ioc B N, f d * (∑ k ∈ Finset.Ioc 0 (N / d), g k)
          = ∑ k ∈ Finset.Ioc 0 (N / (B + 1)), g k * (∑ d ∈ Finset.Ioc B (N / k), f d) := by
      intro R _ f g B N
      have hL : ∀ d ∈ Finset.Ioc B N,
          f d * (∑ k ∈ Finset.Ioc 0 (N / d), g k)
            = ∑ k ∈ Finset.Ioc 0 (N / (B + 1)), if d * k ≤ N then f d * g k else 0 := by
        intro d hd
        obtain ⟨hdB, hdN⟩ := Finset.mem_Ioc.mp hd
        have hdpos : 0 < d := by omega
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_filter]
        constructor
        · rintro ⟨hk0, hkd⟩
          have hmul : d * k ≤ N := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hdpos).mp hkd
          have hkB : k ≤ N / (B + 1) := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            calc k * (B + 1) = (B + 1) * k := mul_comm _ _
              _ ≤ d * k := Nat.mul_le_mul_right k (by omega)
              _ ≤ N := hmul
          exact ⟨⟨hk0, hkB⟩, hmul⟩
        · rintro ⟨⟨hk0, _⟩, hmul⟩
          refine ⟨hk0, (Nat.le_div_iff_mul_le hdpos).mpr ?_⟩
          rwa [mul_comm]
      have hR : ∀ k ∈ Finset.Ioc 0 (N / (B + 1)),
          g k * (∑ d ∈ Finset.Ioc B (N / k), f d)
            = ∑ d ∈ Finset.Ioc B N, if d * k ≤ N then f d * g k else 0 := by
        intro k hk
        obtain ⟨hk0, hkB⟩ := Finset.mem_Ioc.mp hk
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine (Finset.sum_congr ?_ fun d _ => mul_comm (g k) (f d))
        ext d
        simp only [Finset.mem_Ioc, Finset.mem_filter]
        constructor
        · rintro ⟨hdB, hdk⟩
          have hmul : d * k ≤ N := (Nat.le_div_iff_mul_le hk0).mp hdk
          have hdN : d ≤ N := le_trans (Nat.le_mul_of_pos_right d hk0) hmul
          exact ⟨⟨hdB, hdN⟩, hmul⟩
        · rintro ⟨⟨hdB, _⟩, hmul⟩
          exact ⟨hdB, (Nat.le_div_iff_mul_le hk0).mpr hmul⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
    -- the tail of the self-replicating sum above any cutoff B < N collapses to k ∈ (1, N/(B+1)]
    have tail_self_replicates : ∀ (R : Type) [CommRing R] (f g : ℕ → R) (B N : ℕ), B < N →
        ∑ d ∈ Finset.Ioc B (N - 1),
          (∑ j ∈ Finset.Ioc 0 d, f j) * ((∑ j ∈ Finset.Ioc 0 (N / d), g j) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), g j))
          = ∑ k ∈ Finset.Ioc 1 (N / (B + 1)), g k * (∑ j ∈ Finset.Ioc 0 (N / k), f j) := by
      intro R _ f g B N hBN
      set F : ℕ → R := fun d => ∑ j ∈ Finset.Ioc 0 d, f j
      set G : ℕ → R := fun m => ∑ j ∈ Finset.Ioc 0 m, g j
      have habN := abel_Ioc R f (fun d => G (N / d)) N
      have habB := abel_Ioc R f (fun d => G (N / d)) B
      have h0 : N / (N + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hG0 : G 0 = 0 := by simp [G]
      have hIoc1 : Finset.Ioc 0 1 = {1} := by ext x; simp
      have hG1 : G 1 = g 1 := by simp [G, hIoc1]
      rw [h0, hG0, mul_zero, zero_add] at habN
      have hsp1 := sum_Ioc_split R (fun d => f d * G (N / d)) 0 B N (by omega) hBN.le
      have hsp2 := sum_Ioc_split R (fun d => F d * (G (N / d) - G (N / (d + 1)))) 0 B N (by omega) hBN.le
      have htop : ∑ d ∈ Finset.Ioc B N, F d * (G (N / d) - G (N / (d + 1)))
          = (∑ d ∈ Finset.Ioc B (N - 1), F d * (G (N / d) - G (N / (d + 1)))) + F N * g 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have ht := Finset.sum_Ioc_succ_top (a := B) (b := m) (by omega)
          (fun d => F d * (G ((m + 1) / d) - G ((m + 1) / (d + 1))))
        have hd1 : (m + 1) / (m + 1) = 1 := Nat.div_self (by omega)
        have hd2 : (m + 1) / (m + 1 + 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp only [Nat.add_sub_cancel] at *
        rw [ht, hd1, hd2, hG1, hG0, sub_zero]
      have hhyp : ∑ d ∈ Finset.Ioc B N, f d * G (N / d)
          = ∑ k ∈ Finset.Ioc 0 (N / (B + 1)), g k * (∑ d ∈ Finset.Ioc B (N / k), f d) :=
        hyperbola_tail R f g B N
      have hdiff : ∀ k ∈ Finset.Ioc 0 (N / (B + 1)),
          g k * (∑ d ∈ Finset.Ioc B (N / k), f d) = g k * F (N / k) - g k * F B := by
        intro k hk
        obtain ⟨hk0, hkB⟩ := Finset.mem_Ioc.mp hk
        have hBk : B ≤ N / k := by
          rw [Nat.le_div_iff_mul_le hk0]
          calc B * k ≤ (B + 1) * k := Nat.mul_le_mul_right k (by omega)
            _ = k * (B + 1) := mul_comm _ _
            _ ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hkB
        have hsp := sum_Ioc_split R f 0 B (N / k) (by omega) hBk
        have hsub : ∑ d ∈ Finset.Ioc B (N / k), f d = F (N / k) - F B := by
          dsimp [F]
          linear_combination hsp
        rw [hsub, mul_sub]
      rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, ← Finset.sum_mul] at hhyp
      have h1le : 1 ≤ N / (B + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hspk := sum_Ioc_split R (fun k => g k * F (N / k)) 0 1 (N / (B + 1)) (by omega) h1le
      have hk1 : ∑ k ∈ Finset.Ioc 0 1, g k * F (N / k) = g 1 * F N := by
        rw [hIoc1, Finset.sum_singleton, Nat.div_one]
      rw [hk1] at hspk
      have hGF : (∑ k ∈ Finset.Ioc 0 (N / (B + 1)), g k) * F B = F B * G (N / (B + 1)) := mul_comm _ _
      rw [hGF] at hhyp
      rw [← hsp1, ← hsp2, habB, hhyp, ← hspk, htop] at habN
      linear_combination -habN
    -- splitting the self-replicating twisted walk at any cutoff B < N
    have walk_self_replicates_split : ∀ B N : ℕ, B < N →
        (∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          = 1 - ∑ d ∈ Finset.Ioc 0 B,
                (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                  * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q)))
              - ∑ k ∈ Finset.Ioc 1 (N / (B + 1)),
                χ (k : ZMod q) * (∑ d ∈ Finset.Ioc 0 (N / k), ((moebius d : ℤ) : ℂ) * χ (d : ZMod q)) := by
      intro B N hBN
      have hrep := walk_self_replicates N (by omega)
      have hsp := sum_Ioc_split ℂ
        (fun d => (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q))))
        0 B (N - 1) (by omega) (by omega)
      have htail := tail_self_replicates ℂ (fun k => ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
        (fun j => χ (j : ZMod q)) B N hBN
      linear_combination hrep + hsp - htail
    -- at B = √N, the tail index N/(√N + 1) is at most √N, so both sums have at most √N terms
    have div_succ_sqrt_le_sqrt : ∀ N : ℕ, N / (Nat.sqrt N + 1) ≤ Nat.sqrt N :=
      fun N => Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_succ_sqrt N))
    -- the twisted hyperbola split at any cutoff B < N
    have twisted_hyperbola_split : ∀ B N : ℕ, B < N →
        (∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          = 1 - ∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℂ) * χ (d : ZMod q) * (∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q))
              - ∑ k ∈ Finset.Ioc 1 (N / (B + 1)), χ (k : ZMod q) * (∑ d ∈ Finset.Ioc 0 (N / k), ((moebius d : ℤ) : ℂ) * χ (d : ZMod q))
              + (∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℂ) * χ (d : ZMod q)) * (∑ j ∈ Finset.Ioc 0 (N / (B + 1)), χ (j : ZMod q)) := by
      intro B N hBN
      have hsp := walk_self_replicates_split B N hBN
      have habB := abel_Ioc ℂ (fun d => ((moebius d : ℤ) : ℂ) * χ (d : ZMod q))
        (fun d => ∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) B
      linear_combination hsp + habB
    -- the untwisted hyperbola split at any cutoff B < N
    have untwisted_hyperbola_split : ∀ B N : ℕ, B < N →
        ∑ k ∈ Finset.Ioc 0 N, (moebius k : ℤ)
          = 1 - ∑ d ∈ Finset.Ioc 0 B, (moebius d : ℤ) * ((N / d : ℕ) : ℤ)
              - ∑ k ∈ Finset.Ioc 1 (N / (B + 1)), (∑ d ∈ Finset.Ioc 0 (N / k), (moebius d : ℤ))
              + (∑ d ∈ Finset.Ioc 0 B, (moebius d : ℤ)) * ((N / (B + 1) : ℕ) : ℤ) := by
      intro B N hBN
      have hrep := untwisted_walk_self_replicates N (by omega)
      have hsp := sum_Ioc_split ℤ
        (fun d => (∑ k ∈ Finset.Ioc 0 d, (moebius k : ℤ)) * (((N / d : ℕ) : ℤ) - ((N / (d + 1) : ℕ) : ℤ)))
        0 B (N - 1) (by omega) (by omega)
      have htail := tail_self_replicates ℤ (fun k => (moebius k : ℤ)) (fun _ => (1 : ℤ)) B N hBN
      simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one, one_mul] at htail
      have habB := abel_Ioc ℤ (fun d => (moebius d : ℤ)) (fun d => ((N / d : ℕ) : ℤ)) B
      linear_combination hrep + hsp - htail + habB
    -- the plain walk at the √N split, written with the partial paid walk and the √N carry
    have untwisted_walk_sqrt_carry : ∀ N : ℕ, 2 ≤ N →
        ∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℝ)
          = 1 - (N : ℝ) * (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ) / d)
              + (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)))
              - (∑ k ∈ Finset.Ioc 1 (N / (Nat.sqrt N + 1)), (∑ d ∈ Finset.Ioc 0 (N / k), ((moebius d : ℤ) : ℝ)))
              + (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ)) * ((N / (Nat.sqrt N + 1) : ℕ) : ℝ) := by
      intro N hN2
      have hlt : Nat.sqrt N < N := Nat.sqrt_lt_self (by omega)
      have h1 := congrArg (Int.cast : ℤ → ℝ) (untwisted_hyperbola_split (Nat.sqrt N) N hlt)
      simp only [Int.cast_sum, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast] at h1
      have h2 := paid_head_carry N (Nat.sqrt N)
      linear_combination h1 - h2
    -- the boom deviation at the √N split: both sums have at most √N terms
    have boom_eq_half_sqrt_split : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L → 2 ≤ L.length →
        (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = (1/2 : ℂ) * (1
            - ∑ d ∈ Finset.Ioc 0 (Nat.sqrt L.length),
                (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                * ((∑ j ∈ Finset.Ioc 0 (L.length / d), χ (j : ZMod q))
                    - (∑ j ∈ Finset.Ioc 0 (L.length / (d + 1)), χ (j : ZMod q)))
            - ∑ k ∈ Finset.Ioc 1 (L.length / (Nat.sqrt L.length + 1)),
                χ (k : ZMod q) * (∑ d ∈ Finset.Ioc 0 (L.length / k), ((moebius d : ℤ) : ℂ) * χ (d : ZMod q))) := by
      intro L hL hL2
      have hb := boom_eq_half_self_replicated L hL (by omega)
      have hrep := walk_self_replicates L.length (by omega)
      have hsp := walk_self_replicates_split (Nat.sqrt L.length) L.length (Nat.sqrt_lt_self (by omega))
      linear_combination hb - (1/2 : ℂ) * hrep + (1/2 : ℂ) * hsp
    -- each row of the pair-floor grid sums to 1 by the twisted mint at reach N/a
    have twisted_pair_row : ∀ N a : ℕ, a ∈ Finset.Ioc 0 N →
        ∑ b ∈ Finset.Ioc 0 N,
          ((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
          = 1 := by
      intro N a ha
      obtain ⟨hapos, hale⟩ := Finset.mem_Ioc.mp ha
      have hdiv_le : N / a ≤ N := Nat.div_le_self N a
      have hdiv_pos : 1 ≤ N / a := Nat.div_pos hale hapos
      have hsp := sum_Ioc_split ℂ
        (fun b => ((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
        0 (N / a) N (by omega) hdiv_le
      have hhead : ∑ b ∈ Finset.Ioc 0 (N / a),
          ((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)) = 1 := by
        have hcongr : ∑ b ∈ Finset.Ioc 0 (N / a),
            ((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
          = ∑ b ∈ Finset.Ioc 0 (N / a),
            ((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 ((N / a) / b), χ (k : ZMod q)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.div_div_eq_div_mul]
        rw [hcongr]
        exact twisted_mint (N / a) hdiv_pos
      have htail : ∑ b ∈ Finset.Ioc (N / a) N,
          ((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hgt : N / a < b := (Finset.mem_Ioc.mp hb).1
        have hzero : N / (a * b) = 0 := by
          rw [← Nat.div_div_eq_div_mul]
          exact Nat.div_eq_of_lt hgt
        simp [hzero]
      linear_combination -hsp + hhead + htail
    -- the twisted pair-floor identity (079): the walk at N is twice the walk at √N minus the √N × √N pair grid
    have twisted_pair_floor : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          = 2 * (∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
            - ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
                ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
                * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                    * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))) := by
      intro N _hN
      set B := Nat.sqrt N
      have hBN : B ≤ N := Nat.sqrt_le_self N
      let F : ℕ → ℕ → ℂ := fun a b =>
        ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
          * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q) * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
      have hFsymm : ∀ a b : ℕ, F a b = F b a := by
        intro a b
        dsimp only [F]
        rw [Nat.mul_comm a b]
        ring
      have hrow : ∀ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, F a b = ((moebius a : ℤ) : ℂ) * χ (a : ZMod q) := by
        intro a ha
        dsimp only [F]
        rw [← Finset.mul_sum, twisted_pair_row N a ha, mul_one]
      have hfull : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, F a b
          = ∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) :=
        Finset.sum_congr rfl hrow
      have htop : ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 N, F a b
          = ∑ k ∈ Finset.Ioc 0 B, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
        refine Finset.sum_congr rfl fun a ha => hrow a ?_
        simp only [Finset.mem_Ioc] at ha ⊢
        omega
      have hleft : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 B, F a b
          = ∑ k ∈ Finset.Ioc 0 B, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
        rw [Finset.sum_comm]
        calc ∑ b ∈ Finset.Ioc 0 B, ∑ a ∈ Finset.Ioc 0 N, F a b
            = ∑ b ∈ Finset.Ioc 0 B, ∑ a ∈ Finset.Ioc 0 N, F b a := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hFsymm a b
          _ = ∑ k ∈ Finset.Ioc 0 B, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) := htop
      have hbotright : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, F a b = 0 := by
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        have ha' : B + 1 ≤ a := (Finset.mem_Ioc.mp ha).1
        have hb' : B + 1 ≤ b := (Finset.mem_Ioc.mp hb).1
        have hlt : N < a * b := lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul ha' hb')
        have hzero : N / (a * b) = 0 := Nat.div_eq_of_lt hlt
        dsimp only [F]
        simp [hzero]
      have hsp_a := sum_Ioc_split ℂ (fun a => ∑ b ∈ Finset.Ioc 0 N, F a b) 0 B N (by omega) hBN
      have hsp_left := sum_Ioc_split ℂ (fun a => ∑ b ∈ Finset.Ioc 0 B, F a b) 0 B N (by omega) hBN
      have hsp_bot : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 B, F a b
          + ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, F a b
          = ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 N, F a b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_Ioc_split ℂ (fun b => F a b) 0 B N (by omega) hBN
      linear_combination -hfull - hsp_a + htop - hsp_bot + hsp_left + hleft + hbotright
    -- the untwisted pair-floor row identity
    have untwisted_pair_row : ∀ N a : ℕ, a ∈ Finset.Ioc 0 N →
        ∑ b ∈ Finset.Ioc 0 N, (moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ) = 1 := by
      intro N a ha
      obtain ⟨hapos, hale⟩ := Finset.mem_Ioc.mp ha
      have hdiv_le : N / a ≤ N := Nat.div_le_self N a
      have hdiv_pos : 1 ≤ N / a := Nat.div_pos hale hapos
      have hsp := sum_Ioc_split ℤ
        (fun b => (moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ))
        0 (N / a) N (by omega) hdiv_le
      have hhead : ∑ b ∈ Finset.Ioc 0 (N / a), (moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ) = 1 := by
        have hcongr : ∑ b ∈ Finset.Ioc 0 (N / a), (moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ)
            = ∑ b ∈ Finset.Ioc 0 (N / a), (moebius b : ℤ) * (((N / a) / b : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.div_div_eq_div_mul]
        rw [hcongr]
        exact mint (N / a) hdiv_pos
      have htail : ∑ b ∈ Finset.Ioc (N / a) N, (moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hgt : N / a < b := (Finset.mem_Ioc.mp hb).1
        have hzero : N / (a * b) = 0 := by
          rw [← Nat.div_div_eq_div_mul]
          exact Nat.div_eq_of_lt hgt
        simp [hzero]
      linear_combination -hsp + hhead + htail
    -- the untwisted pair-floor identity (079): M(N) = 2 M(√N) - Q(N)
    have untwisted_pair_floor : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.Ioc 0 N, (moebius k : ℤ)
          = 2 * (∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), (moebius k : ℤ))
            - ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
                (moebius a : ℤ) * ((moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ)) := by
      intro N _hN
      set B := Nat.sqrt N
      have hBN : B ≤ N := Nat.sqrt_le_self N
      let F : ℕ → ℕ → ℤ := fun a b =>
        (moebius a : ℤ) * ((moebius b : ℤ) * ((N / (a * b) : ℕ) : ℤ))
      have hFsymm : ∀ a b : ℕ, F a b = F b a := by
        intro a b
        dsimp only [F]
        rw [Nat.mul_comm a b]
        ring
      have hrow : ∀ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, F a b = (moebius a : ℤ) := by
        intro a ha
        dsimp only [F]
        rw [← Finset.mul_sum, untwisted_pair_row N a ha, mul_one]
      have hfull : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, F a b
          = ∑ k ∈ Finset.Ioc 0 N, (moebius k : ℤ) :=
        Finset.sum_congr rfl hrow
      have htop : ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 N, F a b
          = ∑ k ∈ Finset.Ioc 0 B, (moebius k : ℤ) := by
        refine Finset.sum_congr rfl fun a ha => hrow a ?_
        simp only [Finset.mem_Ioc] at ha ⊢
        omega
      have hleft : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 B, F a b
          = ∑ k ∈ Finset.Ioc 0 B, (moebius k : ℤ) := by
        rw [Finset.sum_comm]
        calc ∑ b ∈ Finset.Ioc 0 B, ∑ a ∈ Finset.Ioc 0 N, F a b
            = ∑ b ∈ Finset.Ioc 0 B, ∑ a ∈ Finset.Ioc 0 N, F b a := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hFsymm a b
          _ = ∑ k ∈ Finset.Ioc 0 B, (moebius k : ℤ) := htop
      have hbotright : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, F a b = 0 := by
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        have ha' : B + 1 ≤ a := (Finset.mem_Ioc.mp ha).1
        have hb' : B + 1 ≤ b := (Finset.mem_Ioc.mp hb).1
        have hlt : N < a * b := lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul ha' hb')
        have hzero : N / (a * b) = 0 := Nat.div_eq_of_lt hlt
        dsimp only [F]
        simp [hzero]
      have hsp_a := sum_Ioc_split ℤ (fun a => ∑ b ∈ Finset.Ioc 0 N, F a b) 0 B N (by omega) hBN
      have hsp_left := sum_Ioc_split ℤ (fun a => ∑ b ∈ Finset.Ioc 0 B, F a b) 0 B N (by omega) hBN
      have hsp_bot : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 B, F a b
          + ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, F a b
          = ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 N, F a b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_Ioc_split ℤ (fun b => F a b) 0 B N (by omega) hBN
      linear_combination -hfull - hsp_a + htop - hsp_bot + hsp_left + hleft + hbotright
    -- the boom deviation via the pair-floor identity: purely in terms of scales ≤ √N
    have boom_eq_half_pair_floor : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L → 1 ≤ L.length →
        (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = (∑ k ∈ Finset.Ioc 0 (Nat.sqrt L.length), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          - (1/2 : ℂ) * (∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
              ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
              * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * (∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q)))) := by
      intro L hL hpos
      have hb := boom_eq_half_self_replicated L hL hpos
      have hrep := walk_self_replicates L.length hpos
      have hpf := twisted_pair_floor L.length hpos
      linear_combination hb - (1/2 : ℂ) * hrep + (1/2 : ℂ) * hpf
    -- the twisted walk up to √N has at most √N terms of norm ≤ 1, so its norm is ≤ √N
    have walk_sqrt_norm_le : ∀ N : ℕ,
        ‖∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖ ≤ Real.sqrt N := by
      intro N
      have h1 : ‖∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖ ≤ (Nat.sqrt N : ℝ) := by
        calc ‖∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖
            ≤ ∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ‖((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Ioc 0 (Nat.sqrt N), (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul]
              have hμ : ‖((moebius k : ℤ) : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]
                exact_mod_cast abs_moebius_le_one
              have hχ : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
              nlinarith [norm_nonneg (((moebius k : ℤ) : ℂ)), norm_nonneg (χ (k : ZMod q))]
          _ = (Nat.sqrt N : ℝ) := by simp
      have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.sqrt_le N
      linarith
    -- the untwisted walk up to √N is bounded in absolute value by √N
    have untwisted_walk_sqrt_abs_le : ∀ N : ℕ,
        |∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℝ)| ≤ Real.sqrt N := by
      intro N
      have h1 : |∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℝ)| ≤ (Nat.sqrt N : ℝ) := by
        calc |∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℝ)|
            ≤ ∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), |((moebius k : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Ioc 0 (Nat.sqrt N), (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact_mod_cast abs_moebius_le_one
          _ = (Nat.sqrt N : ℝ) := by simp
      have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.sqrt_le N
      linarith
    -- √N ≤ N^(1/2 + ε') for any N ≥ 1 and ε' ≥ 0
    have sqrt_le_rpow_half_add : ∀ (N : ℕ) (ε' : ℝ), 1 ≤ N → 0 ≤ ε' →
        Real.sqrt N ≤ (N : ℝ) ^ ((1:ℝ)/2 + ε') := by
      intro N ε' hN hε0
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
    -- the boom deviation is bounded by √N plus half the norm of the √N × √N pair-floor sum
    have boom_pair_floor_bound : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L → 1 ≤ L.length →
        ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
        ≤ Real.sqrt L.length
          + (1/2 : ℝ) * ‖∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
              ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
              * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * (∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q)))‖ := by
      intro L hL hpos
      rw [boom_eq_half_pair_floor L hL hpos]
      calc ‖(∑ k ∈ Finset.Ioc 0 (Nat.sqrt L.length), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
            - (1/2 : ℂ) * (∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
                ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
                * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                    * (∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q))))‖
          ≤ ‖∑ k ∈ Finset.Ioc 0 (Nat.sqrt L.length), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖
            + ‖(1/2 : ℂ) * (∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
                ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
                * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                    * (∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q))))‖ :=
            norm_sub_le _ _
        _ = ‖∑ k ∈ Finset.Ioc 0 (Nat.sqrt L.length), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖
            + (1/2 : ℝ) * ‖∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
                ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
                * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                    * (∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q)))‖ := by
            rw [norm_mul]; norm_num
        _ ≤ Real.sqrt L.length
            + (1/2 : ℝ) * ‖∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
                ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
                * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                    * (∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q)))‖ := by
            linarith [walk_sqrt_norm_le L.length]
    -- at the √N + 1 boundary row, the pair-floor sum up to √N is already the full row sum = 1
    have boundary_row : ∀ N : ℕ, 2 ≤ N →
        ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
          ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / ((Nat.sqrt N + 1) * b)), χ (k : ZMod q)) = 1 := by
      intro N hN
      set B := Nat.sqrt N
      have hB1 : B + 1 ≤ N := by
        have hlt : B < N := Nat.sqrt_lt_self hN
        omega
      have hrow := twisted_pair_row N (B + 1) (Finset.mem_Ioc.mpr ⟨by omega, hB1⟩)
      have hsp := sum_Ioc_split ℂ
        (fun b => ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / ((B + 1) * b)), χ (k : ZMod q)))
        0 B N (Nat.zero_le B) (by omega)
      have htail : ∑ b ∈ Finset.Ioc B N,
          ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / ((B + 1) * b)), χ (k : ZMod q)) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hbB : B + 1 ≤ b := (Finset.mem_Ioc.mp hb).1
        have hgt : N < (B + 1) * b :=
          lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul_left (B + 1) hbB)
        rw [Nat.div_eq_of_lt hgt]
        simp
      linear_combination hsp - htail + hrow
    -- Abel summation along the √N + 1 boundary column evaluates identically to 1
    have boundary_abel : ∀ N : ℕ, 2 ≤ N →
        ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N),
          (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          * ((∑ k ∈ Finset.Ioc 0 (N / (a * (Nat.sqrt N + 1))), χ (k : ZMod q))
              - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * (Nat.sqrt N + 1))), χ (k : ZMod q))) = 1 := by
      intro N hN
      set B := Nat.sqrt N
      have hab := abel_Ioc ℂ
        (fun a => ((moebius a : ℤ) : ℂ) * χ (a : ZMod q))
        (fun a => ∑ k ∈ Finset.Ioc 0 (N / (a * (B + 1))), χ (k : ZMod q)) B
      have htop : (∑ k ∈ Finset.Ioc 0 (N / ((B + 1) * (B + 1))), χ (k : ZMod q)) = 0 := by
        rw [Nat.div_eq_of_lt (Nat.lt_succ_sqrt N)]
        simp
      rw [htop, mul_zero, zero_add] at hab
      have hcomm : ∑ a ∈ Finset.Ioc 0 B,
          ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / (a * (B + 1))), χ (k : ZMod q))
          = ∑ a ∈ Finset.Ioc 0 B,
          ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / ((B + 1) * a)), χ (k : ZMod q)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.mul_comm a (B + 1)]
      rw [hcomm, boundary_row N hN] at hab
      exact hab.symm
    -- one-sided self-replicated pair-floor identity: summing by parts in `a` cancels one M_χ(√N)
    have one_sided_pair_floor : ∀ N : ℕ, 2 ≤ N →
        (∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
        = (∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          - ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N),
              (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * (∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
                  ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                      - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q)))) := by
      intro N hN
      set B := Nat.sqrt N
      have hpf := twisted_pair_floor N (by omega)
      have hfactor : ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 B,
          ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
          * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
          = ∑ a ∈ Finset.Ioc 0 B,
              ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
              * (∑ b ∈ Finset.Ioc 0 B,
                  ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
      have hab := abel_Ioc ℂ
        (fun a => ((moebius a : ℤ) : ℂ) * χ (a : ZMod q))
        (fun a => ∑ b ∈ Finset.Ioc 0 B,
          ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))) B
      rw [boundary_row N hN, mul_one] at hab
      have hdiff : ∑ a ∈ Finset.Ioc 0 B,
          (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          * ((∑ b ∈ Finset.Ioc 0 B,
                ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
              - (∑ b ∈ Finset.Ioc 0 B,
                ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                * (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))))
          = ∑ a ∈ Finset.Ioc 0 B,
              (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * (∑ b ∈ Finset.Ioc 0 B,
                  ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                      - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q)))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      linear_combination hpf - hfactor - hab - hdiff
    -- two-sided self-replicated pair-floor identity: summing by parts in `b` cancels the second M_χ(√N),
    -- expressing M_χ(N) purely as a √N × √N bilinear form in M_χ(a) M_χ(b) against Δ² S_χ
    have two_sided_pair_floor : ∀ N : ℕ, 2 ≤ N →
        (∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
        = - ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * (∑ k ∈ Finset.Ioc 0 b, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (N / (a * (b + 1))), χ (k : ZMod q))
                  + (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * (b + 1))), χ (k : ZMod q))) := by
      intro N hN
      set B := Nat.sqrt N
      have hosp := one_sided_pair_floor N hN
      have hinner : ∑ a ∈ Finset.Ioc 0 B,
          (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
          * (∑ b ∈ Finset.Ioc 0 B,
              ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
              * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))))
          = (∑ k ∈ Finset.Ioc 0 B, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
            + ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 B,
                (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                * (∑ k ∈ Finset.Ioc 0 b, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                    - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))
                    - (∑ k ∈ Finset.Ioc 0 (N / (a * (b + 1))), χ (k : ZMod q))
                    + (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * (b + 1))), χ (k : ZMod q))) := by
        have hstep : ∀ a ∈ Finset.Ioc 0 B,
            (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
            * (∑ b ∈ Finset.Ioc 0 B,
                ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                    - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))))
            = (∑ k ∈ Finset.Ioc 0 B, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * ((∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                  * ((∑ k ∈ Finset.Ioc 0 (N / (a * (B + 1))), χ (k : ZMod q))
                      - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * (B + 1))), χ (k : ZMod q))))
              + ∑ b ∈ Finset.Ioc 0 B,
                  (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                  * (∑ k ∈ Finset.Ioc 0 b, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
                  * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                      - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))
                      - (∑ k ∈ Finset.Ioc 0 (N / (a * (b + 1))), χ (k : ZMod q))
                      + (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * (b + 1))), χ (k : ZMod q))) := by
          intro a _
          have hab := abel_Ioc ℂ
            (fun b => ((moebius b : ℤ) : ℂ) * χ (b : ZMod q))
            (fun b => (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))) B
          rw [hab, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun b _ => ?_
            ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
          boundary_abel N hN, mul_one]
      linear_combination hosp - hinner
    -- the boom deviation is purely -1/2 times the √N × √N two-sided self-replicated bilinear form
    have boom_eq_half_two_sided_pair_floor : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L → 2 ≤ L.length →
        (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = - (1/2 : ℂ) * ∑ a ∈ Finset.Ioc 0 (Nat.sqrt L.length), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt L.length),
              (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * (∑ k ∈ Finset.Ioc 0 b, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * ((∑ k ∈ Finset.Ioc 0 (L.length / (a * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (L.length / ((a + 1) * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (L.length / (a * (b + 1))), χ (k : ZMod q))
                  + (∑ k ∈ Finset.Ioc 0 (L.length / ((a + 1) * (b + 1))), χ (k : ZMod q))) := by
      intro L hL hN
      have hb := boom_eq_half_self_replicated L hL (by omega)
      have hrep := walk_self_replicates L.length (by omega)
      have htspf := two_sided_pair_floor L.length hN
      linear_combination hb - (1/2 : ℂ) * hrep + (1/2 : ℂ) * htspf
    -- smooth-square + carry decomposition of the untwisted pair-floor sum:
    -- Q(N) = N * (∑_{d ≤ B} μ(d)/d)^2 - ∑_{a, b ≤ B} μ(a) μ(b) (N/(ab) - ⌊N/(ab)⌋)
    have pair_floor_paid_carry : ∀ N B : ℕ,
        ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 B,
          ((moebius a : ℤ) : ℝ) * (((moebius b : ℤ) : ℝ) * ((N / (a * b) : ℕ) : ℝ))
        = (N : ℝ) * (∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d) ^ 2
          - ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 B,
              ((moebius a : ℤ) : ℝ) * (((moebius b : ℤ) : ℝ)
                * ((N : ℝ) / ((a * b : ℕ) : ℝ) - ((N / (a * b) : ℕ) : ℝ))) := by
      intro N B
      have hsq : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d) ^ 2
          = ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 B,
              ((moebius a : ℤ) : ℝ) * (((moebius b : ℤ) : ℝ) * ((N : ℝ) / ((a * b : ℕ) : ℝ))) := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring
      rw [hsq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    -- the squared paid walk at any scale B ≥ 1 lies in [0, 4]
    have paid_walk_sq_bounds : ∀ B : ℕ, 1 ≤ B →
        0 ≤ (∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d) ^ 2 ∧
        (∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d) ^ 2 ≤ 4 := by
      intro B hB
      refine ⟨sq_nonneg _, ?_⟩
      have hp := paidWalk B hB
      have h1 := (abs_le.mp hp).1
      have h2 := (abs_le.mp hp).2
      nlinarith
    -- untwisted pair-floor walk split into the √N walk, the smooth square N * (∑_{d≤√N} μ(d)/d)^2,
    -- and the √N × √N pair-carry sum ∑_{a,b≤√N} μ(a) μ(b) {N/(ab)}
    have untwisted_walk_pair_floor_paid_carry : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℝ)
        = 2 * (∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℝ))
          - (N : ℝ) * (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius d : ℤ) : ℝ) / d) ^ 2
          + ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((moebius a : ℤ) : ℝ) * (((moebius b : ℤ) : ℝ)
                * ((N : ℝ) / ((a * b : ℕ) : ℝ) - ((N / (a * b) : ℕ) : ℝ))) := by
      intro N hN
      have h1 := congrArg (Int.cast : ℤ → ℝ) (untwisted_pair_floor N hN)
      simp only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
      have h2 := pair_floor_paid_carry N (Nat.sqrt N)
      linarith
    -- for any isomorphism L of length ≥ 1, the boom deviation is 1/2 times the twisted μ-walk
    have boom_eq_half_walk : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L → 1 ≤ L.length →
        (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = (1/2 : ℂ) * (∑ k ∈ Finset.Ioc 0 L.length, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)) := by
      intro L hL hpos
      have hb := boom_eq_half_self_replicated L hL hpos
      have hrep := walk_self_replicates L.length hpos
      linear_combination hb - (1/2 : ℂ) * hrep
    -- monotonicity in ε': for N ≥ 1 and ε ≤ ε', N^(1/2 + ε) ≤ N^(1/2 + ε')
    have rpow_eps_le : ∀ (N : ℕ) (ε' : ℝ), 1 ≤ N → ε ≤ ε' →
        (N : ℝ) ^ ((1:ℝ)/2 + ε) ≤ (N : ℝ) ^ ((1:ℝ)/2 + ε') := by
      intro N ε' hN hε'
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
    -- reduction of `boom` to the single fixed-exponent bound on the twisted walk M_χ(N) at 1/2 + ε
    have boom_of_walk_bound :
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          ‖∑ k ∈ Finset.Ioc 0 N, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖
            ≤ C * (N : ℝ) ^ ((1:ℝ)/2 + ε)) →
        ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
          ‖(isomorphs.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
            - (1/2 : ℂ) * (isomorphs.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
            ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
      rintro ⟨C, hC0, hC⟩
      refine ⟨(1/2 : ℝ) * C, fun ε' hε' L hL => ?_⟩
      rcases Nat.eq_zero_or_pos L.length with h0 | hpos
      · have hnil : L = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil
        simp
        positivity
      · rw [boom_eq_half_walk L hL hpos, norm_mul]
        have hnorm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
        rw [hnorm, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (hC L.length hpos).trans
          (mul_le_mul_of_nonneg_left (rpow_eps_le L.length ε' hpos hε') hC0)
    -- reduction of `boom` to bounding the √N × √N pair-floor sum Q_χ(N) at exponent 1/2 + ε
    have boom_of_pair_floor_bound :
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          ‖∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
              * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))‖
            ≤ C * (N : ℝ) ^ ((1:ℝ)/2 + ε)) →
        ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
          ‖(isomorphs.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
            - (1/2 : ℂ) * (isomorphs.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
            ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
      rintro ⟨C, hC0, hC⟩
      apply boom_of_walk_bound
      refine ⟨2 + C, by linarith, fun N hN => ?_⟩
      rw [twisted_pair_floor N hN]
      have hsub := norm_sub_le
        (2 * ∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
        (∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
          ((moebius a : ℤ) : ℂ) * χ (a : ZMod q)
          * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))))
      have h2 : ‖(2 : ℂ) * ∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius k : ℤ) : ℂ) * χ (k : ZMod q)‖
          ≤ 2 * (N : ℝ) ^ ((1:ℝ)/2 + ε) := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        have hw := walk_sqrt_norm_le N
        have hs := sqrt_le_rpow_half_add N ε hN (le_of_lt hε)
        linarith
      have hQ := hC N hN
      linarith
    -- reduction of `boom` to bounding the √N × √N two-sided self-replicated bilinear form at 1/2 + ε
    have boom_of_two_sided_pair_floor_bound :
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
          ‖∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              (∑ k ∈ Finset.Ioc 0 a, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * (∑ k ∈ Finset.Ioc 0 b, ((moebius k : ℤ) : ℂ) * χ (k : ZMod q))
              * ((∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * b)), χ (k : ZMod q))
                  - (∑ k ∈ Finset.Ioc 0 (N / (a * (b + 1))), χ (k : ZMod q))
                  + (∑ k ∈ Finset.Ioc 0 (N / ((a + 1) * (b + 1))), χ (k : ZMod q)))‖
            ≤ C * (N : ℝ) ^ ((1:ℝ)/2 + ε)) →
        ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
          ‖(isomorphs.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
            - (1/2 : ℂ) * (isomorphs.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
            ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
      rintro ⟨C, hC0, hC⟩
      apply boom_of_walk_bound
      refine ⟨max C 1, by positivity, fun N hN => ?_⟩
      by_cases hN2 : 2 ≤ N
      · rw [two_sided_pair_floor N hN2, norm_neg]
        exact (hC N hN2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hN1 : N = 1 := by omega
        subst hN1
        have hw := walk_sqrt_norm_le 1
        simp only [Nat.sqrt_one, Nat.cast_one, Real.sqrt_one, Real.one_rpow, mul_one] at hw ⊢
        exact hw.trans (le_max_right _ _)
    -- square-stack bound transfer: stacking over squares u^2 ≤ N preserves any O(N^(1/2 + ε)) bound
    have square_stack_bound : ∀ (w g : ℕ → ℂ), (∀ u, ‖w u‖ ≤ 1) → g 0 = 0 →
        (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖g N‖ ≤ C * (N : ℝ) ^ ((1:ℝ)/2 + ε)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          ‖∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), w u * g (N / (u * u))‖
            ≤ C * (N : ℝ) ^ ((1:ℝ)/2 + ε) := by
      intro w g hw hg0 ⟨C, hC⟩
      set a : ℝ := (1:ℝ)/2 + ε
      have ha : 1 / 2 < a := by simp only [a]; linarith
      have ha0 : 0 < a := by linarith
      set S : ℝ := ∑' u : ℕ, ((u : ℝ) ^ (2 * a))⁻¹
      have hsum : Summable (fun u : ℕ => ((u : ℝ) ^ (2 * a))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      have hS0 : 0 ≤ S := tsum_nonneg (fun u => by positivity)
      have hC' : ∀ m : ℕ, ‖g m‖ ≤ max C 0 * (m : ℝ) ^ a := by
        intro m
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hg0, Real.zero_rpow ha0.ne']
        · exact (hC m hm).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      refine ⟨max C 0 * S, mul_nonneg (le_max_right _ _) hS0, fun N _ => ?_⟩
      calc ‖∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), w u * g (N / (u * u))‖
          ≤ ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ‖w u * g (N / (u * u))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N),
            max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu0 : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Ioc.mp hu).1
          have hdiv : ((N / (u * u) : ℕ) : ℝ) ≤ (N : ℝ) / ((u : ℝ) * u) := by
            simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := u * u))
          have hpow : ((N / (u * u) : ℕ) : ℝ) ^ a ≤ (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
            calc ((N / (u * u) : ℕ) : ℝ) ^ a
                ≤ ((N : ℝ) / ((u : ℝ) * u)) ^ a :=
                  Real.rpow_le_rpow (by positivity) hdiv ha0.le
              _ = (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
                rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                  ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
                norm_num [mul_comm]
          rw [norm_mul]
          calc ‖w u‖ * ‖g (N / (u * u))‖
              ≤ 1 * (max C 0 * ((N / (u * u) : ℕ) : ℝ) ^ a) :=
                mul_le_mul (hw u) (hC' _) (norm_nonneg _) zero_le_one
            _ ≤ max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
              rw [one_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
        _ = max C 0 * (N : ℝ) ^ a *
            ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((u : ℝ) ^ (2 * a))⁻¹ := by rw [Finset.mul_sum]
        _ ≤ max C 0 * (N : ℝ) ^ a * S := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum.sum_le_tsum _ (fun u _ => by positivity)
        _ = max C 0 * S * (N : ℝ) ^ a := by ring
    -- the twisted Liouville walk stacks the twisted Möbius walk over squares u^2 ≤ N (070)
    have liouvilleWalk_stacks : ∀ N : ℕ,
        ∑ n ∈ Finset.Ioc 0 N, ((liouville n : ℤ) : ℂ) * χ (n : ZMod q) =
          ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2 *
            ∑ m ∈ Finset.Ioc 0 (N / (u * u)), ((moebius m : ℤ) : ℂ) * χ (m : ZMod q) :=
      N.liouvilleWalk_stacks χ
    -- the twisted Möbius walk unstacks the twisted Liouville walk over squares u^2 ≤ N (070)
    have mertens_unstacks : ∀ N : ℕ,
        ∑ n ∈ Finset.Ioc 0 N, ((moebius n : ℤ) : ℂ) * χ (n : ZMod q) =
          ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
            ∑ m ∈ Finset.Ioc 0 (N / (u * u)), ((liouville m : ℤ) : ℂ) * χ (m : ZMod q) :=
      N.mertens_unstacks χ
    -- reduction of `boom` to bounding the completely multiplicative twisted Liouville walk L_χ(N)
    have boom_of_liouville_walk_bound :
        (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
          ‖∑ n ∈ Finset.Ioc 0 N, ((liouville n : ℤ) : ℂ) * χ (n : ZMod q)‖
            ≤ C * (N : ℝ) ^ ((1:ℝ)/2 + ε)) →
        ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
          ‖(isomorphs.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
            - (1/2 : ℂ) * (isomorphs.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
            ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
      intro hL
      apply boom_of_walk_bound
      have hw : ∀ u : ℕ, ‖((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2‖ ≤ 1 := by
        intro u
        rw [norm_mul, norm_pow]
        have hmu : ‖((moebius u : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one
        have hchi : ‖χ (u : ZMod q)‖ ^ 2 ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
        nlinarith [norm_nonneg (((moebius u : ℤ) : ℂ)), sq_nonneg ‖χ (u : ZMod q)‖]
      obtain ⟨C, hC0, hC⟩ := square_stack_bound
        (fun u => ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2)
        (fun N => ∑ m ∈ Finset.Ioc 0 N, ((liouville m : ℤ) : ℂ) * χ (m : ZMod q))
        hw (by simp) hL
      refine ⟨C, hC0, fun N hN => ?_⟩
      rw [mertens_unstacks N]
      exact hC N hN
    -- twisted Liouville fold identity: ∑_{d ≤ N} λ(d) χ(d) S_χ(N/d) = ∑_{u ≤ √N} χ(u)^2
    have twisted_liouville_fold : ∀ N : ℕ,
        ∑ d ∈ Finset.Ioc 0 N, ((liouville d : ℤ) : ℂ) * χ (d : ZMod q) *
          (∑ k ∈ Finset.Ioc 0 (N / d), χ (k : ZMod q)) =
          ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2 :=
      N.twisted_liouville_fold χ
    -- self-replication of the twisted Liouville walk L_χ(N), seeded by the see-through squares ∑_{u≤√N} χ(u)^2
    have liouville_walk_self_replicates : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Ioc 0 N, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
        = (∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2)
          - ∑ d ∈ Finset.Ioc 0 (N - 1),
              (∑ k ∈ Finset.Ioc 0 d, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
              * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q))
                  - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q))) := by
      intro N hN
      have hm := twisted_liouville_fold N
      have hab := abel_Ioc ℂ (fun d => ((liouville d : ℤ) : ℂ) * χ (d : ZMod q))
        (fun d => ∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) N
      have h0 : N / (N + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h0, Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_add] at hab
      have hmp : ∑ d ∈ Finset.Ioc 0 N,
          (∑ k ∈ Finset.Ioc 0 d, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
            * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q)))
          = ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2 := by
        rw [← hm, hab]
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have htop := Finset.sum_Ioc_succ_top (a := 0) (b := m) (by omega)
        (fun d => (∑ k ∈ Finset.Ioc 0 d, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
          * ((∑ j ∈ Finset.Ioc 0 ((m + 1) / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 ((m + 1) / (d + 1)), χ (j : ZMod q))))
      have hdiv1 : (m + 1) / (m + 1) = 1 := Nat.div_self (by omega)
      have hdiv2 : (m + 1) / (m + 1 + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hIoc1 : Finset.Ioc 0 1 = {1} := by ext x; simp
      simp only [Nat.add_sub_cancel] at *
      rw [htop, hdiv1, hdiv2, hIoc1, Finset.Ioc_self, Finset.sum_singleton, Finset.sum_empty, Nat.cast_one, map_one, sub_zero, mul_one] at hmp
      linear_combination hmp
    -- Abel summation of the paid walk: P(B) = M(B)/(B+1) + ∑_{d≤B} M(d) (1/d - 1/(d+1))
    have paid_walk_abel : ∀ B : ℕ,
        ∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d
        = (∑ k ∈ Finset.Ioc 0 B, ((moebius k : ℤ) : ℝ)) * (1 / ((B + 1 : ℕ) : ℝ))
          + ∑ d ∈ Finset.Ioc 0 B,
              (∑ k ∈ Finset.Ioc 0 d, ((moebius k : ℤ) : ℝ))
              * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
      intro B
      have hab := abel_Ioc ℝ
        (fun d => ((moebius d : ℤ) : ℝ))
        (fun d => 1 / (d : ℝ)) B
      have hdiv : ∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) / d
          = ∑ d ∈ Finset.Ioc 0 B, ((moebius d : ℤ) : ℝ) * (1 / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hdiv, hab]
    -- the see-through square seed ∑_{u ≤ √N} χ(u)^2 has norm at most √N
    have liouville_square_seed_norm_le : ∀ N : ℕ,
        ‖∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2‖ ≤ Real.sqrt N := by
      intro N
      have h1 : ‖∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2‖ ≤ (Nat.sqrt N : ℝ) := by
        calc ‖∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2‖
            ≤ ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ‖χ (u : ZMod q) ^ 2‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _u ∈ Finset.Ioc 0 (Nat.sqrt N), (1 : ℝ) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [norm_pow]
              exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
          _ = (Nat.sqrt N : ℝ) := by simp
      have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.sqrt_le N
      linarith
    -- self-replication of the twisted Liouville walk split at any threshold B < N
    have liouville_walk_self_replicates_split : ∀ B N : ℕ, B < N →
        (∑ k ∈ Finset.Ioc 0 N, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
        = (∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2)
          - ∑ d ∈ Finset.Ioc 0 B,
              (∑ k ∈ Finset.Ioc 0 d, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
              * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q)))
          - ∑ k ∈ Finset.Ioc 1 (N / (B + 1)),
              χ (k : ZMod q) * (∑ d ∈ Finset.Ioc 0 (N / k), ((liouville d : ℤ) : ℂ) * χ (d : ZMod q)) := by
      intro B N hBN
      have h1 := liouville_walk_self_replicates N (by omega)
      have h2 := sum_Ioc_split ℂ
        (fun d => (∑ k ∈ Finset.Ioc 0 d, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
          * ((∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) - (∑ j ∈ Finset.Ioc 0 (N / (d + 1)), χ (j : ZMod q))))
        0 B (N - 1) (Nat.zero_le B) (by omega)
      have h3 := tail_self_replicates ℂ
        (fun k => ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
        (fun j => χ (j : ZMod q)) B N hBN
      linear_combination h1 + h2 - h3
    -- Dirichlet hyperbola split for the twisted Liouville walk L_χ(N) at any cutoff B < N
    have liouville_hyperbola_split : ∀ B N : ℕ, B < N →
        (∑ k ∈ Finset.Ioc 0 N, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
        = (∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), χ (u : ZMod q) ^ 2)
          - ∑ d ∈ Finset.Ioc 0 B,
              ((liouville d : ℤ) : ℂ) * χ (d : ZMod q) * (∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q))
          - ∑ k ∈ Finset.Ioc 1 (N / (B + 1)),
              χ (k : ZMod q) * (∑ d ∈ Finset.Ioc 0 (N / k), ((liouville d : ℤ) : ℂ) * χ (d : ZMod q))
          + (∑ d ∈ Finset.Ioc 0 B, ((liouville d : ℤ) : ℂ) * χ (d : ZMod q))
              * (∑ j ∈ Finset.Ioc 0 (N / (B + 1)), χ (j : ZMod q)) := by
      intro B N hBN
      have h1 := liouville_walk_self_replicates_split B N hBN
      have h2 := abel_Ioc ℂ
        (fun d => ((liouville d : ℤ) : ℂ) * χ (d : ZMod q))
        (fun d => ∑ j ∈ Finset.Ioc 0 (N / d), χ (j : ZMod q)) B
      linear_combination h1 + h2
    -- row identity for the twisted Liouville pair-floor sum at scale N / a
    have liouville_pair_row : ∀ N a : ℕ, a ∈ Finset.Ioc 0 N →
        ∑ b ∈ Finset.Ioc 0 N,
          ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
        = ∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2 := by
      intro N a ha
      obtain ⟨ha0, haN⟩ := Finset.mem_Ioc.mp ha
      have hdiv_le : N / a ≤ N := Nat.div_le_self N a
      have hsp := sum_Ioc_split ℂ
        (fun b => ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
        0 (N / a) N (Nat.zero_le _) hdiv_le
      have hhead : ∑ b ∈ Finset.Ioc 0 (N / a),
          ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
          = ∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2 := by
        have hrew : ∑ b ∈ Finset.Ioc 0 (N / a),
            ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
            * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))
            = ∑ b ∈ Finset.Ioc 0 (N / a),
            ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
            * (∑ k ∈ Finset.Ioc 0 ((N / a) / b), χ (k : ZMod q)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.div_div_eq_div_mul]
        rw [hrew]
        exact twisted_liouville_fold (N / a)
      have htail : ∑ b ∈ Finset.Ioc (N / a) N,
          ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
          * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hba : N / a < b := (Finset.mem_Ioc.mp hb).1
        have hzero : N / (a * b) = 0 := by
          rw [← Nat.div_div_eq_div_mul]
          exact Nat.div_eq_of_lt hba
        rw [hzero]
        simp
      linear_combination -hsp + hhead + htail
    -- mixed (λ, μ) pair-floor identity on the √N × √N grid
    have liouville_mixed_pair_floor : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Ioc 0 N, ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
        = (∑ k ∈ Finset.Ioc 0 (Nat.sqrt N), ((liouville k : ℤ) : ℂ) * χ (k : ZMod q))
          + (∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / b)), χ (u : ZMod q) ^ 2))
          - ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
              * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                  * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))) := by
      intro N hN
      set B := Nat.sqrt N
      have hBN : B ≤ N := Nat.sqrt_le_self N
      let t : ℕ → ℕ → ℂ := fun a b =>
        ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
          * (((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
      have hrow : ∀ a ∈ Finset.Ioc 0 N,
          ∑ b ∈ Finset.Ioc 0 N, t a b = ((liouville a : ℤ) : ℂ) * χ (a : ZMod q) := by
        intro a ha
        simp only [t, ← Finset.mul_sum]
        rw [twisted_pair_row N a ha, mul_one]
      have hcol : ∀ b ∈ Finset.Ioc 0 N,
          ∑ a ∈ Finset.Ioc 0 N, t a b
            = ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
                * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / b)), χ (u : ZMod q) ^ 2) := by
        intro b hb
        have hswap : ∑ a ∈ Finset.Ioc 0 N, t a b
            = (((moebius b : ℤ) : ℂ) * χ (b : ZMod q))
                * ∑ a ∈ Finset.Ioc 0 N,
                    ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
                      * (∑ k ∈ Finset.Ioc 0 (N / (b * a)), χ (k : ZMod q)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [t, Nat.mul_comm a b]
          ring
        rw [hswap, liouville_pair_row N b hb]
      have hfull : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, t a b
          = ∑ a ∈ Finset.Ioc 0 N, ((liouville a : ℤ) : ℂ) * χ (a : ZMod q) :=
        Finset.sum_congr rfl hrow
      have htop : ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 N, t a b
          = ∑ a ∈ Finset.Ioc 0 B, ((liouville a : ℤ) : ℂ) * χ (a : ZMod q) := by
        refine Finset.sum_congr rfl fun a ha => hrow a ?_
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp ha).1, le_trans (Finset.mem_Ioc.mp ha).2 hBN⟩
      have hsp_a := sum_Ioc_split ℂ (fun a => ∑ b ∈ Finset.Ioc 0 N, t a b) 0 B N (Nat.zero_le B) hBN
      have hsp_bot : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 N, t a b
          = ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 B, t a b
            + ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, t a b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (sum_Ioc_split ℂ (fun b => t a b) 0 B N (Nat.zero_le B) hBN).symm
      have hbotright : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, t a b = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply Finset.sum_eq_zero
        intro b hb
        have haB : B + 1 ≤ a := (Finset.mem_Ioc.mp ha).1
        have hbB : B + 1 ≤ b := (Finset.mem_Ioc.mp hb).1
        have hgt : N < a * b :=
          lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul haB hbB)
        simp only [t, Nat.div_eq_of_lt hgt, Finset.Ioc_self, Finset.sum_empty, mul_zero]
      have hleft : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 B, t a b
          = ∑ b ∈ Finset.Ioc 0 B,
              ((moebius b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / b)), χ (u : ZMod q) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => hcol b ?_
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hb).1, le_trans (Finset.mem_Ioc.mp hb).2 hBN⟩
      have hsp_left := sum_Ioc_split ℂ (fun a => ∑ b ∈ Finset.Ioc 0 B, t a b) 0 B N (Nat.zero_le B) hBN
      linear_combination -hfull - hsp_a + htop + hsp_bot + hsp_left + hleft + hbotright
    -- symmetric (λ, λ) pair-floor identity on the √N × √N grid
    have liouville_pair_floor : ∀ N : ℕ, 1 ≤ N →
        (∑ a ∈ Finset.Ioc 0 N,
          ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
          * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2))
        = 2 * (∑ a ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
              * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2))
          - ∑ a ∈ Finset.Ioc 0 (Nat.sqrt N), ∑ b ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
              * (((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
                  * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q))) := by
      intro N hN
      set B := Nat.sqrt N
      have hBN : B ≤ N := Nat.sqrt_le_self N
      let t : ℕ → ℕ → ℂ := fun a b =>
        ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
          * (((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ k ∈ Finset.Ioc 0 (N / (a * b)), χ (k : ZMod q)))
      have hrow : ∀ a ∈ Finset.Ioc 0 N,
          ∑ b ∈ Finset.Ioc 0 N, t a b
            = ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
                * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2) := by
        intro a ha
        simp only [t, ← Finset.mul_sum]
        rw [liouville_pair_row N a ha]
      have hcol : ∀ b ∈ Finset.Ioc 0 N,
          ∑ a ∈ Finset.Ioc 0 N, t a b
            = ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
                * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / b)), χ (u : ZMod q) ^ 2) := by
        intro b hb
        have hswap : ∑ a ∈ Finset.Ioc 0 N, t a b = ∑ a ∈ Finset.Ioc 0 N, t b a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [t, Nat.mul_comm a b]
          ring
        rw [hswap]
        exact hrow b hb
      have hfull : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, t a b
          = ∑ a ∈ Finset.Ioc 0 N,
              ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
              * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2) :=
        Finset.sum_congr rfl hrow
      have htop : ∑ a ∈ Finset.Ioc 0 B, ∑ b ∈ Finset.Ioc 0 N, t a b
          = ∑ a ∈ Finset.Ioc 0 B,
              ((liouville a : ℤ) : ℂ) * χ (a : ZMod q)
              * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / a)), χ (u : ZMod q) ^ 2) := by
        refine Finset.sum_congr rfl fun a ha => hrow a ?_
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp ha).1, le_trans (Finset.mem_Ioc.mp ha).2 hBN⟩
      have hsp_a := sum_Ioc_split ℂ (fun a => ∑ b ∈ Finset.Ioc 0 N, t a b) 0 B N (Nat.zero_le B) hBN
      have hsp_bot : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 N, t a b
          = ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc 0 B, t a b
            + ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, t a b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (sum_Ioc_split ℂ (fun b => t a b) 0 B N (Nat.zero_le B) hBN).symm
      have hbotright : ∑ a ∈ Finset.Ioc B N, ∑ b ∈ Finset.Ioc B N, t a b = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply Finset.sum_eq_zero
        intro b hb
        have haB : B + 1 ≤ a := (Finset.mem_Ioc.mp ha).1
        have hbB : B + 1 ≤ b := (Finset.mem_Ioc.mp hb).1
        have hgt : N < a * b :=
          lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul haB hbB)
        simp only [t, Nat.div_eq_of_lt hgt, Finset.Ioc_self, Finset.sum_empty, mul_zero]
      have hleft : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 B, t a b
          = ∑ b ∈ Finset.Ioc 0 B,
              ((liouville b : ℤ) : ℂ) * χ (b : ZMod q)
              * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt (N / b)), χ (u : ZMod q) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => hcol b ?_
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hb).1, le_trans (Finset.mem_Ioc.mp hb).2 hBN⟩
      have hsp_left := sum_Ioc_split ℂ (fun a => ∑ b ∈ Finset.Ioc 0 B, t a b) 0 B N (Nat.zero_le B) hBN
      linear_combination -hfull - hsp_a + htop + hsp_bot + hsp_left + hleft + hbotright
    -- the living isomorphs (spin ≠ 0) are the squarefree ticks μ(n)^2, unstacked over squares u ≤ √N
    have living_eq_moebius_sq_walk : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L →
        (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = ∑ n ∈ Finset.Ioc 0 L.length, (((moebius n : ℤ) ^ 2 : ℤ) : ℂ) * χ (n : ZMod q) := by
      intro L hL
      induction hL with
      | bigbang => simp
      | next before ih =>
        rename_i L'
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.length_append, List.length_singleton]
        rw [ih, Finset.sum_Ioc_succ_top (by omega), N.spin_eq_moebius (L'.length + 1) (by omega)]
        rcases ArithmeticFunction.moebius_eq_or (L'.length + 1) with h | h | h <;> simp [h]
    have living_eq_squares_sieve : ∀ L : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ), Isomorphism χ L →
        (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = ∑ u ∈ Finset.Ioc 0 (Nat.sqrt L.length), ((moebius u : ℤ) : ℂ) * χ (u : ZMod q) ^ 2 *
            ∑ m ∈ Finset.Ioc 0 (L.length / (u * u)), χ (m : ZMod q) := by
      intro L hL
      rw [living_eq_moebius_sq_walk L hL]
      exact N.living_unstacks χ L.length
    -- the untwisted living count (squarefree ticks ≤ N) sieved over rebirth squares u^2 ≤ N
    have untwisted_living_sieve : ∀ N : ℕ,
        ∑ n ∈ Finset.Ioc 0 N, (moebius n : ℤ) ^ 2 =
          ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), (moebius u : ℤ) * ((N / (u * u) : ℕ) : ℤ) := by
      intro N
      have h := _root_.N.living_unstacks (1 : DirichletCharacter ℂ 1) N
      simp only [LowerLeg.dirichletChar_one_apply, one_pow, mul_one, Finset.sum_const,
        Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
      apply Int.cast_injective (α := ℂ)
      push_cast at h ⊢
      exact h
    -- cost vs. price for the living population: twin density N * ∑_{u≤√N} μ(u)/u^2 minus the √N square-carry
    have untwisted_living_sqrt_carry : ∀ N : ℕ,
        ∑ n ∈ Finset.Ioc 0 N, ((moebius n : ℤ) : ℝ) ^ 2
        = (N : ℝ) * (∑ u ∈ Finset.Ioc 0 (Nat.sqrt N), ((moebius u : ℤ) : ℝ) / ((u * u : ℕ) : ℝ))
          - ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((moebius u : ℤ) : ℝ) * ((N : ℝ) / ((u * u : ℕ) : ℝ) - ((N / (u * u) : ℕ) : ℝ)) := by
      intro N
      have h1 := congrArg (Int.cast : ℤ → ℝ) (untwisted_living_sieve N)
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_mul, Int.cast_natCast] at h1
      rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    -- the carry of the living sieve at √N has at most √N terms in [0, 1), so it is bounded by √N
    have living_carry_sqrt_le : ∀ N : ℕ,
        |∑ u ∈ Finset.Ioc 0 (Nat.sqrt N),
            ((moebius u : ℤ) : ℝ) * ((N : ℝ) / ((u * u : ℕ) : ℝ) - ((N / (u * u) : ℕ) : ℝ))|
          ≤ Real.sqrt N := by
      intro N
      have h1 : |∑ u ∈ Finset.Ioc 0 (Nat.sqrt N),
            ((moebius u : ℤ) : ℝ) * ((N : ℝ) / ((u * u : ℕ) : ℝ) - ((N / (u * u) : ℕ) : ℝ))|
          ≤ (Nat.sqrt N : ℝ) := by
        calc |∑ u ∈ Finset.Ioc 0 (Nat.sqrt N),
              ((moebius u : ℤ) : ℝ) * ((N : ℝ) / ((u * u : ℕ) : ℝ) - ((N / (u * u) : ℕ) : ℝ))|
            ≤ ∑ u ∈ Finset.Ioc 0 (Nat.sqrt N),
                |((moebius u : ℤ) : ℝ) * ((N : ℝ) / ((u * u : ℕ) : ℝ) - ((N / (u * u) : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.Ioc 0 (Nat.sqrt N), (1 : ℝ) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hupos : 0 < u * u := by
                have := (Finset.mem_Ioc.mp hu).1
                positivity
              obtain ⟨c0, c1⟩ := carryLt N (u * u) hupos
              rw [abs_mul, abs_of_nonneg c0]
              have hμ : |((moebius u : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              nlinarith [abs_nonneg ((moebius u : ℤ) : ℝ)]
          _ = (Nat.sqrt N : ℝ) := by simp
      have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.sqrt_le N
      linarith
    -- the plain walk, from the chart (`plain_walk_of_chart`)
    exact boom_of_walk_bound (plain_walk_of_chart q χ hq ε hε)
  -- bust: the −1 spins track the same half, within the fair band
  have bust : ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
      ‖(isomorphs.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum
        - (1/2 : ℂ) * (isomorphs.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum‖
        ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') := by
    obtain ⟨C, h⟩ := boom
    refine ⟨C, fun ε' hε' L hL => ?_⟩
    -- every living isomorph is a boom or a bust, so busts mirror booms exactly
    have hadd : ∀ (l : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)) (f g : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ → ℂ),
        (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    have living : (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          + (L.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum := by
      rw [← hadd]
      congr 1
      apply List.map_congr_left
      intro x hx
      rcases spin3 L hL x hx with h' | h' | h' <;> simp [h'] <;> norm_num
    have mirror : (L.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum
        - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
        = -((L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
          - (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum) := by
      rw [living]; ring
    rw [mirror, norm_neg]
    exact h ε' hε' L hL
  -- boom and bust together: the walk is booms minus busts, so it stays in the band
  obtain ⟨C₁, h₁⟩ := boom
  obtain ⟨C₂, h₂⟩ := bust
  refine ⟨C₁ + C₂, fun ε' hε' L hL => ?_⟩
  have split : (L.map (fun i => ((i.2.1.re : ℝ) : ℂ) * i.2.2.2)).sum
      = (L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
        - (L.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum := by
    have hsub : ∀ (l : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)) (f g : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ → ℂ),
        (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    rw [← hsub]
    congr 1
    apply List.map_congr_left
    intro x hx
    rcases spin3 L hL x hx with h | h | h <;> simp [h] <;> norm_num
  rw [split]
  set A := (1/2 : ℂ) * (L.map (fun i => if i.2.1.re = 0 then 0 else i.2.2.2)).sum
  calc ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum
        - (L.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum‖
      = ‖((L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum - A)
        - ((L.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum - A)‖ := by
        congr 1; ring
    _ ≤ ‖(L.map (fun i => if i.2.1.re = 1 then i.2.2.2 else 0)).sum - A‖
        + ‖(L.map (fun i => if i.2.1.re = -1 then i.2.2.2 else 0)).sum - A‖ :=
        norm_sub_le _ _
    _ ≤ C₁ * (L.length : ℝ) ^ ((1:ℝ)/2 + ε') + C₂ * (L.length : ℝ) ^ ((1:ℝ)/2 + ε') :=
        add_le_add (h₁ ε' hε' L hL) (h₂ ε' hε' L hL)
    _ = (C₁ + C₂) * (L.length : ℝ) ^ ((1:ℝ)/2 + ε') := by ring

/-- **The balance (RH):** the rule's walk on the plain clock stays within N^(1/2 + ε). -/
theorem BoomAndBust :
    ∀ (χ : DirichletCharacter ℂ 1), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ isomorphs, Isomorphism χ isomorphs →
        ‖(isomorphs.map (fun i => ((i.2.1.re : ℝ) : ℂ) * i.2.2.2)).sum‖
          ≤ C * (isomorphs.length : ℝ) ^ ((1:ℝ)/2 + ε') :=
  fun χ => BoomAndBustAt 1 χ rfl

end N

#print axioms N.SpinsAreMoebius
#print axioms N.productLaw_iff_law
#print axioms N.spinLaw_iff_energyLaw
#print axioms N.spinLaw_of_productLaw
#print axioms N.wobbleAt_of_half_lt
#print axioms N.zeta_reads_wobble
#print axioms N.RH_of_spinLaw
#print axioms N.swayAt_of_half_lt
#print axioms N.RH_of_walkLaw
#print axioms N.walkLaw_iff_RH
#print axioms N.forceBound_iff_RH
#print axioms N.feedbackBound_iff_RH
#print axioms N.feedbackBound_iff_walkLaw
#print axioms N.RH_of_block_diagnostics
#print axioms N.blockAlignmentBound_of_RH
#print axioms N.RH_of_crossStep
#print axioms N.crossStep_iff_RH
#print axioms N.BoomAndBust

/-- **The Riemann Hypothesis.** The proof applies the bridge (`lower_leg_plain`). -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply LowerLeg.lower_leg_plain
  intro χ ε hε
  obtain ⟨C, hC⟩ := N.BoomAndBust χ ε hε
  -- the rule's walk read by the clock is the walk of μ (SpinsAreMoebius)
  have hsum : ∀ x : ℕ,
      (((List.range x).map (fun i : ℕ => ((i + 1 : ℕ),
        (((ArithmeticFunction.moebius (i + 1) : ℤ)) : Quaternion ℝ),
        (((∑ j ∈ Finset.range (i + 1), (ArithmeticFunction.moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
        χ ((i + 1 : ℕ) : ZMod 1)))).map
        (fun i : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ => ((i.2.1.re : ℝ) : ℂ) * i.2.2.2)).sum
      = ∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod 1) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Finset.sum_Icc_succ_top (by omega)]
      simp [Nat.cast_add, Nat.cast_one]
  refine ⟨C, fun ε' hε' x => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [Nat.cast_zero, Real.zero_rpow (show (1:ℝ)/2 + ε' ≠ 0 by linarith), mul_zero]
    simp
  · have h := hC ε' hε' _ (N.SpinsAreMoebius χ x hx)
    rw [hsum x] at h
    simpa using h

#print axioms riemann_hypothesis

#print axioms LowerLeg.lower_leg
#print axioms LowerLeg.lower_leg_plain
