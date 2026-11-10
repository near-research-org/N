import PrimeNumberTheoremAnd.IEANTN.Kadiri
import KadiriFilter

/-!
# Step (ii) of `Kadiri.kadiri_thm_3_1_q1`: the limit of `I(T)` assembled from the pieces

This file discharges the `have lim_I_from_pieces` placeholder in the proof of
`Kadiri.kadiri_thm_3_1_q1` (Kadiri.lean, around line 1432). The two horizontal-edge limits
(`kadiri_thm_3_1_q1_top_horizontal_vanishes`, `..._bot_horizontal_vanishes`, still unproved in
the sources) are taken as the hypotheses `htop` and `hbot`.

* `lim_I_from_pieces'` works along any filter `L ≤ atTop` that eventually avoids the zero
  ordinates (`hL_noz`). This is needed because the rectangle decomposition
  `kadiri_thm_3_1_q1_eq_12` only holds for `T > 0` with no zero of `ζ` at height `±T`.
  The other limits (eq. 13, 14, 15 and the truncated zero sum) hold along `atTop` and
  restrict to `L`.
* `lim_I_from_pieces_atTop'` has the exact `atTop` statement of the placeholder. It takes
  `L := atTopOffOrdinates` (from `KadiriFilter`, which is `NeBot`) and identifies the limit
  with the one from `kadiri_thm_3_1_q1_eq_11`.

About the zero sum: in eq. (12) the truncated sum is
`riemannZeta.zeroes_sum (.Ioo 0 1) (.Ioo (-T) T) (fun ρ ↦ Φ (-ρ))`. It ranges over the zeros
with `0 < Re ρ < 1` and `|Im ρ| < T`, and each zero is weighted by `riemannZeta.order`. This is
the same weighting as the full sum `riemannZeta.zeroes_sum (.Ioo 0 1) .univ`. The summability
hypothesis `hΦ_sum` is about these weighted terms (`Φ (-ρ) = ∫ φ y e^{ρ y} dy`), so dominated
convergence over the index type `ℂ` turns the truncated sum into the full one.
-/

namespace Kadiri

open MeasureTheory Complex
open ArithmeticFunction hiding log
open Filter
open scoped Topology

/-- The truncated non-trivial zero sum over `|Im ρ| < T` tends to the full one as `T → ∞`,
when the full (order-weighted) family is summable. -/
private lemma stepII_tendsto_zeroes_sum_truncated {g : ℂ → ℂ}
    (hg : Summable (fun ρ : riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) ↦
      g ρ.val * (riemannZeta.order ρ.val : ℂ))) :
    Tendsto (fun T : ℝ ↦ riemannZeta.zeroes_sum (.Ioo 0 1) (.Ioo (-T) T) g) atTop
      (𝓝 (riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) g)) := by
  let h : ℂ → ℂ := fun z ↦ g z * (riemannZeta.order z : ℂ)
  have hsub : ∀ J : Set ℝ, riemannZeta.zeroes_sum (.Ioo 0 1) J g =
      ∑' z : ℂ, (riemannZeta.zeroes_rect (.Ioo 0 1) J).indicator h z :=
    fun J ↦ tsum_subtype (riemannZeta.zeroes_rect (.Ioo 0 1) J) h
  simp only [hsub]
  have hZsum : Summable ((riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ)).indicator h) :=
    summable_subtype_iff_indicator.mp hg
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun z ↦ ‖(riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ)).indicator h z‖)
    (summable_norm_iff.mpr hZsum) (fun z ↦ ?_) (Eventually.of_forall fun T z ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |z.im|] with T hT
    have hmem : z ∈ riemannZeta.zeroes_rect (.Ioo 0 1) (.Ioo (-T) T) ↔
        z ∈ riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) := by
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨h1, Set.mem_univ _, h3⟩
      · rintro ⟨h1, _, h3⟩
        exact ⟨h1, ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩, h3⟩
    by_cases hz : z ∈ riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.2 hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.1 hz)]
  · have hsubset : riemannZeta.zeroes_rect (.Ioo 0 1) (.Ioo (-T) T) ⊆
        riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) :=
      fun w hw ↦ ⟨hw.1, Set.mem_univ _, hw.2.2⟩
    exact norm_indicator_le_of_subset hsubset h z

/-- Step (ii) of the proof of `kadiri_thm_3_1_q1`, along a filter `L ≤ atTop` that eventually
avoids the zero ordinates: `I(T)` tends to the assembled right-hand side. The two horizontal
edge integrals are assumed to tend to `0` along `L` (`htop`, `hbot`). -/
theorem lim_I_from_pieces' {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    {b : ℝ} (hb : 0 < b)
    (hφ_decay : (fun x : ℝ ↦ φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hΦ_sum : Summable (fun ρ : riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) ↦
      (∫ y, φ y * exp (ρ.val * (y : ℂ)) ∂volume) *
        (riemannZeta.order ρ.val : ℂ)))
    (hΓ_int : MeasureTheory.Integrable (fun t : ℝ ↦
      ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
        ∫ y, φ y * exp ((1 / 2 + (t : ℂ) * I) * (y : ℂ)) ∂volume))
    {a : ℝ} (ha : 0 < a) (hab : a < b) (ha1 : a < 1)
    {L : Filter ℝ} (hL : L ≤ atTop)
    (hL_noz : ∀ᶠ T in L, ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T)
    (htop :
      let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
      Filter.Tendsto
        (fun T : ℝ ↦
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ∫ σ in Set.Ioo (-a) (1 + a),
              (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
                  riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
                Φ (-((σ : ℂ) + (T : ℂ) * I)))
        L (nhds 0))
    (hbot :
      let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
      Filter.Tendsto
        (fun T : ℝ ↦
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ∫ σ in Set.Ioo (-a) (1 + a),
              (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
                  riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
        L (nhds 0)) :
    let Φ : ℂ → ℂ := fun z ↦ ∫ y, φ y * exp (-z * (y : ℂ)) ∂volume
    Filter.Tendsto (fun T : ℝ ↦ kadiri_thm_3_1_q1_I φ a T) L
      (nhds
        (φ 0 * ((-Real.log Real.pi : ℝ) : ℂ)
        + (-∑' n : ℕ, ((Λ n : ℂ) / (n : ℂ)) * φ (-Real.log n))
        + (Φ 0
          + (1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
                  Φ (-(1 / 2 + (t : ℂ) * I)))
        + Φ (-1)
        - riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ Φ (-ρ)))) := by
  intro Φ
  -- The limits of `I₁, I₂, I₃` (eqs. 13, 14, 15), restricted from `atTop` to `L`.
  have h13 : Tendsto (fun T : ℝ ↦ kadiri_thm_3_1_q1_I_1 φ a T) L
      (𝓝 (φ 0 * ((-Real.log Real.pi : ℝ) : ℂ))) :=
    Tendsto.mono_left (kadiri_thm_3_1_q1_eq_13 hφ hb hφ_decay hφ'_decay ha hab ha1) hL
  have h14 : Tendsto (fun T : ℝ ↦ kadiri_thm_3_1_q1_I_2 φ a T) L
      (𝓝 (-∑' n : ℕ, ((Λ n : ℂ) / (n : ℂ)) * φ (-Real.log n))) :=
    Tendsto.mono_left (kadiri_thm_3_1_q1_eq_14 hφ hb hφ_decay hφ'_decay ha hab ha1) hL
  have h15 : Tendsto (fun T : ℝ ↦ kadiri_thm_3_1_q1_I_3 φ a T) L
      (𝓝 (Φ 0 + (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) * Φ (-(1 / 2 + (t : ℂ) * I)))) :=
    Tendsto.mono_left (kadiri_thm_3_1_q1_eq_15 hφ hb hφ_decay hφ'_decay ha hab ha1 hΓ_int) hL
  -- The two horizontal edges.
  have htop' : Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ) * I)) *
      ∫ σ in Set.Ioo (-a) (1 + a),
        (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
          Φ (-((σ : ℂ) + (T : ℂ) * I))) L (𝓝 0) := htop
  have hbot' : Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ) * I)) *
      ∫ σ in Set.Ioo (-a) (1 + a),
        (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
            riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I))) L (𝓝 0) := hbot
  -- The truncated zero sum tends to the full one (`Φ (-ρ) = ∫ φ y e^{ρ y} dy`).
  have hS : Tendsto
      (fun T : ℝ ↦ riemannZeta.zeroes_sum (.Ioo 0 1) (.Ioo (-T) T) (fun ρ ↦ Φ (-ρ))) L
      (𝓝 (riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ Φ (-ρ)))) :=
    Tendsto.mono_left (stepII_tendsto_zeroes_sum_truncated (g := fun ρ ↦ Φ (-ρ))
      (by simpa only [Φ, neg_neg] using hΦ_sum)) hL
  -- Assemble the limit of the right-hand side of eq. (12).
  have hlim := ((((((h13.add h14).add h15).add htop').sub hbot').add_const (Φ (-1))).sub hS)
  simp only [add_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  -- Eventually along `L`, `T > 0` avoids the zero ordinates, so eq. (12) applies.
  filter_upwards [hL_noz, hL (eventually_gt_atTop 0)] with T hT_noz hT
  have h12 : kadiri_thm_3_1_q1_I φ a T =
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in Set.Ioo (-T) T,
          (-deriv riemannZeta (((-a : ℝ) : ℂ) + (t : ℂ) * I) /
              riemannZeta (((-a : ℝ) : ℂ) + (t : ℂ) * I)) *
            Φ (-(((-a : ℝ) : ℂ) + (t : ℂ) * I)))
      + (1 / (2 * (Real.pi : ℂ) * I)) *
        (∫ σ in Set.Ioo (-a) (1 + a),
          (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
              riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
            Φ (-((σ : ℂ) + (T : ℂ) * I)))
      - (1 / (2 * (Real.pi : ℂ) * I)) *
        (∫ σ in Set.Ioo (-a) (1 + a),
          (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
              riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) *
            Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
      + Φ (-1)
      - riemannZeta.zeroes_sum (.Ioo 0 1) (.Ioo (-T) T) (fun ρ ↦ Φ (-ρ)) :=
    kadiri_thm_3_1_q1_eq_12 hφ hb hφ_decay hφ'_decay ha hab ha1 hT hT_noz
  have hJ : (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in Set.Ioo (-T) T,
          (-deriv riemannZeta (((-a : ℝ) : ℂ) + (t : ℂ) * I) /
              riemannZeta (((-a : ℝ) : ℂ) + (t : ℂ) * I)) *
            Φ (-(((-a : ℝ) : ℂ) + (t : ℂ) * I))) =
      kadiri_thm_3_1_q1_I_1 φ a T + kadiri_thm_3_1_q1_I_2 φ a T
        + kadiri_thm_3_1_q1_I_3 φ a T :=
    kadiri_thm_3_1_q1_shifted_eq_I123 hφ hb hφ_decay hφ'_decay ha hab ha1 T
  rw [h12, hJ]

/-- Step (ii) with the exact `atTop` statement of the `lim_I_from_pieces` placeholder, from the
two horizontal-edge limits along `atTop` (the conclusions of
`kadiri_thm_3_1_q1_top_horizontal_vanishes` / `..._bot_horizontal_vanishes`). Along
`atTopOffOrdinates` the limit is given by `lim_I_from_pieces'`. That filter is `NeBot`, so this
limit equals the `atTop` limit from `kadiri_thm_3_1_q1_eq_11`. -/
theorem lim_I_from_pieces_atTop' {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    {b : ℝ} (hb : 0 < b)
    (hφ_decay : (fun x : ℝ ↦ φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hΦ_sum : Summable (fun ρ : riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) ↦
      (∫ y, φ y * exp (ρ.val * (y : ℂ)) ∂volume) *
        (riemannZeta.order ρ.val : ℂ)))
    (hΓ_int : MeasureTheory.Integrable (fun t : ℝ ↦
      ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
        ∫ y, φ y * exp ((1 / 2 + (t : ℂ) * I) * (y : ℂ)) ∂volume))
    {a : ℝ} (ha : 0 < a) (hab : a < b) (ha1 : a < 1)
    (htop :
      let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
      Filter.Tendsto
        (fun T : ℝ ↦
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ∫ σ in Set.Ioo (-a) (1 + a),
              (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
                  riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
                Φ (-((σ : ℂ) + (T : ℂ) * I)))
        Filter.atTop (nhds 0))
    (hbot :
      let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
      Filter.Tendsto
        (fun T : ℝ ↦
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ∫ σ in Set.Ioo (-a) (1 + a),
              (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
                  riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
        Filter.atTop (nhds 0)) :
    let Φ : ℂ → ℂ := fun z ↦ ∫ y, φ y * exp (-z * (y : ℂ)) ∂volume
    Filter.Tendsto (fun T : ℝ ↦ kadiri_thm_3_1_q1_I φ a T) Filter.atTop
      (nhds
        (φ 0 * ((-Real.log Real.pi : ℝ) : ℂ)
        + (-∑' n : ℕ, ((Λ n : ℂ) / (n : ℂ)) * φ (-Real.log n))
        + (Φ 0
          + (1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
                  Φ (-(1 / 2 + (t : ℂ) * I)))
        + Φ (-1)
        - riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ Φ (-ρ)))) := by
  have h11 := kadiri_thm_3_1_q1_eq_11 hφ hb hφ_decay hφ'_decay ha hab ha1
  have hoff := lim_I_from_pieces' hφ hb hφ_decay hφ'_decay hΦ_sum hΓ_int ha hab ha1
    atTopOffOrdinates_le_atTop eventually_offOrdinates
    (Tendsto.mono_left htop atTopOffOrdinates_le_atTop)
    (Tendsto.mono_left hbot atTopOffOrdinates_le_atTop)
  have heq := tendsto_nhds_unique (Tendsto.mono_left h11 atTopOffOrdinates_le_atTop) hoff
  rw [heq] at h11
  exact h11

end Kadiri

#print axioms Kadiri.lim_I_from_pieces'
#print axioms Kadiri.lim_I_from_pieces_atTop'
