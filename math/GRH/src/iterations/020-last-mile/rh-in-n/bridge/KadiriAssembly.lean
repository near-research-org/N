import KadiriStepII
import KadiriEdges

namespace Kadiri

open MeasureTheory Complex
open ArithmeticFunction hiding log
open Filter
open scoped Topology

/-- Kadiri's explicit formula for zeta, using the proved horizontal-edge estimates.
The order-weighted zero sum is assumed summable and the gamma integral integrable, as in
the original statement. -/
theorem kadiri_thm_3_1_q1_proved {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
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
        ∫ y, φ y * exp ((1 / 2 + (t : ℂ) * I) * (y : ℂ)) ∂volume)) :
    let Φ : ℂ → ℂ := fun z ↦ ∫ y, φ y * exp (-z * (y : ℂ)) ∂volume
    (∑' n : ℕ, (Λ n : ℂ) * φ (Real.log n)) =
      Φ (-1) + Φ 0
        - riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ Φ (-ρ))
        - φ 0 * ((Real.log Real.pi : ℝ) : ℂ)
        - ∑' n : ℕ, ((Λ n : ℂ) / (n : ℂ)) * φ (-Real.log n)
        + (1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ,
              ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
                Φ (-(1 / 2 + (t : ℂ) * I)) := by
  intro Φ
  have hbmin1 : 0 < min b 1 := lt_min hb one_pos
  set a : ℝ := min b 1 / 2 with ha_def
  have ha_pos : 0 < a := by rw [ha_def]; linarith
  have ha_lt_b : a < b := by
    rw [ha_def]
    have h : min b 1 ≤ b := min_le_left b 1
    linarith
  have ha_lt_1 : a < 1 := by
    rw [ha_def]
    have h : min b 1 ≤ 1 := min_le_right b 1
    linarith
  have heq11 :=
    kadiri_thm_3_1_q1_eq_11 hφ hb hφ_decay hφ'_decay ha_pos ha_lt_b ha_lt_1
  have htop :=
    top_horizontal_vanishes'
      hφ hb hφ_decay hφ'_decay ha_pos ha_lt_b ha_lt_1
  have hbot :=
    bot_horizontal_vanishes'
      hφ hb hφ_decay hφ'_decay ha_pos ha_lt_b ha_lt_1
  have lim_I_from_eq11 :
      Filter.Tendsto (fun T : ℝ ↦ kadiri_thm_3_1_q1_I φ a T) Filter.atTop
        (nhds (∑' n : ℕ, (Λ n : ℂ) * φ (Real.log n))) := heq11
  have lim_I_from_pieces :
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
          - riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ Φ (-ρ)))) :=
    lim_I_from_pieces_atTop' hφ hb hφ_decay hφ'_decay hΦ_sum hΓ_int
      ha_pos ha_lt_b ha_lt_1 htop hbot
  have heq := tendsto_nhds_unique lim_I_from_eq11 lim_I_from_pieces
  rw [heq]
  push_cast
  simp_rw [show ∀ (t : ℝ), (t : ℂ) * I = I * (t : ℂ) from fun _ => mul_comm _ _]
  ring

end Kadiri

#print axioms Kadiri.top_horizontal_vanishes'
#print axioms Kadiri.bot_horizontal_vanishes'
#print axioms Kadiri.lim_I_from_pieces_atTop'
#print axioms Kadiri.kadiri_thm_3_1_q1_proved
