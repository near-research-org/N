import FTNSwayPDE

/-!
# The solved region of the sway PDE

Wherever `τ·t` exceeds one half, the sway integral is the classical inverse
`1/ζ` read at `point t u` and divided by `point t u`, and the PDE of
`FTNSwayPDE` already holds there. Nothing here assumes RH: this region is
solved, so it is not part of the gap.
-/
namespace FTNSolvedRegion
open FTNInverseExtensionAudit

/-- In the region `1/2 < τ·t` the amount `t` is positive. -/
theorem pos_of_half_lt {t : ℝ} (ht : (1 : ℝ) / 2 < N.τ * t) : 0 < t := by
  by_contra h
  have h' : t ≤ 0 := not_lt.mp h
  have h'' : N.τ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos FTNSwayPDE.tau_pos.le h'
  linarith

/-- In the region `1/2 < τ·t` the bridge point sits to the right of one. -/
theorem one_lt_point_re {t : ℝ} (ht : (1 : ℝ) / 2 < N.τ * t) (u : ℝ) :
    1 < (FTNSwayPDE.point t u).re := by
  simp only [FTNSwayPDE.point]
  linarith

/-- To the right of one the bridge's transform is the inverse of zeta. -/
theorem nativeTransform_eq_inverse {s : ℂ} (hs : 1 < s.re) :
    nativeTransform s = (riemannZeta s)⁻¹ :=
  eq_inv_of_mul_eq_one_right (native_inverse_on_initial_domain hs)

/-- **The integral in the solved region.** Wherever `τ·t` exceeds one half the
sway integral is `1/ζ` at the bridge point, divided by the bridge point. -/
theorem swayIntegral_eq_inverse {t : ℝ} (ht : (1:ℝ)/2 < N.τ * t) (u : ℝ) : FTNSwayPDE.swayIntegral t u = (riemannZeta (FTNSwayPDE.point t u))⁻¹ / FTNSwayPDE.point t u := by
  rw [FTNSwayPDE.swayIntegral_eq (pos_of_half_lt ht).le u,
    nativeTransform_eq_inverse (one_lt_point_re ht u)]

/-- **The PDE in the solved region.** Wherever `τ·t` exceeds one half the PDE
holds, with no hypothesis. -/
theorem pdeAt_of_half_lt (t u : ℝ) (ht : (1:ℝ)/2 < N.τ * t) : FTNSwayPDE.PDEAt t u := by
  have hre : 1 < (FTNSwayPDE.point t u).re := one_lt_point_re ht u
  have hz1 : FTNSwayPDE.point t u ≠ 1 := by
    intro h
    rw [h] at hre
    simp at hre
  have hz0 : FTNSwayPDE.point t u ≠ 0 := FTNSwayPDE.point_ne_zero (pos_of_half_lt ht).le u
  have hζ : riemannZeta (FTNSwayPDE.point t u) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hinv : DifferentiableAt ℂ (fun z : ℂ => (riemannZeta z)⁻¹) (FTNSwayPDE.point t u) :=
    (differentiableAt_riemannZeta hz1).inv hζ
  have hK : DifferentiableAt ℂ (fun z : ℂ => (riemannZeta z)⁻¹ / z) (FTNSwayPDE.point t u) :=
    hinv.div differentiableAt_id hz0
  have hopen : IsOpen {p : ℝ × ℝ | (1 : ℝ) / 2 < N.τ * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hmem : (t, u) ∈ {p : ℝ × ℝ | (1 : ℝ) / 2 < N.τ * p.1} := ht
  refine FTNSwayPDE.pdeAt_of_differentiableAt hK ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact swayIntegral_eq_inverse hp p.2

end FTNSolvedRegion
#print axioms FTNSolvedRegion.swayIntegral_eq_inverse
#print axioms FTNSolvedRegion.pdeAt_of_half_lt
