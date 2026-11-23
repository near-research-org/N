import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

namespace N.Semilocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem deformation_energy (x a b : E) (r : ℝ)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖x‖ ^ 2) :
    ‖x - r • a‖ ^ 2 - (1 - r ^ 2) * ‖b‖ ^ 2 = ‖a - r • x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  rw [real_inner_comm a x, ← h]
  ring

theorem deformation_graph_bound (x a b : E) (r : ℝ)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖x‖ ^ 2) :
    (1 - r ^ 2) * ‖b‖ ^ 2 ≤ ‖x - r • a‖ ^ 2 := by
  have he := deformation_energy x a b r h
  nlinarith [sq_nonneg ‖a - r • x‖]

theorem projection_deformation_energy
    (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (U : E →ₗᵢ[ℝ] E) (x : E) (r : ℝ) :
    ‖x - r • H.starProjection (U x)‖ ^ 2 -
        (1 - r ^ 2) * ‖U x - H.starProjection (U x)‖ ^ 2 =
      ‖H.starProjection (U x) - r • x‖ ^ 2 := by
  apply deformation_energy
  have ho := H.starProjection_inner_eq_zero (U x) (H.starProjection (U x))
    (H.starProjection_apply_mem (U x))
  have hn := norm_add_sq_real (H.starProjection (U x)) (U x - H.starProjection (U x))
  rw [add_sub_cancel, U.norm_map, ← real_inner_comm, ho] at hn
  linarith

theorem projection_deformation_angle
    (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (U : E →ₗᵢ[ℝ] E) (x : E) (hx : x ∈ H) (r : ℝ) :
    ‖(x - r • U x) - H.starProjection (x - r • U x)‖ ^ 2 ≤
      r ^ 2 * ‖x - r • U x‖ ^ 2 := by
  have hpx : H.starProjection x = x := H.starProjection_eq_self_iff.mpr hx
  have hv : (x - r • U x) - H.starProjection (x - r • U x) =
      -r • (U x - H.starProjection (U x)) := by
    simp only [map_sub, map_smul, hpx, smul_sub, neg_smul]
    abel
  have he := projection_deformation_energy H U x r
  have hp : H.starProjection (x - r • U x) = x - r • H.starProjection (U x) := by
    simp only [map_sub, map_smul, hpx]
  have ho := H.starProjection_inner_eq_zero (x - r • U x)
    (H.starProjection (x - r • U x)) (H.starProjection_apply_mem _)
  have hn := norm_add_sq_real (H.starProjection (x - r • U x))
    ((x - r • U x) - H.starProjection (x - r • U x))
  rw [add_sub_cancel, ← real_inner_comm, ho, hv, hp] at hn
  rw [hv]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq] at hn ⊢
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖H.starProjection (U x) - r • x‖)]

theorem prime_deformation_angle
    (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (U : E →ₗᵢ[ℝ] E) (x : E) (hx : x ∈ H)
    (p : ℕ) (hp : p.Prime) :
    (p : ℝ) * ‖(x - (Real.sqrt p)⁻¹ • U x) -
      H.starProjection (x - (Real.sqrt p)⁻¹ • U x)‖ ^ 2 ≤
      ‖x - (Real.sqrt p)⁻¹ • U x‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (p : ℝ) * ((Real.sqrt p)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hp0.le, mul_inv_cancel₀ hp0.ne']
  have h := mul_le_mul_of_nonneg_left
    (projection_deformation_angle H U x hx (Real.sqrt p)⁻¹) hp0.le
  simpa only [← mul_assoc, hr, one_mul] using h

#print axioms deformation_energy
#print axioms deformation_graph_bound
#print axioms projection_deformation_energy
#print axioms projection_deformation_angle
#print axioms prime_deformation_angle

end N.Semilocal
