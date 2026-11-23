import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Tactic

open MeasureTheory

namespace N.Semilocal

noncomputable def commonPolePhase (t : ℝ) : ℂ :=
  (⟨t, 1 / 2⟩ : ℂ) / star (⟨t, 1 / 2⟩ : ℂ)

theorem norm_commonPolePhase (t : ℝ) : ‖commonPolePhase t‖ = 1 := by
  have hz : (⟨t, 1 / 2⟩ : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  simp only [commonPolePhase, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr hz)

theorem phase_density_invariant {ι : Type*} (b : ι → ℝ → ℂ)
    (phase : ℝ → ℂ) (hphase : ∀ t, ‖phase t‖ = 1) (t : ℝ) :
    (∑' i, ‖phase t * b i t‖ ^ 2) = ∑' i, ‖b i t‖ ^ 2 := by
  simp only [norm_mul, hphase t, one_mul]

theorem commonPole_density_invariant {ι : Type*} (b : ι → ℝ → ℂ)
    (m : ℕ) (t : ℝ) :
    (∑' i, ‖commonPolePhase t ^ m * b i t‖ ^ 2) =
      ∑' i, ‖b i t‖ ^ 2 := by
  apply phase_density_invariant b (fun t => commonPolePhase t ^ m)
  intro t
  simp [norm_commonPolePhase]

theorem phase_weighted_density_invariant {ι : Type*} (b : ι → ℝ → ℂ)
    (w : ℝ → ℝ) (phase : ℝ → ℂ) (hphase : ∀ t, ‖phase t‖ = 1)
    (μ : Measure ℝ) :
    (∫ t, w t * (∑' i, ‖phase t * b i t‖ ^ 2) ∂μ) =
      ∫ t, w t * (∑' i, ‖b i t‖ ^ 2) ∂μ := by
  simp only [phase_density_invariant b phase hphase]

theorem phase_weighted_positive_trace_invariant {ι : Type*}
    (b : ι → ℝ → ℂ) (w : ℝ → ENNReal)
    (phase : ℝ → ℂ) (hphase : ∀ t, ‖phase t‖ = 1) (μ : Measure ℝ) :
    (∑' i, ∫⁻ t, w t * ENNReal.ofReal (‖phase t * b i t‖ ^ 2) ∂μ) =
      ∑' i, ∫⁻ t, w t * ENNReal.ofReal (‖b i t‖ ^ 2) ∂μ := by
  simp only [norm_mul, hphase, one_mul]

section Subspaces

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem phase_kernel_inclusion (A B : Submodule ℂ E) (U : E →ₗ[ℂ] E)
    (hA : A.map U ≤ A) :
    (A ⊓ B).map U ≤ A ⊓ B.map U := by
  apply le_inf
  · exact (Submodule.map_mono inf_le_left).trans hA
  · exact Submodule.map_mono inf_le_right

theorem phase_kernel_intersection (A B : Submodule ℂ E) (U : E →ₗ[ℂ] E)
    (hU : Function.Injective U) (hA : A.map U ≤ A) :
    (A ⊓ B.map U) ⊓ A.map U = (A ⊓ B).map U := by
  ext x
  constructor
  · rintro ⟨⟨_, hxB⟩, hxA⟩
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hxA
    obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp hxB
    have hba : b = a := hU hab
    subst b
    exact Submodule.mem_map.mpr ⟨a, ⟨ha, hb⟩, rfl⟩
  · intro hx
    exact ⟨phase_kernel_inclusion A B U hA hx,
      Submodule.map_mono inf_le_left hx⟩

end Subspaces

#print axioms norm_commonPolePhase
#print axioms commonPole_density_invariant
#print axioms phase_weighted_positive_trace_invariant
#print axioms phase_kernel_inclusion
#print axioms phase_kernel_intersection

end N.Semilocal
