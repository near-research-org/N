import Mathlib
import Verifier

open scoped BigOperators RealInnerProductSpace

/-!
# Langlands Bridge: `N.CyclicTensor` → Mathlib Hilbert Spaces & Gapped Hamiltonians

Takes any zero-axiom `t : N.CyclicTensor α` exported by an N `dynamize` carrier
without unpacking `Verifier.lean` internals, and builds its Mathlib real Hilbert space,
normalized vacuum, self-adjoint positive Hamiltonian with proved spectral gap `(0, Δ)`,
unitary time reflection (`counter`), and unitary one-tick evolution (`step`).
-/

namespace Langlands.CyclicTensors

section Bridge

variable {α : Type} (t : N.CyclicTensor α)

/-- Physical Hilbert space spanned directly by the cyclic tensor's finite state index. -/
abbrev HilbertSpace : Type :=
  EuclideanSpace ℝ t.State

/-- Normalized vacuum vector corresponding to the unique static equilibrium `t.equilibrium`. -/
noncomputable def vacuum : HilbertSpace t :=
  EuclideanSpace.single t.equilibrium (1 : ℝ)

theorem vacuum_norm_one : ‖vacuum t‖ = 1 := by
  simp [vacuum]

theorem vacuum_ne_zero : vacuum t ≠ 0 := by
  intro h
  have h1 := vacuum_norm_one t
  rw [h, norm_zero] at h1
  norm_num at h1

theorem nontrivial_hilbert : Nontrivial (HilbertSpace t) :=
  ⟨⟨vacuum t, 0, vacuum_ne_zero t⟩⟩

/-- Diagonal bounded linear operator acting by a real weight `w : t.State → ℝ`. -/
noncomputable def diagOp (w : t.State → ℝ) : HilbertSpace t →L[ℝ] HilbertSpace t :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (EuclideanSpace.equiv t.State ℝ).symm (fun s => w s * v s)
      map_add' := by intro x y; ext s; simp [mul_add]
      map_smul' := by intro a x; ext s; simp [mul_left_comm] }

@[simp] theorem diagOp_apply (w : t.State → ℝ) (v : HilbertSpace t) (s : t.State) :
    diagOp t w v s = w s * v s := by
  simp [diagOp]

theorem diagOp_comp (w₁ w₂ : t.State → ℝ) :
    (diagOp t w₁).comp (diagOp t w₂) = diagOp t (fun s => w₁ s * w₂ s) := by
  ext v s
  simp [mul_assoc]

theorem diagOp_one : diagOp t (fun _ => 1) = ContinuousLinearMap.id ℝ (HilbertSpace t) := by
  ext v s
  simp

theorem diagOp_isSymmetric (w : t.State → ℝ) :
    (diagOp t w : HilbertSpace t →ₗ[ℝ] HilbertSpace t).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  change y.ofLp s * (diagOp t w x).ofLp s = (diagOp t w y).ofLp s * x.ofLp s
  simp only [diagOp_apply]
  ring

theorem diagOp_selfAdjoint (w : t.State → ℝ) : IsSelfAdjoint (diagOp t w) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (diagOp_isSymmetric t w)

theorem diagOp_isPositive (w : t.State → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (diagOp t w).IsPositive := by
  refine ⟨diagOp_isSymmetric t w, ?_⟩
  intro x
  change 0 ≤ inner ℝ (diagOp t w x) x
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, diagOp_apply]
  refine Finset.sum_nonneg fun s _ => ?_
  have hsq : 0 ≤ x s * x s := mul_self_nonneg (x s)
  have : x s * (w s * x s) = w s * (x s * x s) := by ring
  rw [this]
  exact mul_nonneg (hw s) hsq

/-- Energy weight: `0` on `t.equilibrium` (`none`), `Δ` on every moving orbit phase (`some _`). -/
def energyWeight (Δ : ℝ) : t.State → ℝ
  | none => 0
  | some _ => Δ

/-- Gapped Hamiltonian induced directly by N's static vs moving orbit separation. -/
noncomputable def hamiltonian (Δ : ℝ) : HilbertSpace t →L[ℝ] HilbertSpace t :=
  diagOp t (energyWeight t Δ)

theorem hamiltonian_vacuum (Δ : ℝ) : hamiltonian t Δ (vacuum t) = 0 := by
  ext s
  simp only [hamiltonian, diagOp_apply, vacuum, PiLp.single_apply, PiLp.zero_apply]
  cases s with
  | none => simp [energyWeight]
  | some _ => simp [N.CyclicTensor.equilibrium]

theorem hamiltonian_selfAdjoint (Δ : ℝ) : IsSelfAdjoint (hamiltonian t Δ) :=
  diagOp_selfAdjoint t _

theorem hamiltonian_positive (Δ : ℝ) (hΔ : 0 ≤ Δ) : (hamiltonian t Δ).IsPositive := by
  apply diagOp_isPositive
  intro s
  cases s with
  | none => simp [energyWeight]
  | some _ => simpa [energyWeight] using hΔ

theorem hamiltonian_spectrum_subset (Δ : ℝ) :
    spectrum ℝ (hamiltonian t Δ) ⊆ {0, Δ} := by
  intro r hr
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨hr0, hrΔ⟩
  have hsub : ∀ s : t.State, r - energyWeight t Δ s ≠ 0 := by
    intro s
    cases s with
    | none => simpa [energyWeight] using hr0
    | some _ => exact sub_ne_zero.mpr hrΔ
  let R : HilbertSpace t →L[ℝ] HilbertSpace t := diagOp t (fun s => (r - energyWeight t Δ s)⁻¹)
  let A : HilbertSpace t →L[ℝ] HilbertSpace t :=
    algebraMap ℝ (HilbertSpace t →L[ℝ] HilbertSpace t) r - hamiltonian t Δ
  have hA : A = diagOp t (fun s => r - energyWeight t Δ s) := by
    ext v s
    simp [A, hamiltonian, Algebra.algebraMap_eq_smul_one, sub_mul]
  have hAR : A * R = 1 := by
    rw [hA, ContinuousLinearMap.mul_def, diagOp_comp]
    trans diagOp t (fun _ => 1)
    · congr 1; ext s; exact mul_inv_cancel₀ (hsub s)
    · exact diagOp_one t
  have hRA : R * A = 1 := by
    rw [hA, ContinuousLinearMap.mul_def, diagOp_comp]
    trans diagOp t (fun _ => 1)
    · congr 1; ext s; exact inv_mul_cancel₀ (hsub s)
    · exact diagOp_one t
  exact hr ⟨⟨A, R, hAR, hRA⟩, rfl⟩

theorem hamiltonian_spectrum_nonneg (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∀ E ∈ spectrum ℝ (hamiltonian t Δ), 0 ≤ E := by
  intro E hE
  rcases hamiltonian_spectrum_subset t Δ hE with h0 | hEq
  · rw [h0]
  · rw [hEq]; exact hΔ

theorem hamiltonian_zero_mem_spectrum (Δ : ℝ) :
    (0 : ℝ) ∈ spectrum ℝ (hamiltonian t Δ) := by
  intro hunit
  rcases hunit with ⟨u, hu⟩
  have h1 : ((u⁻¹ : Units (HilbertSpace t →L[ℝ] HilbertSpace t)) :
      HilbertSpace t →L[ℝ] HilbertSpace t)
      ((u : HilbertSpace t →L[ℝ] HilbertSpace t) (vacuum t)) = vacuum t :=
    congrArg (fun f : HilbertSpace t →L[ℝ] HilbertSpace t => f (vacuum t)) u.inv_val
  have h0 : (u : HilbertSpace t →L[ℝ] HilbertSpace t) (vacuum t) = 0 := by
    have hval : (u : HilbertSpace t →L[ℝ] HilbertSpace t) = -hamiltonian t Δ := by
      simpa using hu
    rw [hval, neg_apply, hamiltonian_vacuum t Δ, neg_zero]
  rw [h0, map_zero] at h1
  exact vacuum_ne_zero t h1.symm

/-- Spectral mass gap directly from `N.CyclicTensor`: no spectrum in `(0, Δ)`. -/
theorem hamiltonian_mass_gap (Δ : ℝ) :
    Disjoint (spectrum ℝ (hamiltonian t Δ)) (Set.Ioo 0 Δ) := by
  rw [Set.disjoint_left]
  intro E hE hIoo
  rcases hamiltonian_spectrum_subset t Δ hE with h0 | hEq
  · rw [h0] at hIoo; exact lt_irrefl 0 hIoo.1
  · rw [hEq] at hIoo; exact lt_irrefl Δ hIoo.2

/-- Unitary operator induced by any bijection on `t.State`. -/
noncomputable def permIsometry (e : t.State ≃ t.State) :
    HilbertSpace t ≃ₗᵢ[ℝ] HilbertSpace t where
  toLinearEquiv :=
    { toFun := fun v => (EuclideanSpace.equiv t.State ℝ).symm (fun s => v (e.symm s))
      invFun := fun v => (EuclideanSpace.equiv t.State ℝ).symm (fun s => v (e s))
      left_inv := fun v => by ext s; simp
      right_inv := fun v => by ext s; simp
      map_add' := fun x y => by ext s; simp
      map_smul' := fun a x => by ext s; simp }
  norm_map' := by
    intro x
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Fintype.sum_equiv e.symm _ _ fun s => rfl

/-- Unitary time-reflection operator induced directly by `t.counter`. -/
noncomputable def timeReflection : HilbertSpace t ≃ₗᵢ[ℝ] HilbertSpace t :=
  permIsometry t (Function.Involutive.toPerm t.counter t.counter_involutive)

theorem timeReflection_vacuum : timeReflection t (vacuum t) = vacuum t := by
  ext s
  change (vacuum t) (t.counter s) = (vacuum t) s
  simp only [vacuum, PiLp.single_apply]
  have hiff : t.counter s = t.equilibrium ↔ s = t.equilibrium := by
    constructor
    · intro h
      have := congrArg t.counter h
      rw [t.counter_involutive s] at this
      exact this
    · intro h
      rw [h]; rfl
  simp [hiff]

/-- One-tick step is a bijection because `step⁴ = id`. -/
def stepEquiv : t.State ≃ t.State where
  toFun := t.step
  invFun := fun s => t.step (t.step (t.step s))
  left_inv := t.period_four
  right_inv := t.period_four

/-- Unitary one-tick evolution operator induced directly by `t.step`. -/
noncomputable def stepUnitary : HilbertSpace t ≃ₗᵢ[ℝ] HilbertSpace t :=
  permIsometry t (stepEquiv t)

theorem stepUnitary_vacuum : stepUnitary t (vacuum t) = vacuum t := by
  ext s
  change (vacuum t) (t.step (t.step (t.step s))) = (vacuum t) s
  simp only [vacuum, PiLp.single_apply]
  have hiff : t.step (t.step (t.step s)) = t.equilibrium ↔ s = t.equilibrium := by
    constructor
    · intro h
      have := congrArg t.step h
      rw [t.period_four s, t.step_equilibrium] at this
      exact this
    · intro h
      rw [h]; rfl
  simp [hiff]

end Bridge

end Langlands.CyclicTensors
