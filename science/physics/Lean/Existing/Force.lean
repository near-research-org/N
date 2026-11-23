import FTN

/- Ported unchanged from physics/ToE/src/force/Force.lean except for FTN import, bridges and axiom audits. These mathematical implications do not by themselves identify physical measurements. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The locked model of force (theories/physics/MODEL.md §3), the parts that are mathematics.
1. An even background cancels: summing an odd pull over a set closed under mirroring gives zero.
   Each spin's reach is centred on itself, so this holds for every spin.
2. The switch: two spins whose rhythms differ by D, coupled with strength K, lock (their phase
   difference has a resting point, dφ/dt = D − 2K sin φ = 0) exactly when |D| ≤ 2K. -/
namespace N.Force
open Finset

/-- An even sky pulls nothing: an odd pull summed over a mirror-closed set is zero. -/
theorem even_sky_cancels {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (S : Finset V)
    (hS : ∀ x ∈ S, -x ∈ S) (f : V → V) (hf : ∀ x, f (-x) = -f x) : ∑ x ∈ S, f x = 0 := by
  have h : ∑ x ∈ S, f x = ∑ x ∈ S, f (-x) :=
    (Finset.sum_nbij' (fun x => -x) (fun x => -x) (fun x hx => hS x hx) (fun x hx => hS x hx)
      (fun x _ => neg_neg x) (fun x _ => neg_neg x) (fun x _ => by simp)).symm
  have h2 : ∑ x ∈ S, f (-x) = -∑ x ∈ S, f x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun x _ => hf x)
  rw [h2] at h
  have h3 : (2 : ℝ) • ∑ x ∈ S, f x = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; simp
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The switch: locked (a resting phase exists) exactly when the coupling covers the rhythm
difference. -/
theorem locks_iff (D K : ℝ) (hK : 0 < K) : (∃ φ : ℝ, D - 2 * K * Real.sin φ = 0) ↔ |D| ≤ 2 * K := by
  constructor
  · rintro ⟨φ, h⟩
    have : D = 2 * K * Real.sin φ := by linarith
    rw [this, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * K)]
    nlinarith [Real.abs_sin_le_one φ]
  · intro h
    refine ⟨Real.arcsin (D / (2 * K)), ?_⟩
    have h1 : -1 ≤ D / (2 * K) := by
      rw [le_div_iff₀ (by linarith)]; linarith [neg_abs_le D]
    have h2 : D / (2 * K) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith [le_abs_self D]
    rw [Real.sin_arcsin h1 h2]; field_simp; ring

end N.Force

#print axioms N.Force.even_sky_cancels
#print axioms N.Force.locks_iff
