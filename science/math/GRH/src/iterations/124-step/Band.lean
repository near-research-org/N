import Mathlib

/-! **124: the step as no arbitrage — the band criterion.**

Fundamental theorem of asset pricing, one new asset at a time: if a market's prices W are free of
arbitrage on the old assets p and one new asset y is listed (every portfolio is old + t·y), the whole
market is free of arbitrage exactly when the new price passes the band test: no old portfolio x that
completes y (x + y or x − y in the positive cone) is priced so that W x + W y or W x − W y is negative.
In the step, the positive cone is curves paired with their mirror, the old assets are the shorter
reach, and the new assets are the newly reached births. -/

namespace N.Band

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem band_iff (s : PointedCone ℝ E) (W : E →ₗ[ℝ] ℝ) (p : Submodule ℝ E) (y : E)
    (hspan : ∀ e, ∃ x ∈ p, ∃ t : ℝ, e = x + t • y)
    (hold : ∀ x ∈ p, x ∈ s → 0 ≤ W x) :
    (∀ e ∈ s, 0 ≤ W e) ↔
      (∀ x ∈ p, x + y ∈ s → 0 ≤ W x + W y) ∧ (∀ x ∈ p, x - y ∈ s → 0 ≤ W x - W y) := by
  constructor
  · intro h
    refine ⟨fun x _ hx => ?_, fun x _ hx => ?_⟩
    · have := h _ hx; rwa [map_add] at this
    · have := h _ hx; rwa [map_sub] at this
  · rintro ⟨hplus, hminus⟩ e he
    obtain ⟨x, hx, t, rfl⟩ := hspan e
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · -- e = x + t y with t < 0: scale by 1/(−t)
      have ht0 : t ≠ 0 := ht.ne
      have hs : (-t)⁻¹ • (x + t • y) ∈ s := s.smul_mem (inv_nonneg.mpr (by linarith)) he
      have heq : (-t)⁻¹ • (x + t • y) = (-t)⁻¹ • x - y := by
        rw [smul_add, smul_smul, show (-t)⁻¹ * t = -1 by field_simp]; simp [sub_eq_add_neg]
      rw [heq] at hs
      have := hminus _ (p.smul_mem _ hx) hs
      rw [map_smul, smul_eq_mul] at this
      have hW : W (x + t • y) = (-t) * ((-t)⁻¹ * W x - W y) := by
        rw [map_add, map_smul, smul_eq_mul]; field_simp; ring
      rw [hW]; exact mul_nonneg (by linarith) this
    · simpa using hold x hx (by simpa using he)
    · have hs : t⁻¹ • (x + t • y) ∈ s := s.smul_mem (inv_nonneg.mpr ht.le) he
      have heq : t⁻¹ • (x + t • y) = t⁻¹ • x + y := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [heq] at hs
      have := hplus _ (p.smul_mem _ hx) hs
      rw [map_smul, smul_eq_mul] at this
      have hW : W (x + t • y) = t * (t⁻¹ * W x + W y) := by
        rw [map_add, map_smul, smul_eq_mul]; field_simp
      rw [hW]; exact mul_nonneg ht.le this

#print axioms band_iff

end N.Band
