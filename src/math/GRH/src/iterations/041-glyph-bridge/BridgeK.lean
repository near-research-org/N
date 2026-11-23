import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! The bridge law at every level k. Write a word as `a·b^k` (k-class `a`). Glyph `p`
can occur in the next word after some word of k-class `a` exactly when `p ∤ a` and
`−1/a` is a k-fold repeat on ring `p`. -/

theorem bridge_k (p k a : ℕ) [Fact p.Prime] :
    (∃ b : ℕ, p ∣ a * b ^ k + 1) ↔ ((a : ZMod p) ≠ 0 ∧ ∃ r : ZMod p, r ^ k = -(a : ZMod p)⁻¹) := by
  constructor
  · rintro ⟨b, hb⟩
    have h : ((a * b ^ k + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    push_cast at h
    have ha : (a : ZMod p) ≠ 0 := by
      intro ha; rw [ha, zero_mul, zero_add] at h; exact one_ne_zero h
    refine ⟨ha, (b : ZMod p), ?_⟩
    field_simp
    linear_combination h
  · rintro ⟨ha, r, hr⟩
    refine ⟨r.val, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, hr]
    field_simp
    ring

/-- Odd levels carry no information: −1 is always an odd repeat of itself, so after any
odd k-fold repeat (k-class blank), every glyph is allowed. -/
theorem odd_level_free (p k : ℕ) [Fact p.Prime] (hk : Odd k) :
    ∃ r : ZMod p, r ^ k = -((1 : ℕ) : ZMod p)⁻¹ := by
  refine ⟨-1, ?_⟩
  simp [Odd.neg_one_pow hk]

#print axioms bridge_k
#print axioms odd_level_free
