import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! The first bridge law between composition and the chain, in glyph terms.

A word is `a·b²`: its class `a` (paired glyphs erased) times the erased pairs `b²`.
Glyph `p` can occur in the *next* word after some word of class `a` exactly when
`−a` is a square on ring `p` and `p` does not divide `a`. -/

theorem bridge (p : ℕ) [Fact p.Prime] (a : ℕ) :
    (∃ b : ℕ, p ∣ a * b ^ 2 + 1) ↔ ((a : ZMod p) ≠ 0 ∧ IsSquare (-(a : ZMod p))) := by
  constructor
  · rintro ⟨b, hb⟩
    have h : ((a * b ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    push_cast at h
    refine ⟨?_, ⟨(a : ZMod p) * b, ?_⟩⟩
    · intro ha
      rw [ha, zero_mul, zero_add] at h
      exact one_ne_zero h
    · linear_combination (-(a : ZMod p)) * h
  · rintro ⟨ha, ⟨r, hr⟩⟩
    refine ⟨((r / a : ZMod p)).val, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    linear_combination -hr

/-- From the empty class (squares), the next word's odd glyphs are 1 mod 4. -/
theorem bridge_from_squares (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (b : ℕ) (h : p ∣ b ^ 2 + 1) :
    p % 4 = 1 := by
  have := (bridge p 1).mp ⟨b, by simpa using h⟩
  have hsq : IsSquare (-1 : ZMod p) := by simpa using this.2
  have h3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | h2
  · exact absurd h2 hp
  · omega

#print axioms bridge
#print axioms bridge_from_squares
