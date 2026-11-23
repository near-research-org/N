import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! `→N→Nτp ≅ →2τp` for some N (√2 exists on ring p) exactly when p is 1 or 7
mod 8, for every odd prime p. -/

theorem root_two_on_ring (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 :=
  ZMod.exists_sq_eq_two_iff hp

#print axioms root_two_on_ring
