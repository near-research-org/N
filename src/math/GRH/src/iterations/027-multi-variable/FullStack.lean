import Mathlib.FieldTheory.Finite.Basic

/-! `→→Nτp ≅ →Nτp`: stacking any spin a full spin of the prime ring `τp` lands
where the spin alone lands (Fermat's little theorem). -/

theorem full_stack (p : ℕ) [Fact p.Prime] (N : ℕ) : ((N : ZMod p)) ^ p = N :=
  ZMod.pow_card _

#print axioms full_stack
