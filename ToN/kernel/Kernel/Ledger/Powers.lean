import Kernel.Tactic

set_option autoImplicit false
namespace Kernel.Ledger
open Lean.Grind
universe u

/-- Raising to a product of natural exponents is iterated powering. -/
@[ton_law] theorem pow_mul {A : Type u} [Semiring A] (x : A) (a b : Nat) :
    x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ b ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

end Kernel.Ledger
