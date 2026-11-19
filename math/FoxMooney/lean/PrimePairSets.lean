import Mathlib

namespace Arithmetic.Primes

def PrimePairs : Set (ℕ × ℕ) :=
  {pair | pair.1.Prime ∧ pair.2.Prime}

end Arithmetic.Primes

namespace FoxMooney.ThreeFields

def PrimeLabelablePrimePairs : Set (ℕ × ℕ) :=
  {pair | pair.1.Prime ∧ pair.2.Prime ∧
    let R := ZMod pair.1 × ZMod pair.1 × ZMod pair.2
    let V := ↥({x : R | x ≠ 0 ∧ ∃ y : R, x * y = 0 ∧ y ≠ 0} : Set R)
    ∃ f : V → Fin (Nat.card V), Function.Bijective f ∧
      ∀ x y : V, x ≠ y → x.val * y.val = 0 →
        Nat.Coprime ((f x).val + 1) ((f y).val + 1)}

end FoxMooney.ThreeFields
