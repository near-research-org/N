import Mathlib

namespace FoxMooney.Triple

abbrev Ring (p q : ℕ) := ZMod p × ZMod p × ZMod q

abbrev Vertex (p q : ℕ) :=
  ↥({x : Ring p q | x ≠ 0 ∧ ∃ y : Ring p q, x * y = 0 ∧ y ≠ 0} : Set (Ring p q))

def Conjecture43 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    ∃ f : Vertex p q → Fin (Nat.card (Vertex p q)), Function.Bijective f ∧
      ∀ x y : Vertex p q, x ≠ y → x.val * y.val = 0 →
        Nat.Coprime ((f x).val + 1) ((f y).val + 1)

def DisjointSupport : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x y : Ring p q),
    x * y = 0 ↔
      (x.1 = 0 ∨ y.1 = 0) ∧ (x.2.1 = 0 ∨ y.2.1 = 0) ∧ (x.2.2 = 0 ∨ y.2.2 = 0)

def ThirdCoordinateCover : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x y : Vertex p q),
    x ≠ y → x.val * y.val = 0 → x.val.2.2 = 0 ∨ y.val.2.2 = 0

def SingletonCover : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x y : Vertex p q),
    x ≠ y → x.val * y.val = 0 →
      ((x.val.1 = 0 ∧ x.val.2.1 = 0) ∨ (x.val.1 = 0 ∧ x.val.2.2 = 0) ∨
       (x.val.2.1 = 0 ∧ x.val.2.2 = 0)) ∨
      ((y.val.1 = 0 ∧ y.val.2.1 = 0) ∨ (y.val.1 = 0 ∧ y.val.2.2 = 0) ∨
       (y.val.2.1 = 0 ∧ y.val.2.2 = 0))

def NonunitCriterion : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : Ring p q),
    ¬ IsUnit x ↔ ∃ y : Ring p q, x * y = 0 ∧ y ≠ 0

def ProperSupport : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : Ring p q),
    ¬ (x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0) ↔ ¬ IsUnit x

def VertexCriterion : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : Ring p q),
    (x ≠ 0 ∧ ∃ y : Ring p q, x * y = 0 ∧ y ≠ 0) ↔
    (x ≠ 0 ∧ ¬ (x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0))

-- A support class is a Cartesian product of three coordinate sets.
local notation "Z₀(" p ")" => ({0} : Set (ZMod p))
local notation "Z₁(" p ")" => (Set.univ \ Z₀(p))

def SupportClassSizes : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    (Z₁(p) ×ˢ (Z₀(p) ×ˢ Z₀(q))).ncard = p - 1 ∧
    (Z₀(p) ×ˢ (Z₁(p) ×ˢ Z₀(q))).ncard = p - 1 ∧
    (Z₀(p) ×ˢ (Z₀(p) ×ˢ Z₁(q))).ncard = q - 1 ∧
    (Z₁(p) ×ˢ (Z₁(p) ×ˢ Z₀(q))).ncard = (p - 1) * (p - 1) ∧
    (Z₁(p) ×ˢ (Z₀(p) ×ˢ Z₁(q))).ncard = (p - 1) * (q - 1) ∧
    (Z₀(p) ×ˢ (Z₁(p) ×ˢ Z₁(q))).ncard = (p - 1) * (q - 1)

def ComplementCount : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    ((Z₁(p) ×ˢ (Z₁(p) ×ˢ Z₁(q)))ᶜ \ {0}).ncard =
      p * (p * q) - (p - 1) * ((p - 1) * (q - 1)) - 1

def ZeroThirdCount : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    (((Set.univ : Set (ZMod p)) ×ˢ ((Set.univ : Set (ZMod p)) ×ˢ ({0} : Set (ZMod q)))) \ {0}).ncard =
      p * p - 1

def VertexSetFormula : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    {x : Ring p q | x ≠ 0 ∧ ∃ y, x * y = 0 ∧ y ≠ 0} =
      (Z₁(p) ×ˢ (Z₁(p) ×ˢ Z₁(q)))ᶜ \ {0}

def VertexCount : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    Nat.card (Vertex p q) =
      p * (p * q) - (p - 1) * ((p - 1) * (q - 1)) - 1

def SingletonsCount : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    (((Z₁(p) ×ˢ (Z₀(p) ×ˢ Z₀(q))) ∪ (Z₀(p) ×ˢ (Z₁(p) ×ˢ Z₀(q)))) ∪
      (Z₀(p) ×ˢ (Z₀(p) ×ˢ Z₁(q)))).ncard = ((p - 1) + (p - 1)) + (q - 1)

end FoxMooney.Triple
