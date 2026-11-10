import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

namespace N1

inductive Flower where
  | center : List Flower → Flower
  deriving Repr

def Flower.wrap (f : Flower) : Flower := .center [f]

def Flower.merge : Flower → Flower → Flower
  | .center a, .center b => .center (a ++ b)

inductive Placement : Flower → Flower → Prop
  | refl (a) : Placement a a
  | symm {a b} : Placement a b → Placement b a
  | trans {a b c} : Placement a b → Placement b c → Placement a c
  | swap (before : List Flower) (a b : Flower) (after : List Flower) :
      Placement (.center (before ++ a :: b :: after))
        (.center (before ++ b :: a :: after))
  | inside (before after : List Flower) {a b : Flower} : Placement a b →
      Placement (.center (before ++ a :: after)) (.center (before ++ b :: after))

theorem Placement.wrap {a b : Flower} (h : Placement a b) :
    Placement a.wrap b.wrap := Placement.inside [] [] h

theorem Placement.merge_right {a b : Flower} (h : Placement a b) (c : Flower) :
    Placement (a.merge c) (b.merge c) := by
  induction h with
  | refl a => exact .refl _
  | symm h ih => exact .symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | swap before a b after =>
    cases c with
    | center cs => simpa [Flower.merge, List.append_assoc] using
        Placement.swap before a b (after ++ cs)
  | inside before after h ih =>
    cases c with
    | center cs => simpa [Flower.merge, List.append_assoc] using
        Placement.inside before (after ++ cs) h

theorem Placement.merge_left (c : Flower) {a b : Flower} (h : Placement a b) :
    Placement (c.merge a) (c.merge b) := by
  induction h with
  | refl a => exact .refl _
  | symm h ih => exact .symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | swap before a b after =>
    cases c with
    | center cs => simpa [Flower.merge, List.append_assoc] using
        Placement.swap (cs ++ before) a b after
  | inside before after h ih =>
    cases c with
    | center cs => simpa [Flower.merge, List.append_assoc] using
        Placement.inside (cs ++ before) after h

theorem Placement.merge {a b c d : Flower} (h : Placement a b) (k : Placement c d) :
    Placement (a.merge c) (b.merge d) :=
  (h.merge_right c).trans (k.merge_left b)

instance flowerSetoid : Setoid Flower where
  r := Placement
  iseqv := ⟨Placement.refl, Placement.symm, Placement.trans⟩

abbrev Shape := Quotient flowerSetoid

def shape (f : Flower) : Shape := Quotient.mk _ f

inductive Claim where
  | placement : Flower → Flower → Claim
  | next : Flower → Flower → Claim
  deriving Repr

def Claim.holds (line : Shape → ℕ) : Claim → Prop
  | .placement a b => shape a = shape b
  | .next a b => line (shape b) = line (shape a) + 1

structure Hole where
  name : String
  before : Flower
  after : Flower
  deriving Repr

def Hole.holds (line : Shape → ℕ) (h : Hole) : Prop :=
  Claim.holds line (.next h.before h.after)

inductive Proof : Claim → Type
  | placement {a b} : Placement a b → Proof (.placement a b)
  | lineHole (h : Hole) : Proof (.next h.before h.after)
  | transport {a b a' b'} : Placement a a' → Placement b b' →
      Proof (.next a b) → Proof (.next a' b')

def Proof.holes : {c : Claim} → Proof c → List Hole
  | _, .placement _ => []
  | _, .lineHole h => [h]
  | _, .transport _ _ p => p.holes

theorem Proof.sound {c : Claim} (p : Proof c) (line : Shape → ℕ)
    (hh : ∀ h ∈ p.holes, h.holds line) : c.holds line := by
  induction p with
  | placement h => exact Quotient.sound h
  | lineHole h => exact hh h (by simp [Proof.holes])
  | transport ha hb p ih =>
    have he := ih hh
    simp only [Claim.holds, shape] at he ⊢
    rw [← (Quotient.sound hb : shape _ = shape _),
      ← (Quotient.sound ha : shape _ = shape _)]
    exact he

theorem Proof.closed {c : Claim} (p : Proof c) (hp : p.holes = [])
    (line : Shape → ℕ) : c.holds line :=
  p.sound line (by simp [hp])

#print axioms Placement.merge
#print axioms Proof.sound
#print axioms Proof.closed

end N1
