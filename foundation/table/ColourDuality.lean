import TableArithmetic
import LocalPhoton

/-!
# Complementary rows in the periodic table

Use the existing signed quaternion reading and the existing saved moves.
White and black are names for the two real readings. Quaternion products
and composition of sign changes are different operations.
-/

namespace ToN.ColourDuality
open FTN.Hamilton Particle.Charge
open TableArithmetic (inColourBasis)
open SignedSteps (applyCode)
attribute [local instance] ToN.Time.Glider.phaseDecEq
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

local instance {P : State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ h r g b, P ⟨h,r,g,b⟩)
    ⟨fun f ⟨h,r,g,b⟩ => f h r g b, fun f h r g b => f ⟨h,r,g,b⟩⟩

-- Read the units from the two existing comparisons, without a palette.
theorem readings :
    inColourBasis empty = scalar 1 ∧
    inColourBasis (upAt .r) = neg i ∧
    inColourBasis (upAt .g) = neg j ∧
    inColourBasis (upAt .b) = neg k ∧
    inColourBasis (anti empty) = scalar (-1) ∧
    inColourBasis (anti (upAt .r)) = i ∧
    inColourBasis (anti (upAt .g)) = j ∧
    inColourBasis (anti (upAt .b)) = k := by decide

theorem complement : ∀ s,
    inColourBasis (anti s) = neg (inColourBasis s) ∧
    inColourBasis (partner s) = inColourBasis s ∧
    colour (anti s) = colour s := by decide

theorem neutralIff : ∀ s, colour s = (false,false) ↔
    inColourBasis s = scalar 1 ∨ inColourBasis s = scalar (-1) := by decide

theorem neutralAction (s : State)
    (h : inColourBasis s = scalar 1 ∨ inColourBasis s = scalar (-1))
    (v : Electroweak.Colour.Octet) :
    HurwitzColour.onColour v (HurwitzMatter.encode s) = (scalar 0,scalar 0) :=
  HurwitzColour.singlet (u := HurwitzMatter.encode) (fun _ => rfl) s ((neutralIff s).mpr h) v

def product (x y z : State) := mul (mul (inColourBasis x) (inColourBasis y)) (inColourBasis z)

-- The i → j column has fixed axis order, so each positive bit flips one sign.
def code (s : State) := LocalPhoton.toState (TableArithmetic.xy s)
def compose (x y z : State) := applyCode (applyCode (code x) (code y)) (code z)

-- The first neutral pair acts on every one of the original 96 comparisons.
theorem neutralMoves (s : SignedSteps.State) :
    applyCode s (code empty) = s ∧ applyCode (code empty) s = s ∧
    applyCode s (code (anti empty)) = SignedSteps.step s .anti ∧
    applyCode (code (anti empty)) s = SignedSteps.step s .anti := by
  rcases s with ⟨o,h,x,y,z⟩
  cases o <;> cases h <;> cases x <;> cases y <;> cases z <;> decide

-- All cyclic permutations preserve the product. The other three reverse it.
-- Sign flips give the same row for every permutation, including the w sign.
def triples (x y z out : State) : Prop :=
  let q := inColourBasis out
  product x y z = q ∧ product y z x = q ∧ product z x y = q ∧
  product y x z = neg q ∧ product x z y = neg q ∧ product z y x = neg q ∧
  compose x y z = code out ∧ compose y z x = code out ∧ compose z x y = code out ∧
  compose y x z = code out ∧ compose x z y = code out ∧ compose z y x = code out

theorem allOrders :
    triples (upAt .r) (upAt .g) (upAt .b) empty ∧
    triples (anti (upAt .r)) (anti (upAt .g)) (anti (upAt .b)) (anti empty) ∧
    triples (downAt .r) (downAt .g) (downAt .b) (partner empty) ∧
    triples (anti (downAt .r)) (anti (downAt .g)) (anti (downAt .b)) (anti (partner empty)) := by
  unfold triples
  decide


-- The two real readings are exactly the ones that commute with every
-- signed unit read off a row.
theorem centralReadings : ∀ s, colour s = (false,false) ↔
    ∀ t, mul (inColourBasis s) (inColourBasis t) =
         mul (inColourBasis t) (inColourBasis s) := by decide

section
open SignedSteps SignedSteps.Order
local instance {P : Order → Prop} [DecidablePred P] : Decidable (∀ o, P o) :=
  decidable_of_iff (P xyz ∧ P yzx ∧ P zxy ∧ P yxz ∧ P xzy ∧ P zyx) (by
    constructor
    · rintro ⟨a,b,c,d,e,f⟩ o
      cases o <;> assumption
    · exact fun h => ⟨h _,h _,h _,h _,h _,h _⟩)
local instance {P : SignedSteps.State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ o h a b c, P ⟨o,h,a,b,c⟩)
    ⟨fun f ⟨o,h,a,b,c⟩ => f o h a b c,fun f o h a b c => f ⟨o,h,a,b,c⟩⟩


-- Exact centre of the 96 saved moves. The four entries below all have
-- order i → j. Both choices of w occur for each of the two real readings.
theorem centralMoves : ∀ s : SignedSteps.State,
    (∀ t, applyCode s t = applyCode t s) ↔
    s = code empty ∨ s = code (partner empty) ∨
    s = code (anti empty) ∨ s = code (anti (partner empty)) := by decide
end

#print axioms centralMoves
#print axioms centralReadings
#print axioms readings
#print axioms complement
#print axioms neutralIff
#print axioms neutralAction
#print axioms neutralMoves
#print axioms allOrders
end ToN.ColourDuality
