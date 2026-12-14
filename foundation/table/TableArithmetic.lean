import HurwitzTable

/-!
# A full adder from two ordered comparisons

The inputs are the three imaginary signs, with positive read as one.
The original sector bit h is arbitrary. This construction uses the
ordered split in MatterTable, with the basis i,j,k in that order.
It is a construction in the algebra, not a claim of a new reaction.
-/
namespace ToN.TableArithmetic
open FTN.Hamilton N.Pairing.Lattice ToN.Motion ToN.Time.Glider
open Particle.Charge ToN.MatterTable
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

local instance {P : State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ h r g b, P ⟨h,r,g,b⟩)
    ⟨fun f ⟨h,r,g,b⟩ => f h r g b, fun f h r g b => f ⟨h,r,g,b⟩⟩

def xy (s : State) : Entry := (s,.a,.b)
def yz (s : State) : Entry := (s,.b,.c)
def headingColour (s : State) :=
  (decide ((frame (xy s)).1.z > 0), decide ((frame (yz s)).1.x > 0))

-- In these orders the i,j comparison points along +k exactly when
-- the two signs differ. The j,k comparison similarly uses +i.
theorem colourFromHeadings : ∀ s, xy s ∈ entries ∧ yz s ∈ entries ∧
    headingColour s = colour s := by decide

-- first and second are ordinary coordinates, as are the frame axes.
-- Read X,Y,Z from the two existing frames without consulting a bit count.
def X (s : State) := neg (frame (xy s)).2
def Y (s : State) := neg (frame (yz s)).2
def Z (s : State) := cross (frame (yz s)).1 (frame (yz s)).2
def productSign (s : State) := mul (frame (xy s)).1 (Z s)

-- From here on a whole quaternion is represented by doubled coordinates.
-- The real slot comes from multiplication. It is not supplied as an input.
def seed (s : State) := add (productSign s) (add (X s) (add (Y s) (Z s)))
def rotor := HurwitzMatter.encode empty
def turn (q : Q Int) := halve (mul q rotor)
def bit (q : Q Int) := decide (q.w > 0)
def low (s : State) := bit (seed s)
def high (s : State) := bit (turn (seed s))
def axis (s : State) := turn (turn (seed s))

theorem frameInputs : ∀ s,
    (frame (xy s)).1 = neg (mul (X s) (Y s)) ∧
    productSign s = scalar (seed s).w ∧
    seed s = HurwitzMatter.encode {s with h := low s} ∧
    seed (partner s) = seed s := by decide

-- Bit addition is used only in the specification of the outputs.
theorem fullAdder : ∀ s,
    s.r.toNat + s.g.toNat + s.b.toNat =
      (low s).toNat + 2 * (high s).toNat := by decide

theorem chargeReading : ∀ s, thirds s =
    Int.ofNat ((low s).toNat + 2 * (high s).toNat) - Int.ofNat (3*s.h.toNat) := by decide

-- The axis after the second turn retains all the inputs, even when
-- sum and carry alone coincide. The three turns are exact in doubled coordinates.
def recover (q : Q Int) :=
  let s := HurwitzMatter.decode (turn q)
  (s.r,s.g,s.b)

def axisColour (q : Q Int) :=
  ((q.x != 0 || q.z != 0), (q.x != 0 || q.y != 0))

theorem reversible : ∀ s,
    scale 2 (turn (seed s)) = mul (seed s) rotor ∧
    scale 2 (axis s) = mul (turn (seed s)) rotor ∧
    scale 2 (seed s) = mul (axis s) rotor ∧
    turn (axis s) = seed s ∧
    recover (axis s) = (s.r,s.g,s.b) ∧
    axisColour (axis s) = colour s := by decide

-- The eight cycles exhaust the actual Hurwitz unit list of ToN.
def cycles := (sector false).flatMap fun s => [seed s,turn (seed s),axis s]
theorem partition : (sector false).length = 8 ∧ cycles.length = 24 ∧
    cycles.Nodup ∧ cycles.all (fun q => decide (q ∈ HurwitzShells.units)) = true ∧
    HurwitzShells.units.all (fun q => decide (q ∈ cycles)) = true := by decide

-- Fixing one input at 0 gives AND on the carry, while a fixed 1 gives OR.
-- This is a statement about the output functions, not a wiring theorem.
theorem gates : ∀ x y : Bool,
    low ⟨false,x,y,false⟩ = (x != y) ∧
    high ⟨false,x,y,false⟩ = (x && y) ∧
    high ⟨false,x,y,true⟩ = (x || y) ∧
    low ⟨false,x,true,false⟩ = !x := by decide

-- In the colour basis already used in ToN, one fixed cyclic rotation
-- restores the conventional order of axes. A colourless word has
-- a real third unit. A coloured word has a pure imaginary third unit.
def inColourBasis (s : State) := HurwitzRotation.rotate (halve (axis s))

theorem colourBasis : ∀ s,
    inColourBasis s = if colour s = (false,false)
      then neg (productSign s)
      else mul (productSign s) (HurwitzColour.colourAxis (colour s)) := by decide

theorem upExample :
    let reds := HurwitzColour.upState .r
    let greens := HurwitzColour.upState .g
    let blues := HurwitzColour.upState .b
    let reading := fun s => (low s,high s,inColourBasis s)
    reading reds = (false,true,neg i) ∧
    reading greens = (false,true,neg j) ∧
    reading blues = (false,true,neg k) := by decide

#print axioms colourFromHeadings
#print axioms frameInputs
#print axioms fullAdder
#print axioms chargeReading
#print axioms reversible
#print axioms partition
#print axioms gates
#print axioms colourBasis
#print axioms upExample
end ToN.TableArithmetic
