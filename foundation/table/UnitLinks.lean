import FourAxes
import TableArithmetic

/-!
# The 24 units behind the comparison table

Use the established doubled coordinates. An edge has squared length
4 in this representation, and the sum of its endpoints has norm 12.
In ordinary quaternion coordinates these are 1 and 3 respectively.
-/
namespace ToN.UnitLinks
open FTN.Hamilton ToN.Time.Glider Particle.Charge
open HurwitzMatter (encode)
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

abbrev V := Q Int
def halves := states.map encode
def axes : List V := [scalar 2, scalar (-2), scale 2 i, scale 2 (neg i),
  scale 2 j, scale 2 (neg j), scale 2 k, scale 2 (neg k)]
def vertices := halves ++ axes

def sameSet (l r : List V) : Bool :=
  (l.all fun v => decide (v ∈ r)) && (r.all fun v => decide (v ∈ l))

theorem population : halves.length = 16 ∧ axes.length = 8 ∧ vertices.Nodup ∧
    sameSet vertices HurwitzShells.units = true ∧
    sameSet axes ((sector false).map fun s => scale 2 (TableArithmetic.inColourBasis s)) = true := by
  decide

-- Multiplication of the existing row units alone produces all 24.
-- Compare at twice the doubled scale to avoid any division.
def products (us vs : List V) := us.flatMap fun u => vs.map fun v => mul u v
theorem generates : sameSet (products halves halves) (vertices.map (scale 2)) = true ∧
    sameSet (products vertices vertices) (vertices.map (scale 2)) = true := by decide

def adjacent (u v : V) := decide (norm (add u (neg v)) = 4)
def neighbours (u : V) := vertices.filter (adjacent u)

-- Compare only to the rest of the list to count each unordered pair once.
def edges : List V → List (V × V)
  | [] => []
  | u :: us => ((us.filter (adjacent u)).map fun v => (u,v)) ++ edges us
def links := edges vertices
def sums := links.map fun e => add e.1 e.2

theorem incidence :
    vertices.all (fun u => decide ((neighbours u).length = 8)) = true ∧
    halves.all (fun u => decide ((axes.filter (adjacent u)).length = 4)) = true ∧
    axes.all (fun u => decide ((axes.filter (adjacent u)).length = 0)) = true ∧
    links.length = 96 ∧ sums.Nodup ∧
    sums.all (fun v => decide (norm v = 12)) = true := by decide

-- Four disjoint parts distinguished by absolute real coordinate.
def slice (n : Nat) := sums.filter fun q => decide (q.w.natAbs = n)
def matter := states.flatMap fun s => MatterTable.columns.map fun gen => HurwitzFamily.row gen s
def realEndpoints := states.map fun s => FourAxes.row s none
def frames := frameList.map fun f => scale 2 (HurwitzFrame.pack f)
def partnerSums := (sector false).map fun s => add (encode s) (encode (partner s))

theorem labels : (slice 1).length = 48 ∧ sameSet (slice 1) matter = true ∧
    (slice 3).length = 16 ∧ sameSet (slice 3) realEndpoints = true := by decide

theorem frameAndPartner : (slice 2).length = 24 ∧ sameSet (slice 2) frames = true ∧
    (slice 0).length = 8 ∧ sameSet (slice 0) partnerSums = true := by decide

-- Check which units are paired, in addition to comparing the sums.
-- With halves preceding axes, every edge starts at a half-unit. In
-- doubled coordinates a single sign flip changes that coordinate by 2.
theorem edgeTypes :
    links.all (fun e =>
      let u := e.1
      let v := e.2
      let n := (add u v).w.natAbs
      decide (u ∈ halves ∧
        ((n = 1 ∨ n = 3) ↔ v ∈ axes) ∧
        (n = 3 ↔ v = scalar 2 ∨ v = scalar (-2)) ∧
        (n = 0 ↔ v = neg (conj u)) ∧
        (n = 2 ↔ v ∈ halves ∧ u.w = v.w))) = true := by decide

-- A comparison in the viewer selects two distinct axis neighbours of
-- one half-unit. Their common term cancels in the difference of sums.
def axisAt (s : State) (a : FourAxes.Axis) := scale 2 (FourAxes.leg s a)
theorem comparisons :
    states.all (fun s => sameSet (FourAxes.axes.map (axisAt s))
      (axes.filter (adjacent (encode s)))) = true ∧
    FourAxes.entries.all (fun e =>
      let x := axisAt e.1 e.2.1
      let y := axisAt e.1 e.2.2
      decide (x ≠ y ∧ add (encode e.1) x = FourAxes.row e.1 e.2.1 ∧
        add (encode e.1) y = FourAxes.row e.1 e.2.2 ∧
        add y (neg x) = scale 2 (FourAxes.vertex e))) = true := by decide

-- Extend the preceding charge-preservation question to every vertex.
-- The two additional solutions are scalar units. Both act as identity.
def preserves (u : V) := vertices.all fun q =>
  decide (dot HurwitzMatter.chargeAxis (mul (mul u q) (conj u)) =
    dot HurwitzMatter.chargeAxis (scale 4 q))
theorem chargeRotors :
    sameSet (vertices.filter preserves) [scalar 2,scalar (-2),
      encode empty, encode (partner empty), encode (anti empty), encode (anti (partner empty))] = true ∧
    (vertices.filter preserves).length = 6 := by decide

#print axioms generates
#print axioms chargeRotors
#print axioms population
#print axioms incidence
#print axioms edgeTypes
#print axioms labels
#print axioms frameAndPartner
#print axioms comparisons
end ToN.UnitLinks
