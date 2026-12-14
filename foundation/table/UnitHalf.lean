import UnitLinks

/-!
# A unit step on the unit shell

Coordinates in UnitLinks and BirthCube are doubled. If u and v
represent the source and destination, then conj(u) * v has four
times the ordinary coordinates of the relative destination.
-/
namespace ToN.UnitHalf
open FTN.Hamilton ToN.Time.Glider ToN.UnitLinks
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000

-- Relative to the source, the old neutral increment has w = -1/2.
-- Its destination has w = +1/2 and is its partner in HurwitzMatter.
theorem oldCorners :
    sameSet BirthCube.corners (vertices.filter fun r => decide (r.w = -1)) = true ∧
    BirthCube.corners.all (fun r =>
      let t := add (scalar 2) r
      decide (t.w = 1 ∧ t = neg (conj r) ∧
        t = HurwitzMatter.encode (Particle.Charge.partner (HurwitzMatter.decode r)))) = true := by
  decide

-- In ordinary units the positive and negative readings are 1/2 and -1/2.
-- Each equivalence runs in both directions for every ordered pair.
theorem halfCriterion :
    vertices.all (fun u => vertices.all (fun v =>
      let d := add v (neg u)
      let r := mul (conj u) d
      let t := mul (conj u) v
      decide ((adjacent u v = true ↔ dot u v = 2) ∧
              (adjacent u v = true ↔ dot u d = -2) ∧
              (adjacent u v = true ↔ r ∈ BirthCube.corners.map (scale 2)) ∧
              (adjacent u v = true → t = neg (conj r))))) = true := by decide

-- A choice of one of the eight original increments gives exactly
-- one neighbour. Compare at twice the doubled scale, with no rounding.
def destinations (u : V) := BirthCube.corners.map fun r => mul u (add (scalar 2) r)
theorem localChoices :
    vertices.all (fun u =>
      decide ((destinations u).length = 8 ∧ (destinations u).Nodup) &&
      sameSet (destinations u) ((neighbours u).map (scale 2))) = true := by decide

#print axioms oldCorners
#print axioms halfCriterion
#print axioms localChoices
#print axioms BirthLattice.birthIff
end ToN.UnitHalf
