import UnitTable

/-!
# Products with the 24 unit rows

Columns are right factors. The first column is the identity, so its entries
are precisely the row labels. The spectrum and link labels are unchanged.
As in UnitLinks, all stored coordinates are doubled.
-/
namespace ToN.PrimeColumns
open FTN.Hamilton ToN.Time.Glider ToN.UnitLinks
open ToN.HurwitzSpectrum (catalogue write)
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000

def col (p : V) : List V := vertices.map (fun u => UnitTable.step u p)
def one : V := scalar 2
def two : V := ⟨0,-2,2,0⟩
def a : V := ⟨0,2,2,2⟩
def b : V := ⟨0,2,-2,-2⟩
def c : V := ⟨0,-2,2,-2⟩
def d : V := ⟨0,-2,-2,2⟩
def three := [a,b,c,d]
def six := UnitTable.step two a
def seeds := [one,two,a,b,c,d,six]

-- For a row u the previous entry u + ut has the factorization u(1+t).
-- Inverse steps simply permute the same 24 outputs.
theorem oldColumns : UnitTable.columns.all (fun t =>
    let p := add one t
    decide (norm p = 12) &&
    (vertices.all fun u => decide (add u (UnitTable.step u t) = UnitTable.step u p)) &&
    sameSet (col p) (col (add one (conj t)))) = true := by decide

theorem exactProducts :
    seeds.all (fun p => vertices.all fun u =>
      decide (scale 2 (UnitTable.step u p) = mul u p)) = true ∧
    seeds.map norm = [4,8,12,12,12,12,24] ∧
    col one = vertices ∧ sameSet (col two) HurwitzShells.primes = true := by decide

theorem fourColumns :
    (three.flatMap col).length = 96 ∧ (three.flatMap col).Nodup ∧
    sameSet (three.flatMap col) sums = true ∧
    three.all (fun p =>
      let ws := (col p).map fun q => q.w.natAbs
      decide (ws.count 1 = 12 ∧ ws.count 2 = 6 ∧ ws.count 3 = 4 ∧ ws.count 0 = 2)) = true := by decide

-- Forgetting row order identifies precisely two old columns per new one.
theorem representatives :
    three.all (fun p => decide (
      (UnitTable.columns.filter fun t => sameSet (col (add one t)) (col p)).length = 2)) = true ∧
    UnitTable.columns.all (fun t => decide (
      (three.filter fun p => sameSet (col (add one t)) (col p)).length = 1)) = true := by decide

-- A product of codes, with no identification of multiplication with an interaction.
theorem probeIdentity :
    two = scale 2 (HurwitzColour.code .l2) ∧
    a = scale 2 HurwitzColour.probe ∧
    six = scale 2 (HurwitzColour.code .l8) ∧
    mul (HurwitzColour.code .l2) HurwitzColour.probe = HurwitzColour.code .l8 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def known := catalogue.map write
def hits (p : V) := ((col p).filter fun v => decide (v ∈ known)).length

theorem coverage :
    (seeds.flatMap col).length = 168 ∧ (seeds.flatMap col).Nodup ∧
    known.all (fun q => decide (q ∈ seeds.flatMap col)) = true ∧
    seeds.map hits = [2,9,18,18,18,18,1] := by decide

#print axioms oldColumns
#print axioms exactProducts
#print axioms fourColumns
#print axioms representatives
#print axioms probeIdentity
#print axioms coverage
end ToN.PrimeColumns
