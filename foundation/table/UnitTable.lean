import UnitHalf

/-!
# The three rows of eight units and the eight relative destinations

Doubled coordinates represent each quaternion exactly. Column t acts
by right multiplication. A step here is a table operation.
-/
namespace ToN.UnitTable
open FTN.Hamilton ToN.Time.Glider ToN.UnitLinks
open N.Pairing.Lattice (halve)
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def evenSigns (q : V) : Bool :=
  ([q.w,q.x,q.y,q.z].filter (· < 0)).length % 2 == 0
def evenRows := halves.filter evenSigns
def oddRows := halves.filter fun q => !evenSigns q
def rows := axes ++ evenRows ++ oddRows
def positive (q : V) := q.w == 1
def forward := evenRows.filter positive
def reverse := oddRows.filter positive
def columns := forward ++ reverse

theorem partition : axes.length = 8 ∧ evenRows.length = 8 ∧ oddRows.length = 8 ∧
    rows.Nodup ∧ sameSet rows vertices = true ∧
    forward.length = 4 ∧ reverse.length = 4 ∧ columns.Nodup ∧
    sameSet columns (vertices.filter positive) = true ∧
    sameSet columns (BirthCube.corners.map (add (scalar 2))) = true := by decide

def step (u t : V) := halve (mul u t)

-- The factor of two is exact. Each of the eight neighbours occurs once.
theorem destinations : rows.all (fun u =>
    let vs := columns.map (step u)
    columns.all (fun t => decide (scale 2 (step u t) = mul u t)) &&
    decide vs.Nodup && sameSet vs (neighbours u)) = true := by decide

def sends (t : V) (xs ys : List V) := sameSet (xs.map (step · t)) ys

theorem direction :
    forward.all (fun t => sends t axes evenRows && sends t evenRows oddRows &&
      sends t oddRows axes) = true ∧
    reverse.all (fun t => sends t axes oddRows && sends t oddRows evenRows &&
      sends t evenRows axes) = true := by decide

-- Distinct intermediate points rule out every shorter positive period.
theorem period : rows.all (fun u => columns.all (fun t =>
    let p := step u t
    let q := step p t
    let r := step q t
    let s := step r t
    let v := step s t
    decide (r = neg u ∧ step v t = u ∧ [u,p,q,r,s,v].Nodup))) = true := by decide

#print axioms partition
#print axioms destinations
#print axioms direction
#print axioms period
end ToN.UnitTable
