import ToN

/-!
# A table of matter labels and photon frames

An entry of the comparison table consists of a sign pattern s and distinct
generation slots a and b. Read it as row b minus row a. Keeping the ordered
endpoints lets us split this difference at the common half-unit.

This is an identity of the two finite representations in ToN. No scattering
law or conversion of one particle into another is asserted here.
-/
namespace ToN.MatterTable
open FTN.Hamilton N.Pairing.Lattice ToN.Motion ToN.Time.Glider
open Particle.Charge Quarks
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Entry := State × Slot × Slot
def columns : List Slot := [.a,.b,.c]
def entries : List Entry := states.flatMap fun s =>
  columns.flatMap fun src => (columns.filter fun dst => decide (src ≠ dst)).map fun dst => (s,src,dst)

-- All input coordinates are doubled in ToN. Divide exactly once.
def delta (x y : Q Int) := halve (add x (neg y))
def vertex (e : Entry) :=
  delta (HurwitzFamily.row e.2.2 e.1) (HurwitzFamily.row e.2.1 e.1)
def first (e : Entry) :=
  delta (HurwitzMatter.encode e.1) (HurwitzFamily.row e.2.1 e.1)
def second (e : Entry) :=
  delta (HurwitzFamily.row e.2.2 e.1) (HurwitzMatter.encode e.1)
def frame (e : Entry) := (mul (first e) (second e), first e)

-- The selected order is source-to-unit, then unit-to-target. A single
-- vertex without the ordered split leaves both headings possible.
def flip (s : State) : Slot → State
  | .a => {s with r := !s.r}
  | .b => {s with g := !s.g}
  | .c => {s with b := !s.b}
def tick (e : Entry) : Entry := (flip e.1 e.2.1, e.2.2, e.2.1)
def edge (e : Entry) := BirthCube.decode (frame e)

theorem population : entries.length = 96 ∧ entries.Nodup := ⟨rfl,by decide⟩

private theorem each {α : Type} {f : α → Bool} {l : List α}
    (h : l.all f = true) {x : α} (m : x ∈ l) : f x = true := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    have split (p q : Bool) : (p && q) = true → p = true ∧ q = true := by
      cases p <;> cases q <;> decide
    cases m with
    | head => exact (split _ _ h).1
    | tail _ t => exact ih (split _ _ h).2 t

theorem allComparisons (s : State) (src dst : Slot) :
    (s,src,dst) ∈ entries ↔ src ≠ dst := by
  have t : states.all (fun v => columns.all (fun i => columns.all (fun j =>
    decide ((v,i,j) ∈ entries ↔ i ≠ j)))) = true := by decide
  have inside (z : Slot) : z ∈ columns := by cases z <;> decide
  exact of_decide_eq_true (each (each (each t (census.1 s)) (inside src)) (inside dst))

theorem readout {e : Entry} (h : e ∈ entries) :
    frame e ∈ frameList ∧ vertex e = PrimeSquare.sum (frame e) ∧
    vertex e ∈ PrimeSquare.points ∧ (frame e).1 = cross (first e) (second e) ∧
    cross (frame e).1 (first e) = second e := by
  have t : entries.all (fun z => decide (frame z ∈ frameList ∧
    vertex z = PrimeSquare.sum (frame z) ∧ vertex z ∈ PrimeSquare.points ∧
    (frame z).1 = cross (first z) (second z) ∧
    cross (frame z).1 (first z) = second z)) = true := by decide
  exact of_decide_eq_true (each t h)

theorem dynamics {e : Entry} (h : e ∈ entries) :
    tick e ∈ entries ∧ edge (tick e) = BirthCube.forward (edge e) ∧
    (frame (tick e)).1 = (frame e).1 ∧
    vertex (tick e) = mul (vertex e) (frame e).1 ∧
    vertex (tick (tick e)) = neg (vertex e) ∧
    tick (tick (tick (tick e))) = e := by
  have t : entries.all (fun z => decide (tick z ∈ entries ∧
    edge (tick z) = BirthCube.forward (edge z) ∧
    (frame (tick z)).1 = (frame z).1 ∧
    vertex (tick z) = mul (vertex z) (frame z).1 ∧
    vertex (tick (tick z)) = neg (vertex z) ∧
    tick (tick (tick (tick z))) = z)) = true := by decide
  exact of_decide_eq_true (each t h)

theorem fourPerFrame {f} (h : f ∈ frameList) :
    (entries.filter fun e => decide (frame e = f)).length = 4 := by
  have t : frameList.all (fun y => decide
    ((entries.filter fun e => decide (frame e = y)).length = 4)) = true := by decide
  exact of_decide_eq_true (each t h)

theorem eightPerVertex {p} (h : p ∈ PrimeSquare.points) :
    (entries.filter fun e => decide (vertex e = p)).length = 8 := by
  have t : PrimeSquare.points.all (fun y => decide
    ((entries.filter fun e => decide (vertex e = y)).length = 8)) = true := by decide
  exact of_decide_eq_true (each t h)

theorem examplePair :
    vertex (empty,.a,.c) = add i (neg k) ∧ (frame (empty,.a,.c)).1 = j ∧
    vertex (partner empty,.a,.c) = vertex (empty,.a,.c) := by decide

#print axioms population
#print axioms allComparisons
#print axioms readout
#print axioms dynamics
#print axioms fourPerFrame
#print axioms eightPerVertex
#print axioms examplePair
end ToN.MatterTable
