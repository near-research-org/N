import HurwitzTable

/-!
Four ordered coordinate axes. The extra axis is the real quaternion unit.
Rows use doubled coordinates. Differences, split legs and headings use
ordinary integral coordinates. All claims concern these finite lists.
-/
namespace ToN.FourAxes
open FTN.Hamilton N.Pairing.Lattice ToN.Time.Glider
open Particle.Charge Quarks
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

-- none = 1, some a/b/c = i/j/k.
abbrev Axis := Option Slot
abbrev Entry := State × Axis × Axis
def axes : List Axis := none :: MatterTable.columns.map some

def digit (s : State) : Axis → Bool
  | none => s.h
  | some slot => HurwitzFamily.digit slot s

def basis : Axis → Q Int
  | none => scalar 1
  | some slot => axis slot

def leg (s : State) (a : Axis) :=
  scale (HurwitzMatter.sign (digit s a)) (basis a)
def row (s : State) (a : Axis) := add (HurwitzMatter.encode s) (scale 2 (leg s a))
def first (e : Entry) := neg (leg e.1 e.2.1)
def second (e : Entry) := leg e.1 e.2.2
def vertex (e : Entry) := add (first e) (second e)
def heading (e : Entry) := mul (conj (second e)) (first e)
def frame (e : Entry) := (vertex e, heading e)

def flip (s : State) : Axis → State
  | none => partner s
  | some slot => MatterTable.flip s slot
def tick (e : Entry) : Entry := (flip e.1 e.2.1, e.2.2, e.2.1)

def entries : List Entry := states.flatMap fun s =>
  axes.flatMap fun a => (axes.filter fun b => decide (a ≠ b)).map fun b => (s,a,b)
def lift (e : MatterTable.Entry) : Entry := (e.1, some e.2.1, some e.2.2)
def touchesReal (e : Entry) := e.2.1.isNone || e.2.2.isNone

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

theorem population : entries.length = 192 ∧ entries.Nodup ∧
    (entries.filter fun e => !touchesReal e) = MatterTable.entries.map lift ∧
    (entries.filter touchesReal).length = 96 := ⟨rfl,by decide,rfl,rfl⟩

theorem allComparisons (s : State) (a b : Axis) :
    (s,a,b) ∈ entries ↔ a ≠ b := by
  have t : states.all (fun v => axes.all (fun i => axes.all (fun j =>
    decide ((v,i,j) ∈ entries ↔ i ≠ j)))) = true := by decide
  have inside (z : Axis) : z ∈ axes := by
    match z with
    | none => decide
    | some slot => cases slot <;> decide
  exact of_decide_eq_true (each (each (each t (census.1 s)) (inside a)) (inside b))

theorem original {e} (h : e ∈ MatterTable.entries) :
    vertex (lift e) = MatterTable.vertex e ∧
    heading (lift e) = (MatterTable.frame e).1 ∧ tick (lift e) = lift (MatterTable.tick e) := by
  have t : MatterTable.entries.all (fun z => decide (
    vertex (lift z) = MatterTable.vertex z ∧
    heading (lift z) = (MatterTable.frame z).1 ∧ tick (lift z) = lift (MatterTable.tick z))) = true := by decide
  exact of_decide_eq_true (each t h)

theorem readout {e} (h : e ∈ entries) :
    scale 2 (vertex e) = add (row e.1 e.2.2) (neg (row e.1 e.2.1)) ∧
    scale 2 (vertex e) ∈ HurwitzShells.primes ∧ norm (vertex e) = 2 ∧
    (touchesReal e = true ↔ (vertex e).w ≠ 0) := by
  have t : entries.all (fun z => decide (
    scale 2 (vertex z) = add (row z.1 z.2.2) (neg (row z.1 z.2.1)) ∧
    scale 2 (vertex z) ∈ HurwitzShells.primes ∧ norm (vertex z) = 2 ∧
    (touchesReal z = true ↔ (vertex z).w ≠ 0))) = true := by decide
  exact of_decide_eq_true (each t h)

theorem eightPerPrime {p} (h : p ∈ HurwitzShells.primes) :
    (entries.filter fun e => decide (scale 2 (vertex e) = p)).length = 8 := by
  have t : HurwitzShells.primes.all (fun y => decide
    ((entries.filter fun e => decide (scale 2 (vertex e) = y)).length = 8)) = true := by decide
  exact of_decide_eq_true (each t h)

theorem dynamics {e} (h : e ∈ entries) :
    tick e ∈ entries ∧ heading (tick e) = heading e ∧
    mul (heading e) (heading e) = scalar (-1) ∧
    vertex (tick e) = mul (vertex e) (heading e) ∧
    vertex (tick (tick e)) = neg (vertex e) ∧
    tick (tick (tick (tick e))) = e := by
  have t : entries.all (fun z => decide (
    tick z ∈ entries ∧ heading (tick z) = heading z ∧
    mul (heading z) (heading z) = scalar (-1) ∧
    vertex (tick z) = mul (vertex z) (heading z) ∧
    vertex (tick (tick z)) = neg (vertex z) ∧
    tick (tick (tick (tick z))) = z)) = true := by decide
  exact of_decide_eq_true (each t h)

def frames : List (Q Int × Q Int) :=
  entries.foldl (fun fs e => if frame e ∈ fs then fs else frame e :: fs) []

theorem frameCount : frames.length = 48 ∧ frames.Nodup ∧
    entries.all (fun e => decide (frame e ∈ frames)) = true := by decide

theorem fourPerFrame {f} (h : f ∈ frames) :
    (entries.filter fun e => decide (frame e = f)).length = 4 := by
  have t : frames.all (fun y => decide
    ((entries.filter fun e => decide (frame e = y)).length = 4)) = true := by decide
  exact of_decide_eq_true (each t h)

-- Equality of quaternion codes only. For the order 1 → j, use h = true
-- and the opposite of the direction bit for the j coordinate.
theorem directionCodes (bit : Bool) :
    vertex (⟨true,false,!bit,false⟩, none, some .b) = HurwitzSpectrum.wDirection bit ∧
    (entries.filter fun e => decide (vertex e = HurwitzSpectrum.wDirection bit)).length = 8 := by
  cases bit <;> decide

#print axioms frameCount
#print axioms fourPerFrame
#print axioms directionCodes
#print axioms population
#print axioms allComparisons
#print axioms original
#print axioms readout
#print axioms eightPerPrime
#print axioms dynamics
end ToN.FourAxes
