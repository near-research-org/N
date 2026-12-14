import UnitTable

/-!
# Photon links in the sign cube

Use the existing half-unit coordinates, doubled as in UnitLinks.
Negative x, y and z turn on the red, green and blue display channels.
These bits classify endpoints. No optical spectrum is put into the bits.
-/
namespace ToN.PhotonChannels
open FTN.Hamilton ToN.Time.Glider ToN.UnitLinks ToN.HurwitzFrame
open N.Pairing.Lattice (halve)
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def rgb (q : V) : Bool × Bool × Bool := (q.x < 0, q.y < 0, q.z < 0)
def change (a b : Bool) : Int := if a == b then 0 else 1
def difference (u v : V) : V :=
  let a := rgb u
  let b := rgb v
  ⟨0, change a.1 b.1, change a.2.1 b.2.1, change a.2.2 b.2.2⟩
def photons := links.filter fun e => (add e.1 e.2).w.natAbs == 2
def packed (e : V × V) := halve (add e.1 e.2)

-- All pairs of halves, including non-neighbours. Each fixed w gives a cube.
theorem cubes :
    photons.length = 24 ∧
    (photons.filter fun e => e.1.w == 1).length = 12 ∧
    (photons.filter fun e => e.1.w == -1).length = 12 ∧
    halves.all (fun u => halves.all fun v =>
      decide (((u,v) ∈ photons ∨ (v,u) ∈ photons) ↔
        u.w = v.w ∧ norm (difference u v) = 1)) = true := by decide

-- The changed channel gives the unsigned axis. The common real sign
-- orients it. Compare to the independent heading of the packed frame.
def checkEdge (e : V × V) : Bool :=
  let u := e.1
  let v := e.2
  let q := packed e
  decide (u ∈ halves ∧ v ∈ halves ∧ u.w = v.w ∧
    norm (difference u v) = 1 ∧
    heading q = scale u.w (difference u v) ∧
    heading q = scale v.w (difference v u) ∧
    unpack q ∈ frameList ∧ pack (unpack q) = q)

theorem headings : photons.all checkEdge = true := by decide

private theorem member {α : Type} {f : α → Bool} {xs : List α} {x : α}
    (ok : xs.all f = true) (h : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    have both (p q : Bool) : (p && q) = true → p = true ∧ q = true := by
      cases p <;> cases q <;> decide
    cases h with
    | head => exact (both _ _ ok).1
    | tail _ t => exact ih (both _ _ ok).2 t

-- The data common to the two endpoints determine the transverse phase.
-- Each channel is +1 for both off, 0 for a change, and −1 for both on.
def shared (a b : Bool) : Int :=
  if a != b then 0 else if a then -1 else 1
def fromColours (u v : V) : V :=
  let a := rgb u
  let b := rgb v
  ⟨0, shared a.1 b.1, shared a.2.1 b.2.1, shared a.2.2 b.2.2⟩

theorem colourReadout :
    photons.all (fun e => decide (fromColours e.1 e.2 = project (packed e))) = true ∧
    sameSet (photons.map packed) (frameList.map pack) = true := by decide

open ToN.Motion SpinProbe.Photon.Field
-- Even the FULL link, including both transverse signs, admits distinct
-- frequencies at the same initial frame. The wavevector scales with s.
theorem modes (e : V × V) (h : e ∈ photons) (s : Int) :
    let f := unpack (packed e)
    let d := f.1
    let A := f.2
    Mode 1 s (scale s d) A (cross d A) ∧
    (∀ v, Carries 1 A (cross d A) v ↔ v = d) := by
  have ev := member (xs := photons) (f := checkEdge) (x := e) headings h
  unfold checkEdge at ev
  have ok := of_decide_eq_true ev
  have fr : unpack (packed e) ∈ frameList := ok.2.2.2.2.2.2.1
  let f := unpack (packed e)
  have frame : PhaseBridge.Frame f.1 (PhaseBridge.pair f.1 f.2) := ⟨fr, rfl⟩
  have m := (PhaseBridge.waveMode frame s (translate origin 0 (scalar 0))).2
  rw [PhaseBridge.fixedSite, Int.mul_zero] at m
  exact m

-- A frequency read off these two endpoints alone would have to agree
-- with every positive rate allowed at the initial frame.
theorem noUniqueRate (e : V × V) (h : e ∈ photons) :
    let f := unpack (packed e)
    let d := f.1
    let A := f.2
    ¬ ∃ r : Int, ∀ s : Int, 0 < s →
      Mode 1 s (scale s d) A (cross d A) → s = r := by
  intro f d A
  rintro ⟨r,H⟩
  have one := H 1 (by decide) (modes e h 1).1
  have two := H 2 (by decide) (modes e h 2).1
  exact (by decide : (1:Int) ≠ 2) (one.trans two.symm)

-- Sample the existing wave at a fixed site one tick after preparation.
-- The sign cube records the projection above. At fixed d the missing
-- real coordinate of the packed frame is already known.
def afterOne (d : V) (f : PhaseBridge.Pair) (s : Int) : V :=
  project (pack (d, (PhaseBridge.wave d f s (translate origin 1 (scalar 0))).1))

theorem sampledRate {d : V} {f : PhaseBridge.Pair} (h : PhaseBridge.Frame d f)
    (s r : Int) : afterOne d f s = afterOne d f r ↔ ∃ k : Int, s = r + 4*k := by
  unfold afterOne
  rw [PhaseBridge.fixedSite, PhaseBridge.fixedSite, FTN.Hamilton.mul_one, FTN.Hamilton.mul_one]
  constructor
  · intro he
    have a := PhaseBridge.frameTurn h s
    have b := PhaseBridge.frameTurn h r
    have full := congrArg (lift (orient d)) he
    have fst := congrArg Prod.snd (injective a.1 b.1 full)
    have snd := a.2.trans ((congrArg (cross d) fst).trans b.2.symm)
    exact (PhaseBridge.aliasIff h s r).mp (Prod.ext fst snd)
  · intro t
    exact congrArg (fun q : PhaseBridge.Pair => project (pack (d,q.1)))
      ((PhaseBridge.aliasIff h s r).mpr t)

#print axioms colourReadout
#print axioms sampledRate
#print axioms noUniqueRate
#print axioms cubes
#print axioms headings
#print axioms modes
end ToN.PhotonChannels
