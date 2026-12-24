module
prelude
public import Init

/-!
A closed experiment on the Studio lattice. This fragment supports a single
ray or two ordinary rays with opposite phase parity. Exactly one ray in such
a pair has a spatial velocity on each tick. No collision arbitration, extra
neighbors, frozen sites or pending emissions occur in this fragment.
-/

namespace N.World

/-- Cartesian coordinates in lattice units. -/
public abbrev Site := Int × Int × Int

set_option genInjectivity false in
/-- The starting color identifies the whole orbit, even at a white or black turn. -/
public inductive Color where
  | red | green | blue | cyan | magenta | yellow

set_option genInjectivity false in
/-- The displayed phase, with the negative orbits starting at π. -/
public inductive Phase where
  | tau | iota | pi | iotaPrime

/-- A quarter turn of the displayed symbol. -/
@[expose] public def Phase.next : Phase → Phase
  | .tau => .iota
  | .iota => .pi
  | .pi => .iotaPrime
  | .iotaPrime => .tau

/-- A white or black crossing has no free spatial step. -/
@[expose] public def Phase.moves : Phase → Bool
  | .tau | .pi => true
  | .iota | .iotaPrime => false

set_option genInjectivity false in
/-- All data needed to evolve one ordinary ray in this fragment. -/
public structure Ray where
  /-- Base orbit. -/
  base : Color
  /-- Current internal state in the mathematical view. -/
  phase : Phase
  /-- Current lattice site. -/
  pos : Site

set_option genInjectivity false in
/-- Pair order is stable particle ID order. -/
public inductive Scene where
  | single (a : Ray)
  | pair (a b : Ray)

/-- Count edges on a shortest lattice path. -/
@[expose] public def distance (a b : Site) : Nat :=
  (a.1 - b.1).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs

/-- Manhattan separation, including the tick on which contact is first observed. -/
@[expose] public def Scene.gap : Scene → Option Nat
  | .single _ => none
  | .pair a b => some (distance a.pos b.pos)

/-- The mixed interaction has one moving ray and one turning ray. -/
@[expose] public def Scene.valid : Scene → Bool
  | .single _ => true
  | .pair a b => distance a.pos b.pos != 0 && a.phase.moves != b.phase.moves

set_option genInjectivity false in
/-- Everything adjustable is fixed before the first tick. -/
public structure Seed where
  /-- The entire initial scene. -/
  initial : Scene
  /-- Evidence that the supported rules apply. -/
  checked : initial.valid = true

/-- Translate a site by an integer displacement. -/
@[expose] public def plus (a b : Site) : Site :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Free motion from the current polarization in Studio. In particular τ on
cyan is yellow (−z), while τ on red is red (+x). -/
@[expose] public def Ray.velocity (a : Ray) : Site :=
  match a.phase, a.base with
  | .tau, .red | .pi, .green => (1, 0, 0)
  | .tau, .green | .pi, .blue => (0, 1, 0)
  | .tau, .blue | .pi, .red => (0, 0, 1)
  | .pi, .cyan | .tau, .magenta => (-1, 0, 0)
  | .pi, .magenta | .tau, .yellow => (0, -1, 0)
  | .pi, .yellow | .tau, .cyan => (0, 0, -1)
  | .iota, _ | .iotaPrime, _ => (0, 0, 0)

/-- Advance the phase and land at a resolved destination. -/
@[expose] public def turn (a : Ray) (p : Site) : Ray :=
  ⟨a.base, a.phase.next, p⟩

/-- An isolated ray uses its own velocity. -/
@[expose] public def free (a : Ray) : Ray := turn a (plus a.pos a.velocity)

/-- When the mover enters the partner's site, push the partner along its next
velocity, avoiding a head-on exchange. Otherwise it follows into the vacated site. -/
@[expose] public def partner (mover other : Ray) : Ray :=
  let dst := plus mover.pos mover.velocity
  if dst == other.pos then
    let u := (turn other other.pos).velocity
    let push := if plus u mover.velocity == (0, 0, 0) then mover.velocity else u
    turn other (plus other.pos push)
  else turn other mover.pos

/-- One synchronous tick for a valid scene. Both destinations read the old state. -/
@[expose] public def step : Scene → Scene
  | .single a => .single (free a)
  | .pair a b =>
    if distance a.pos b.pos == 1 then
      if a.phase.moves then .pair (free a) (partner a b)
      else .pair (partner b a) (free b)
    else .pair (free a) (free b)

/-- After Start there is no input stream, only a tick number. -/
@[expose] public def Seed.frame (seed : Seed) (t : Nat) : Scene :=
  Nat.repeat step t seed.initial

/-- The origin of each run is its untouched setup. -/
public theorem Seed.start (seed : Seed) : seed.frame 0 = seed.initial := rfl

/-- Reading a frame never modifies its successor. -/
public theorem Seed.advance (seed : Seed) (t : Nat) :
    seed.frame (t + 1) = step (seed.frame t) := rfl

end N.World
