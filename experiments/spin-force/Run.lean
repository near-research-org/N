import FTN
import Lean

/-! Numerical evaluation of the actual experimental Isomorphism transition.
Arithmetic reference values occur only in this observer, never in the transition.
All currently born centers participate; no subset evolution is performed. -/
open Lean N.Isomorphism

def vectorJson (v : Vec) : Json := toJson [v.x, v.y, v.z]

def bodyJson (tick : Nat) (b : Body) : Json := Json.mkObj [
  ("label", toJson b.label), ("position", vectorJson b.pos),
  ("orientation", vectorJson b.spin), ("velocity", vectorJson b.velocity),
  ("distance_from_home", toJson b.pos.norm), ("spin_norm", toJson b.spin.norm),
  ("home", toJson b.home), ("scheduled_home", toJson (tick % b.label == 0)),
  ("returns", toJson b.returns)]

def stateJson (s : State) : Json :=
  let births := s.bodies.toList.filterMap fun b => if b.label == 1 then none else some b.label
  let reference := (List.range (s.tick+1)).filter fun p => decide (p ∈ N.tickBirths s.tick)
  Json.mkObj [
    ("tick", toJson s.tick), ("born", toJson s.born), ("homes", toJson s.homes),
    ("births", toJson births), ("reference_births", toJson reference),
    ("spin", toJson s.spin), ("reference_spin", toJson (N.tickSpin s.tick)),
    ("accumulated", toJson s.accumulated),
    ("reference_accumulated", toJson (N.tickForce s.tick)),
    ("bodies", Json.arr (s.bodies.map (bodyJson s.tick)))]

def caseJson (cfg : Config) (ticks : Nat) : Json :=
  let (states, failure) := run cfg ticks
  Json.mkObj [
    ("mode", toJson (if cfg.motion == .rolling then "rolling" else "inertial")),
    ("kappa", toJson cfg.kappa), ("gamma", toJson cfg.gamma),
    ("speed", toJson cfg.speed), ("substeps", toJson cfg.substeps),
    ("reach_scale", toJson cfg.reachScale), ("collision_epsilon", toJson cfg.collisionEps),
    ("home_tolerance", toJson cfg.homeTolerance), ("requested_ticks", toJson ticks),
    ("failure", toJson failure), ("states", Json.arr (states.map stateJson))]

def sourceChecks : Json := Id.run do
  let x := Vec.red
  let z : Vec := ⟨0, 0, 1⟩
  let i : Body := ⟨1, z, z, Vec.zero, 1, false⟩
  let j : Body := ⟨2, Vec.zero, z, Vec.zero, 1, true⟩
  let fieldJson := fun result => match result with
    | Except.ok (b, f) => Json.mkObj [("field", vectorJson b), ("force", vectorJson f)]
    | Except.error e => Json.mkObj [("error", toJson e)]
  return Json.mkObj [
    ("aligned_on_line", fieldJson (fields {} 2 #[i,j] i)),
    ("parallel_side_by_side", fieldJson (fields {} 2 #[{i with pos := x},j] {i with pos := x})),
    ("full_initial_population", fieldJson (fields {} 1 #[i] i)),
    ("collision_is_rejected", toJson (match fields {} 2 #[{i with pos := Vec.zero},j]
      {i with pos := Vec.zero} with | .error _ => true | .ok _ => false)),
    ("zero_substeps_rejected", toJson (match advance {substeps := 0} empty with
      | .error _ => true | .ok _ => false))]

def main : IO Unit := do
  IO.println (Json.compress (Json.mkObj [("source_checks", sourceChecks)]))
  for motion in [Motion.rolling, Motion.inertial] do
    for kappa in ([0, 0.25, 1, 4] : List Float) do
      for steps in [64, 256, 1024] do
        IO.println (Json.compress (caseJson {motion, kappa, substeps := steps} 8))
    IO.println (Json.compress (caseJson {motion, homeTolerance := 1e-4} 8))

#print axioms N.Isomorphism
