import ParticlesHadron
import ParticlesGeometry

/-! Live Lean replay of all eight simple hyperfine comparisons and eight
baryon comparisons from hadrons.py. This is exact rational arithmetic followed
by Float display; source inputs and fitted/calibration rows remain labelled.
It does not run a subsystem simulation or claim these values follow from FTN. -/
namespace Physics.Particles.Replay
open Lean

def rows : List (String × ℚ × ℚ) := mesonRows ++ baryonRows

theorem row_count : rows.length = 16 := by decide

def floatOfRat (q : ℚ) : Float := q.num.toFloat / q.den.toFloat

def render (row : String × ℚ × ℚ) : Json :=
  Json.mkObj [("id", toJson ("simple_hadron." ++ row.1)),
    ("quantity", toJson row.1),
    ("status", toJson ("conditional_model_calculation" : String)),
    ("prediction_GeV", toJson (floatOfRat row.2.1)),
    ("measured_GeV", toJson (floatOfRat row.2.2)),
    ("ratio", toJson (floatOfRat (row.2.1 / row.2.2))),
    ("prediction_exact", toJson (toString row.2.1)),
    ("measurement_exact", toJson (toString row.2.2))]

end Physics.Particles.Replay

#print axioms Physics.Particles.Replay.row_count

def main (_args : List String) : IO Unit := do
  for row in Physics.Particles.Replay.rows do
    IO.println (Physics.Particles.Replay.render row).compress
