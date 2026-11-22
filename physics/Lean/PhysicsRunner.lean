import FTN
import RelativityTranspiled
import Cl3SpinTranspiled
import Lean.Data.Json

open Lean
open FTN

namespace PhysicsRunner

structure EvaluationRow where
  id : String
  area : String
  quantity : String
  status : String
  units : String
  algebraic_source : String
  note : String
  deriving ToJson

/-- Proposed readings of retained N3D identities. Each needs a physical bridge. -/
def rows : List EvaluationRow := [
  { id := "relativity.ives_stilwell.botermann2014"
    area := "relativity"
    quantity := "Ives-Stilwell longitudinal Doppler parameter epsilon"
    status := "missing_physical_bridge"
    units := "1"
    algebraic_source := "Relativity.ftn_run_1"
    note := "Connect the algebraic clock product to the laboratory transition frequencies and the fitted Doppler parameter." },
  { id := "gravity.microscope.eta_ti_pt"
    area := "gravity"
    quantity := "MICROSCOPE titanium-platinum Eotvos parameter eta"
    status := "missing_physical_bridge"
    units := "1"
    algebraic_source := "Cl3_spin.ftn_run_3"
    note := "Derive the free-fall accelerations of both materials from the algebra." },
  { id := "gravity.gw170817.absolute_speed_difference"
    area := "gravity"
    quantity := "GW170817 fractional gravitational vs electromagnetic speed difference |c_gw/c_em - 1|"
    status := "missing_physical_bridge"
    units := "1"
    algebraic_source := "Cl3_spin.ftn_run_2"
    note := "Derive propagation for both signals from the algebra and identify their speeds." },
  { id := "gravity.cassini.gamma_minus_one"
    area := "gravity"
    quantity := "Cassini PPN parameter gamma - 1"
    status := "missing_physical_bridge"
    units := "1"
    algebraic_source := "Cl3_spin.ftn_run_1"
    note := "Derive the spacetime response to solar mass and its radio time delay." }
]

theorem candidate_count : rows.length = 4 := by
  decide

#print axioms candidate_count

end PhysicsRunner

def main (_args : List String) : IO Unit := do
  for row in PhysicsRunner.rows do
    IO.println (Lean.toJson row).compress
