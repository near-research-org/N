import ParticleFitRadial
import ParticleFitBaryon
import ParticleFitRotating

/-! Live fitting and replay of the preserved spectrum.py catalogue calculation.
Training observations are inputs. All outputs remain conditional fitted-model
calculations; this does not derive their Hamiltonian or parameters from FTN. -/
namespace Physics.ParticleFit.Run
open Lean

def summary (sector : String) (r : Optimizer.FitResult) : Json :=
  Json.mkObj [("kind",toJson ("fit_summary" : String)),
    ("id",toJson ("spectrum.fit." ++ sector)),
    ("status",toJson ("conditional_fit_summary" : String)),("sector",toJson sector),
    ("parameters",toJson r.parameters), ("objective",toJson r.objective),
    ("iterations",toJson r.iterations), ("converged",toJson r.converged),
    ("projected_gradient",toJson r.projectedGradient), ("evaluations",toJson r.evaluations),
    ("termination",toJson r.termination)]

def row (sector id : String) (predicted observed : Float) (training : Bool) : Json :=
  Json.mkObj [("kind",toJson ("prediction" : String)),("sector",toJson sector),
    ("id",toJson id), ("prediction_MeV",toJson predicted), ("observed_MeV",toJson observed),
    ("training",toJson training), ("status",toJson ("conditional_fitted_model" : String))]

def emit (value : Json) : IO Unit := IO.println value.compress

end Physics.ParticleFit.Run
#print axioms Physics.ParticleFit.Run.row

def main (_args : List String) : IO UInt32 := do
  let heavy := Physics.ParticleFit.Radial.fitHeavy 200
  Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.summary "heavy_pairs" heavy)
  let parameters := Physics.ParticleFit.Radial.heavyParameters heavy.parameters
  for c in Physics.ParticleFit.Radial.heavyCases do
    let predicted := Physics.ParticleFit.Radial.prediction parameters c
    if !predicted.isFinite then return 2
    Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.row "heavy_pairs" c.id predicted c.observed
      (Physics.ParticleFit.Data.heavyTraining.contains c.id))
  let light := Physics.ParticleFit.Radial.fitHeavyLight parameters 200
  Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.summary "heavy_light" light)
  let lightParameters := Physics.ParticleFit.Radial.heavyLightParameters parameters light.parameters
  for c in Physics.ParticleFit.Radial.heavyLightCases do
    let predicted := Physics.ParticleFit.Radial.prediction lightParameters c
    if !predicted.isFinite then return 2
    Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.row "heavy_light" c.id predicted c.observed
      (Physics.ParticleFit.Data.heavyLightTraining.contains c.id))
  let rotating := Physics.ParticleFit.Rotating.fit 240
  Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.summary "rotating_light" rotating)
  let shared := Physics.ParticleFit.Rotating.fitShared 240
  Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.summary "rotating_shared_mass_shift" shared)
  let tied := Physics.ParticleFit.Rotating.fitTied 240
  Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.summary "rotating_shift_tied_to_tension" tied)
  for (id,predicted,observed,training) in Physics.ParticleFit.Rotating.lightPredictions rotating.parameters do
    if !predicted.isFinite then return 2
    Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.row "rotating_light" id predicted observed training)
  let baryon := Physics.ParticleFit.Baryon.fit
  Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.summary "baryons" baryon)
  for c in Physics.ParticleFit.Data.baryons do
    let predicted := Physics.ParticleFit.Baryon.prediction baryon.parameters c
    if !predicted.isFinite then return 2
    Physics.ParticleFit.Run.emit (Physics.ParticleFit.Run.row "baryons" c.id predicted c.observed c.training)
  return 0
