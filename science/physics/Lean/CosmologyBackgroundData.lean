import FTN

/-!
Executable port of the full-universe `ToE/src/suite/lock_cosmology.py` solver.
The 200001-point log-scale-factor grid, trapezoidal cumulative integrals,
linear interpolation and early-time corrections are preserved. The data
selection and fitted additive supernova offset are also unchanged.

This calculation ASSUMES spatial flatness, a^-3 matter and a^-4 radiation
density, the supplied physical densities/constants, the supplied sound-speed
and baryon-drag law, and constant Lambda in the third case. None of those
inputs is asserted here to follow from FTN. The Float evaluation is numerical;
compilation does not certify its integration error or physical interpretation.

The original source also samples an isotropic pull factor using a random
million-direction sample. That Monte Carlo diagnostic is not an input to
this background solver and is not replaced by a fictitious replicated sample.
Exact isotropic averaging is a separate real-arithmetic result.
-/
namespace Physics.CosmologyBackgroundData
open Lean

structure Observation where
  z : Float
  mu : Float
  err : Float

-- Same parser and data selection as CosmologyData; kept local because that
-- standalone executable owns its own root `main` declaration.
def fields (s : String) : Array String :=
  ((s.replace "\t" " ").splitOn " ").filter (fun s => !s.isEmpty) |>.toArray

def number (s : String) : IO Float := do
  match Json.parse s with
  | .error e => throw (IO.userError s!"Invalid number {s}: {e}")
  | .ok j =>
    match Float.fromJson? j with
    | .error e => throw (IO.userError s!"Invalid float {s}: {e}")
    | .ok x => pure x

def readObservations (path : System.FilePath) : IO (Array Observation) := do
  let text ← IO.FS.readFile path
  let lines := (text.splitOn "\n").filter (fun l => !l.trimAscii.toString.isEmpty)
  let header := fields (lines.head!)
  let column (name : String) : IO Nat := do
    let n := header.toList.idxOf name
    if n ≥ header.size then throw (IO.userError s!"Missing column {name}")
    pure n
  let iz ← column "zHD"
  let im ← column "MU_SH0ES"
  let ie ← column "MU_SH0ES_ERR_DIAG"
  let ic ← column "IS_CALIBRATOR"
  let mut result := #[]
  for line in lines.drop 1 do
    let row := fields line
    if row.size != header.size then throw (IO.userError "Malformed Pantheon row")
    let z ← number row[iz]!
    let cal ← number row[ic]!
    if z > 0.01 && cal == 0 then
      let mu ← number row[im]!
      let err ← number row[ie]!
      if err ≤ 0 then throw (IO.userError "Nonpositive distance uncertainty")
      result := result.push ⟨z,mu,err⟩
  if result.isEmpty then throw (IO.userError "No selected supernova data")
  return result

def piApprox : Float := 3.141592653589793
def gravitationalConstant : Float := 6.674e-11
def cLight : Float := 2.998e8
def secondsPerYear : Float := 3.156e7
def metresPerMpc : Float := 3.0857e22
def densityUnit : Float := 1.878e-26
def radiationDensity : Float := 4.645e-31*1.6918
def temperatureToday : Float := 2.348e-4
def recombinationRedshift : Float := 1090
def baryonDensity : Float := 0.0224
def gridPoints : Nat := 200001
def log10 (x : Float) : Float := x.log / (10 : Float).log

structure Integrands where
  hubble : Float
  time : Float
  distance : Float
  sound : Float

def integrands (wm wL logA : Float) : Integrands := Id.run do
  let a := logA.exp
  let rm := wm*densityUnit
  let rL := wL*densityUnit
  let h := (8*piApprox*gravitationalConstant/3 *
    (rm/a.pow 3 + radiationDensity/a.pow 4 + rL)).sqrt
  let f := cLight/(a*h)
  let r := baryonDensity*31500*(2.7255/2.7 : Float).pow (-4)*a
  return ⟨h,1/h,f,f/(3*(1+r)).sqrt⟩

structure Background where
  logA : Array Float
  times : Array Float
  distances : Array Float
  sounds : Array Float
  hubbleToday : Float

def background (wm wL : Float) : Background := Id.run do
  let start := (1e-12 : Float).log
  let step := (0-start)/(gridPoints-1).toFloat
  let first := integrands wm wL start
  let earlyTime := 1/(2*first.hubble)
  let earlySound := first.sound
  let mut logs := #[start]
  let mut times := #[earlyTime]
  let mut distances := #[0]
  let mut sounds := #[earlySound]
  let mut prevLog := start
  let mut prev := first
  let mut timeSum := 0
  let mut distanceSum := 0
  let mut soundSum := 0
  for i in [1:gridPoints] do
    -- numpy.linspace explicitly writes the endpoint.
    let logA := if i+1 == gridPoints then 0 else i.toFloat*step+start
    let current := integrands wm wL logA
    let dl := logA-prevLog
    timeSum := timeSum + 0.5*(current.time+prev.time)*dl
    distanceSum := distanceSum + 0.5*(current.distance+prev.distance)*dl
    soundSum := soundSum + 0.5*(current.sound+prev.sound)*dl
    logs := logs.push logA
    times := times.push (timeSum+earlyTime)
    distances := distances.push distanceSum
    sounds := sounds.push (soundSum+earlySound)
    prevLog := logA
    prev := current
  return ⟨logs,times,distances,sounds,prev.hubble⟩

/-- Piecewise linear interpolation, with numpy.interp's endpoint clamping. -/
def interpolate (x : Float) (xs ys : Array Float) : Float := Id.run do
  let last := xs.size-1
  if x ≤ xs[0]! then return ys[0]!
  if x ≥ xs[last]! then return ys[last]!
  let mut lo := 0
  let mut hi := last
  while hi-lo > 1 do
    let mid := (lo+hi)/2
    if xs[mid]! ≤ x then lo := mid else hi := mid
  let slope := (ys[hi]!-ys[lo]!)/(xs[hi]!-xs[lo]!)
  return slope*(x-xs[lo]!)+ys[lo]!

def distanceAt (b : Background) (a : Float) : Float :=
  b.distances[b.distances.size-1]! - interpolate a.log b.logA b.distances

/-- Same analytically fitted additive offset and diagonal-error objective. -/
def supernovaChi (data : Array Observation) (b : Background) : Float := Id.run do
  let mut offsets : Array (Float × Float) := #[]
  let mut sumW := 0
  let mut sumWX := 0
  for d in data do
    let dl := distanceAt b (1/(1+d.z))*(1+d.z)/metresPerMpc
    let off := d.mu-(5*log10 dl+25)
    let w := 1/(d.err*d.err)
    offsets := offsets.push (off,w)
    sumW := sumW+w
    sumWX := sumWX+w*off
  let sh := sumWX/sumW
  return offsets.foldl (fun total (off,w) => total+w*(off-sh)*(off-sh)) 0

def universeStatistics (data : Array Observation) (wm wL : Float) : List (String × Float) :=
  let b := background wm wL
  let recombinationA := 1/(1+recombinationRedshift)
  let tb := interpolate (temperatureToday/0.08e6).log b.logA b.times
  let tr := interpolate recombinationA.log b.logA b.times
  let rs := interpolate recombinationA.log b.logA b.sounds
  [("zeq",wm*densityUnit/radiationDensity-1), ("tb",tb),
   ("tr",tr/secondsPerYear/1e3),
   ("lA",piApprox*distanceAt b recombinationA/rs),
   ("age",b.times[b.times.size-1]!/secondsPerYear/1e9),
   ("H0",b.hubbleToday*metresPerMpc/1e3),
   ("chi",supernovaChi data b)]

def emit (id : String) (data : Array Observation) (wm wL : Float) : IO Unit :=
  IO.println ((Json.mkObj [
    ("id",toJson id),
    ("status",toJson "conditional_global_model_calculation"),
    ("observations",toJson data.size),
    ("grid_points",toJson gridPoints),
    ("inputs",Json.mkObj [("omega_m",toJson wm),("omega_lambda",toJson wL),
      ("omega_b",toJson baryonDensity),("supernova_offset",toJson "fitted")]),
    ("statistics",Json.mkObj ((universeStatistics data wm wL).map fun (k,v) => (k,toJson v)))]).compress)

def run (path : System.FilePath) : IO Unit := do
  let data ← readObservations path
  emit "background_visible_matter" data baryonDensity 0
  emit "background_total_matter" data 0.143 0
  emit "background_total_matter_constant_lambda" data 0.143 0.313

end Physics.CosmologyBackgroundData

#print axioms Physics.CosmologyBackgroundData.universeStatistics

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => Physics.CosmologyBackgroundData.run path; pure 0
  | _ => throw (IO.userError "Expected path to Pantheon+ data file")
