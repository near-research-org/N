import NuclearFitModel

/-!
Executable port of the preserved nuclei.py liquid-drop fit. The same nine
training nuclei, four fitted coefficients, fixed Coulomb coefficient and
unweighted residuals are used. Since this objective is linear least squares,
column-scaled normal equations replace SciPy's nonlinear least_squares call.
Floating-point solving is numerical, not a kernel-certified optimizer.

The equations, radius and calibration are conditional model inputs. Evaluating
this model is not a subsystem evolution of FTN or an FTN nuclear prediction.
The original A < 12 exclusion is retained explicitly for every catalogue row.
-/
namespace Physics.NuclearFitData
open Lean

def trainingNames : List String :=
  ["o16", "n14", "al27", "ca40", "fe56", "zr90", "sn120", "pb208", "u238"]

theorem training_names_count : trainingNames.length = 9 := by decide

structure Observation where
  id : String
  massNumber : Nat
  chargeNumber : Nat
  observed : Float
  training : Bool
  deriving Repr

def require {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def readObservations (path : System.FilePath) : IO (Array Observation) := do
  let data ← require (Json.parse (← IO.FS.readFile path))
  let entries ← require ((← require (data.getObjVal? "entries")).getArr?)
  let mut result := #[]
  for entry in entries do
    let id ← require ((← require (entry.getObjVal? "id")).getStr?)
    let nuclide ← require (entry.getObjVal? "nuclide")
    let a ← require ((← require (nuclide.getObjVal? "A")).getNat?)
    let z ← require ((← require (nuclide.getObjVal? "Z")).getNat?)
    let n ← require ((← require (nuclide.getObjVal? "N")).getNat?)
    let observed ← require (Float.fromJson? (← require (entry.getObjVal? "value")))
    if a == 0 || z+n != a || !observed.isFinite || observed ≤ 0 then
      throw (IO.userError s!"Invalid nuclear observation {id}")
    let training := trainingNames.contains ((id.splitOn ".").getLast!)
    result := result.push ⟨id,a,z,observed,training⟩
  return result

/-- The original supplied radius and electromagnetic conversion constant. -/
def coulomb : Float := 0.6 * 1.43996 / 1.29

def pairingSign (a z : Nat) : Float :=
  if z % 2 == 0 && (a-z) % 2 == 0 then 1
  else if z % 2 == 1 && (a-z) % 2 == 1 then -1 else 0

/-- Coefficients of (aV,aS,aA,aP), in keV per nucleon, exactly as in nuclei.py. -/
def features (o : Observation) : Array Float :=
  let a := o.massNumber.toFloat
  let z := o.chargeNumber.toFloat
  let scale := 1000/a
  #[scale*a, -scale*a.pow (2/3), -scale*(a-2*z)*(a-2*z)/a,
    scale*pairingSign o.massNumber o.chargeNumber/a.sqrt]

def fixedTerm (o : Observation) : Float :=
  let a := o.massNumber.toFloat
  let z := o.chargeNumber.toFloat
  (-1000*coulomb*z*(z-1)/(a*a.pow (1/3)))

def dot (a b : Array Float) : Float := Id.run do
  let mut total : Float := 0
  for i in [:a.size] do total := total+a[i]!*b[i]!
  return total

def modelValue (p : Array Float) (o : Observation) : Float :=
  fixedTerm o + dot (features o) p

/-- Partial-pivot Gaussian elimination on the scaled four-column design. -/
def solve (matrix : Array (Array Float)) (rhs : Array Float) : Except String (Array Float) := do
  let n := rhs.size
  if matrix.size != n || matrix.any (fun r => r.size != n) then
    throw "Linear system dimension mismatch"
  let mut a := matrix
  let mut b := rhs
  for k in [:n] do
    let mut pivot := k
    for i in [k+1:n] do
      if (a[i]!)[k]!.abs > (a[pivot]!)[k]!.abs then pivot := i
    if (a[pivot]!)[k]!.abs < 1.0e-14 then throw "Singular nuclear training design"
    let oldRow := a[k]!
    a := (a.set! k a[pivot]!).set! pivot oldRow
    let oldB := b[k]!
    b := (b.set! k b[pivot]!).set! pivot oldB
    for i in [k+1:n] do
      let factor := (a[i]!)[k]!/(a[k]!)[k]!
      let mut row := a[i]!
      for j in [k:n] do row := row.set! j (row[j]!-factor*(a[k]!)[j]!)
      a := a.set! i row
      b := b.set! i (b[i]!-factor*b[k]!)
  let mut x := Array.replicate n (0 : Float)
  for t in [:n] do
    let i := n-1-t
    let mut residual := b[i]!
    for j in [i+1:n] do residual := residual-(a[i]!)[j]!*x[j]!
    x := x.set! i (residual/(a[i]!)[i]!)
  if x.any (fun v => !v.isFinite) then throw "Non-finite nuclear fit"
  return x

def fit (observations : Array Observation) : Except String (Array Float) := do
  let training := observations.filter (·.training)
  if training.size != 9 then throw "Expected all nine original training nuclei"
  let rows := training.map features
  let scales := (Array.range 4).map fun k => rows.foldl (fun s row => max s row[k]!.abs) 0
  if scales.any (· ≤ 0) then throw "Zero training column"
  let design := rows.map fun row => (Array.range 4).map fun k => row[k]!/scales[k]!
  let target := training.map fun o => o.observed-fixedTerm o
  let gram := (Array.range 4).map fun i => (Array.range 4).map fun j =>
    design.foldl (fun s row => s+row[i]!*row[j]!) 0
  let rhs := (Array.range 4).map fun i =>
    ((Array.range training.size).map fun j => (design[j]!)[i]!*target[j]!).foldl (·+·) 0
  let scaled ← solve gram rhs
  return (Array.range 4).map fun i => scaled[i]!/scales[i]!

def stationarityError (data : Array Observation) (p : Array Float) : Float :=
  ((Array.range 4).map fun k =>
    let numerator := data.foldl (fun s o => s+(features o)[k]!*(modelValue p o-o.observed)) 0
    let denominator := data.foldl (fun s o => s+((features o)[k]!*o.observed).abs) 0
    numerator.abs / max 1 denominator).foldl max 0

def median (xs : Array Float) : Float :=
  let ys := (xs.toList.mergeSort (· ≤ ·)).toArray
  if ys.isEmpty then 0 else if ys.size % 2 == 1 then ys[ys.size/2]!
  else (ys[ys.size/2-1]!+ys[ys.size/2]!)/2

def render (p : Array Float) (o : Observation) : Json :=
  let value := modelValue p o
  let eligible := o.massNumber ≥ 12
  let status := if !eligible then "outside_model_domain"
    else if o.training then "conditional_training_fit" else "conditional_holdout_prediction"
  Json.mkObj [("id",toJson o.id),("status",toJson status),
    ("A",toJson o.massNumber),("Z",toJson o.chargeNumber),("train",toJson o.training),
    ("units",toJson ("keV/nucleon" : String)),("model_value",toJson value),
    ("prediction",if eligible then toJson value else Json.null),
    ("observed_value",toJson o.observed),("model_minus_observed",toJson (value-o.observed)),
    ("relative_model_error",toJson ((value-o.observed)/o.observed))]

def run (path : System.FilePath) : IO Unit := do
  let data ← readObservations path
  if data.size != 35 then throw (IO.userError "Expected 35 catalogue nuclei")
  let p ← require (fit data)
  let training := data.filter (·.training)
  let error := stationarityError training p
  if !error.isFinite || error > 1.0e-10 then
    throw (IO.userError s!"Nuclear normal-equation residual {error} exceeds tolerance")
  let holdout := data.filter fun o => o.massNumber ≥ 12 && !o.training
  let relative := holdout.map fun o => ((modelValue p o-o.observed)/o.observed).abs
  let loss := training.foldl (fun s o => s+(modelValue p o-o.observed)^2) 0
  for o in data do
    if !(modelValue p o).isFinite then throw (IO.userError s!"Non-finite nuclear value {o.id}")
    IO.println (render p o).compress
  IO.println (Json.mkObj [("id",toJson ("nuclear.fit.summary" : String)),
    ("status",toJson ("conditional_model_fit_summary" : String)),
    ("statistics",Json.mkObj [("aV_MeV",toJson p[0]!), ("aS_MeV",toJson p[1]!),
      ("aA_MeV",toJson p[2]!), ("aP_MeV",toJson p[3]!), ("aC_MeV",toJson coulomb),
      ("training_rows",toJson training.size),("holdout_rows",toJson holdout.size),
      ("excluded_rows",toJson (data.filter (fun o => o.massNumber < 12)).size),
      ("training_loss_keV2",toJson loss),("normal_equation_relative_residual",toJson error),
      ("median_holdout_relative_error",toJson (median relative))])]).compress

end Physics.NuclearFitData

#print axioms Physics.NuclearFitData.training_names_count

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => Physics.NuclearFitData.run path; pure 0
  | _ => throw (IO.userError "Expected nuclei catalogue JSON path")
