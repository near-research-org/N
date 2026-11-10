import FTN

/-!
Executable scalar comparisons from ToE/src/suite/strongfield.py and radiation.py.
This ports the existing conditional formulas and recorded reference values;
it does not derive the assumed clock/index law or quadrupole coefficient from
FTN. Supplied binary masses, eccentricities, periods, physical constants and
measurement uncertainties remain inputs. Recorded observations are not fetched
or updated here. No tidal-ring or kicked-loop subsystem simulation is used.

Numerical adaptations: the bounded scalar minimum on [0.5,10] uses 60 golden-
section iterations instead of scipy's bounded optimizer. Radiation uses the
same 20001-point trapezoidal angular grid; summation is sequential rather than
NumPy's reduction. Float calculations have empirical parity checks, not
kernel-certified error bounds. Exact analytical statements live separately.
-/
namespace Physics.GravityObservationData
open Lean

def piApprox : Float := 3.141592653589793
def clockRate (r : Float) : Float := (-1/r).exp
def captureImpact (r : Float) : Float := r*(2/r).exp

structure Minimum where
  radius : Float
  impact : Float

def captureMinimum : Minimum := Id.run do
  let ratio := ((5 : Float).sqrt-1)/2
  let mut lo := 0.5
  let mut hi := 10
  let mut x := hi-ratio*(hi-lo)
  let mut y := lo+ratio*(hi-lo)
  let mut fx := captureImpact x
  let mut fy := captureImpact y
  for _ in [:60] do
    if fx < fy then
      hi := y
      y := x
      fy := fx
      x := hi-ratio*(hi-lo)
      fx := captureImpact x
    else
      lo := x
      x := y
      fx := fy
      y := lo+ratio*(hi-lo)
      fy := captureImpact y
  let radius := (lo+hi)/2
  return ⟨radius,captureImpact radius⟩

def angularGridPoints : Nat := 20001

def kinkIntegrand (theta : Float) : Float :=
  let side := theta.sin
  side*side*2*piApprox*theta.sin

/-- The original normalized q=a=c=1 angular energy-flow calculation. -/
def normalizedKinkPower : Float := Id.run do
  let step := piApprox/(angularGridPoints-1).toFloat
  let mut previousTheta := 0
  let mut previousValue := kinkIntegrand 0
  let mut acc := 0
  for i in [1:angularGridPoints] do
    let theta := if i+1 == angularGridPoints then piApprox else i.toFloat*step
    let value := kinkIntegrand theta
    acc := acc+(value+previousValue)/2*(theta-previousTheta)
    previousTheta := theta
    previousValue := value
  return 1/(4*piApprox)*acc

def gravitationalConstant : Float := 6.6743e-11
def solarMass : Float := 1.98847e30
def lightSpeed : Float := 299792458

def periodDerivative (periodDays eccentricity primaryMass companionMass : Float) : Float :=
  let period := periodDays*86400
  let t := gravitationalConstant*solarMass/lightSpeed.pow 3
  let f := (1+73/24*eccentricity.pow 2+37/96*eccentricity.pow 4) /
    (1-eccentricity*eccentricity).pow 3.5
  (-192)*piApprox/5*(2*piApprox*t/period).pow (5/3)*f*primaryMass*companionMass /
    (primaryMass+companionMass).pow (1/3)

def emit (id : String) (statistics : List (String × Float))
    (inputs : List (String × Float) := []) : IO Unit :=
  IO.println ((Json.mkObj [
    ("id",toJson id),
    ("status",toJson "conditional_global_model_calculation"),
    ("inputs",Json.mkObj (inputs.map fun (k,v) => (k,toJson v))),
    ("statistics",Json.mkObj (statistics.map fun (k,v) => (k,toJson v)))]).compress)

def emitBinary (id : String) (periodDays eccentricity primaryMass companionMass
    measured uncertainty : Float) : IO Unit := do
  let p := periodDerivative periodDays eccentricity primaryMass companionMass
  emit id [
    ("period_derivative",p),("measured",measured),("uncertainty",uncertainty),
    ("measured_over_calculated",measured/p),("calculated_minus_measured",p-measured),
    ("residual_in_recorded_sigma",(p-measured)/uncertainty)] [
    ("period_days",periodDays),("eccentricity",eccentricity),
    ("primary_mass_solar",primaryMass),("companion_mass_solar",companionMass)]

def run : IO Unit := do
  for (id,r) in #[("r_2",2.0),("r_1",1.0),("r_0_5",0.5),("r_0_1",0.1)] do
    emit ("strongfield_clock_"++id) [("radius_gm_over_c2",r),("clock_rate",clockRate r)]
  let m := captureMinimum
  let exact := 2*(1 : Float).exp
  let gr := 3*(3 : Float).sqrt
  let delta := m.impact/gr-1
  let referenceDelta := -0.08
  let referenceError := 0.09
  emit "strongfield_capture" [
    ("minimizing_radius",m.radius),("capture_impact",m.impact),("analytic_2e",exact),
    ("schwarzschild_impact",gr),("capture_ratio",m.impact/gr),("deviation",delta),
    ("recorded_eht_delta",referenceDelta),("recorded_eht_uncertainty",referenceError),
    ("deviation_minus_recorded",delta-referenceDelta),
    ("residual_in_recorded_sigma",(delta-referenceDelta)/referenceError)]
  let kink := normalizedKinkPower
  emit "radiation_normalized_kink" [
    ("power",kink),("analytic_two_thirds",2/3),("quadrature_residual",kink-2/3)]
    [("angular_grid_points",angularGridPoints.toFloat)]
  emit "radiation_quadrupole_coefficient" [
    ("assumed_amplitude_factor_squared_over_180",4/180),
    ("one_over_45",1/45),("difference",(4/180 : Float)-1/45)]
    [("assumed_amplitude_factor",2)]
  emitBinary "radiation_hulse_taylor"
    0.322997448918 0.6171340 1.4398 1.3886 (-2.398e-12) 0.004e-12
  emitBinary "radiation_double_pulsar"
    0.10225156248 0.0877775 1.338185 1.248868 (-1.247920e-12) 0.000078e-12

end Physics.GravityObservationData

#print axioms Physics.GravityObservationData.captureMinimum
#print axioms Physics.GravityObservationData.normalizedKinkPower
#print axioms Physics.GravityObservationData.periodDerivative

def main : IO Unit := Physics.GravityObservationData.run
