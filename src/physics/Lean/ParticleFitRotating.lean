import ParticleFitOptimizer

/-! Live translation of quarks.py's 26-meson six-parameter rotating-string fit,
followed by spectrum.py's unchanged light-sector assignments. Absolute mass
residuals, parameter initializers and box bounds are preserved. Root finding
uses checked bracketing and bisection instead of Brent; fitting uses the shared
bounded numerical optimizer instead of SciPy TRF. Fitted masses/couplings are
empirical model inputs, not predictions or added laws of FTN. -/
namespace Physics.ParticleFit.Rotating
open Optimizer

structure Datum where
  first : String
  second : String
  spin : Nat
  observed : Float
  deriving Repr

def data : Array Datum := #[
  ⟨"n", "n", 1, 0.775⟩,
  ⟨"n", "n", 2, 1.318⟩,
  ⟨"n", "n", 3, 1.689⟩,
  ⟨"n", "n", 4, 1.967⟩,
  ⟨"n", "n", 5, 2.33⟩,
  ⟨"n", "n", 6, 2.45⟩,
  ⟨"n", "s", 1, 0.892⟩,
  ⟨"n", "s", 2, 1.427⟩,
  ⟨"n", "s", 3, 1.776⟩,
  ⟨"n", "s", 4, 2.045⟩,
  ⟨"s", "s", 1, 1.019⟩,
  ⟨"s", "s", 2, 1.525⟩,
  ⟨"s", "s", 3, 1.854⟩,
  ⟨"c", "n", 1, 2.01⟩,
  ⟨"c", "n", 2, 2.461⟩,
  ⟨"c", "n", 3, 2.763⟩,
  ⟨"c", "s", 1, 2.112⟩,
  ⟨"c", "s", 2, 2.569⟩,
  ⟨"c", "s", 3, 2.86⟩,
  ⟨"c", "c", 1, 3.097⟩,
  ⟨"c", "c", 2, 3.556⟩,
  ⟨"c", "c", 3, 3.842⟩,
  ⟨"b", "n", 1, 5.325⟩,
  ⟨"b", "n", 2, 5.737⟩,
  ⟨"b", "b", 1, 9.46⟩,
  ⟨"b", "b", 2, 9.912⟩
]

theorem data_count : data.size = 26 := by decide

/-- Exact Float counterpart of the source's EJ endpoint loop. -/
def energyMomentum (omega first second sigma : Float) : Float × Float := Id.run do
  let mut energy : Float := 0
  let mut momentum : Float := 0
  for m in #[first,second] do
    let x := sigma / ((max m 1.0e-9)*omega)
    let gamma := (1+x*x).sqrt
    let v := x/gamma
    energy := energy + m*gamma + sigma/omega*v.asin
    momentum := momentum + m*gamma*v*v/omega + sigma/(2*omega*omega)*
      (v.asin-v*(1-v*v).sqrt)
  return (energy,momentum)

/-- None is an invalid/nonfinite bracket, rather than a made-up mass. -/
def mass? (classicalSpin first second sigma : Float) : Option Float := Id.run do
  if classicalSpin ≤ 0 then return some (first+second)
  let mut lo : Float := 1.0e-4
  let mut hi : Float := 1.0e4
  let low := (energyMomentum lo first second sigma).2 - classicalSpin
  let high := (energyMomentum hi first second sigma).2 - classicalSpin
  if !low.isFinite || !high.isFinite || low < 0 || high > 0 then return none
  for _ in [:90] do
    let mid := (lo+hi)/2
    let v := (energyMomentum mid first second sigma).2 - classicalSpin
    if !v.isFinite then return none
    if v > 0 then lo := mid else hi := mid
  let result := (energyMomentum ((lo+hi)/2) first second sigma).1
  return if result.isFinite then some result else none

/-- The same flavour→parameter assignment used by quarks.py. -/
def quarkMass (p : Array Float) (flavour : String) : Float :=
  p[if flavour == "n" then 2 else if flavour == "s" then 3
    else if flavour == "c" then 4 else 5]!

def prediction? (p : Array Float) (first second : String) (spin : Nat) : Option Float :=
  mass? (spin.toFloat - p[1]!) (quarkMass p first) (quarkMass p second) p[0]!

/-- Invalid brackets return a nonfinite residual; the optimizer must reject
such a proposed step. No finite penalty is substituted for the source model. -/
def residual (p : Array Float) : Array Float := data.map fun d =>
  ((prediction? p d.first d.second d.spin).getD (0/0)) - d.observed

def initial : Array Float := #[0.18,0.5,0.06,0.4,1.5,4.7]
def lower : Array Float := #[0.05,-2,0,0,0.5,3]
def upper : Array Float := #[0.5,2,1,1.5,3,7]

def fit (maxIterations : Nat := 160) : FitResult :=
  Optimizer.fit residual initial lower upper maxIterations

/-- The two reduced-parameter alternatives tested in the same source file.
Running masses are supplied values; the common dressing is fitted or tied to
sqrt(sigma/2), exactly as in quarks.py. -/
def runningMass (flavour : String) : Float :=
  if flavour == "n" then 0.0035 else if flavour == "s" then 0.0935
  else if flavour == "c" then 1.273 else 4.183

def residualShared (p : Array Float) : Array Float := data.map fun d =>
  ((mass? (d.spin.toFloat-p[1]!) (runningMass d.first+p[2]!)
    (runningMass d.second+p[2]!) p[0]!).getD (0/0)) - d.observed

def residualTied (p : Array Float) : Array Float :=
  residualShared #[p[0]!,p[1]!,(p[0]!/2).sqrt]

def fitShared (maxIterations : Nat := 160) : FitResult :=
  Optimizer.fit residualShared #[0.18,0.5,0.3] #[0.05,-2,0] #[0.5,2,1] maxIterations

def fitTied (maxIterations : Nat := 160) : FitResult :=
  Optimizer.fit residualTied #[0.18,0.5] #[0.05,-2] #[0.5,2] maxIterations

structure LightDatum where
  id : String
  first : String
  second : String
  spin : Nat
  observedMeV : Float
  training : Bool
  deriving Repr

def lightData : Array LightDatum := #[
  ⟨"pdg.m009m0", "n", "n", 1, 775.26, true⟩,
  ⟨"pdg.m001m", "n", "n", 1, 782.66, false⟩,
  ⟨"pdg.m004m", "s", "s", 1, 1019.46, true⟩,
  ⟨"pdg.m018m1", "n", "s", 1, 891.88, true⟩,
  ⟨"pdg.m018m2", "n", "s", 1, 895.56, false⟩,
  ⟨"pdg.m012m0", "n", "n", 2, 1318.2, true⟩,
  ⟨"pdg.m005m", "n", "n", 2, 1275.4, false⟩,
  ⟨"pdg.m022m1", "n", "s", 2, 1427.3, true⟩,
  ⟨"pdg.m022m4", "n", "s", 2, 1432.4, false⟩,
  ⟨"pdg.m015m", "n", "n", 3, 1688.8, true⟩,
  ⟨"pdg.m016m", "n", "n", 4, 2018.4, true⟩,
  ⟨"pdg.m060m", "n", "s", 3, 1778.9, true⟩,
  ⟨"pdg.m035m", "n", "s", 4, 2048.2, true⟩
]

theorem light_count : lightData.size = 13 := by decide

/-- All original light-sector IDs, predictions in MeV, observations and
training labels. Failure stays nonfinite so the final runner can reject it. -/
def lightPredictions (p : Array Float) : Array (String × Float × Float × Bool) :=
  lightData.map fun d => (d.id,1000*((prediction? p d.first d.second d.spin).getD (0/0)),
    d.observedMeV,d.training)

/-- The old model feeds identical flavour/spin tuples to rho and omega. -/
def rhoPrediction (p : Array Float) : Option Float := prediction? p "n" "n" 1
def omegaPrediction (p : Array Float) : Option Float := prediction? p "n" "n" 1

theorem rho_omega_prediction_identical (p : Array Float) :
    rhoPrediction p = omegaPrediction p := rfl

/-- No choice of the common prediction can put both central values within
one MeV. The tolerance is explicit; this diagnoses the unchanged assignment,
not FTN or every possible particle interpretation. -/
theorem common_rho_omega_cannot_match (prediction : ℝ) :
    ¬ (|prediction - 775.26| ≤ 1 ∧ |prediction - 782.66| ≤ 1) := by
  rintro ⟨h₁,h₂⟩
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₂
  linarith

end Physics.ParticleFit.Rotating

#print axioms Physics.ParticleFit.Rotating.data_count
#print axioms Physics.ParticleFit.Rotating.light_count
#print axioms Physics.ParticleFit.Rotating.rho_omega_prediction_identical
#print axioms Physics.ParticleFit.Rotating.common_rho_omega_cannot_match
