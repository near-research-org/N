import ParticleFitData
import ParticleFitOptimizer

/-! Exact numerical model/data/objective/bounds of spectrum.py's baryon sector.
All six fitted values and training labels remain explicit. -/
namespace Physics.ParticleFit.Baryon
open Data Optimizer

def mass (p : Array Float) (q : String) : Float :=
  if q == "n" then p[0]! else if q == "s" then p[1]! else if q == "c" then p[2]! else p[3]!

def pairSum (p : Array Float) (a b c : String) (zero decuplet : Bool) : Float :=
  let m₁ := mass p a; let m₂ := mass p b; let m₃ := mass p c
  if decuplet then 0.25*(1/(m₁*m₂)+1/(m₁*m₃)+1/(m₂*m₃))
  else if zero then -0.75/(m₁*m₂)
  else 0.25/(m₁*m₂)-0.5*(1/(m₁*m₃)+1/(m₂*m₃))

def predict (p : Array Float) (a b c : String) (zero decuplet : Bool) : Float :=
  mass p a + mass p b + mass p c + p[4]! * (1000000 : Float) *
    (pairSum p a b c zero decuplet) * (4 : Float) + p[5]!

def prediction (p : Array Float) (entry : Data.Baryon) : Float :=
  predict p entry.a entry.b entry.c entry.pairZero entry.decuplet

def training : Array Data.Baryon := Data.baryons.filter (·.training)
def residuals (p : Array Float) : Array Float :=
  training.map fun row => (prediction p row-row.observed)/row.observed

def initial : Array Float := #[360,540,1700,5000,0.05,0]
def lower : Array Float := #[150,250,1100,4300,0,-800]
def upper : Array Float := #[700,900,2300,5700,200,800]

def fit : Optimizer.FitResult := Optimizer.fit residuals initial lower upper 240

/-- The old reader identifies up/down masses and assigns proton and neutron
the very same flavour/spin tuple. No optimizer can split this pair. -/
theorem same_nucleon_prediction (p : Array Float) :
    prediction p Data.baryons[0]! = prediction p Data.baryons[1]! := by rfl

/-- With the source's central values, any common real-valued prediction must
miss at least one nucleon by 0.65 MeV or more. This diagnoses the selected
isospin-degenerate model, not FTN or a model with charge/isospin corrections. -/
theorem nucleon_unavoidable_error (value : ℝ) :
    0.65 ≤ |value-938.27| ∨ 0.65 ≤ |value-939.57| := by
  by_contra h
  push_neg at h
  have ha := (abs_lt.mp h.1).2
  have hb := (abs_lt.mp h.2).1
  linarith

end Physics.ParticleFit.Baryon
#print axioms Physics.ParticleFit.Baryon.same_nucleon_prediction
#print axioms Physics.ParticleFit.Baryon.nucleon_unavoidable_error
