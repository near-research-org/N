import ParticleFitData
import ParticleFitOptimizer
import ParticleSpectrumNumerics

/-! Original heavy-pair and heavy-light fitting objectives/bounds. The radial
operator and spin corrections are unchanged from the checked numerical port. -/
namespace Physics.ParticleFit.Radial
open Data Optimizer
open Physics.ParticleSpectrum.Numerics

def heavyParameters (p : Array Float) : Parameters :=
  ⟨330,480,p[0]!,p[1]!,p[2]!,p[3]!,p[4]!,p[5]!⟩
def heavyLightParameters (fixed : Parameters) (p : Array Float) : Parameters :=
  { fixed with light := p[0]!, strange := p[1]!, offset := p[2]! }

def prediction (p : Parameters) (row : Meson) : Float :=
  (meson p row.quark row.antiquark row.radial row.orbital row.spin row.total).value

def heavyCases : Array Meson := Data.mesons.filter fun row =>
  row.antiquark == "c" || row.antiquark == "b"
def heavyLightCases : Array Meson := Data.mesons.filter fun row =>
  row.antiquark == "n" || row.antiquark == "s"
def heavyTrain : Array Meson := #[Data.mesons[17]!, Data.mesons[16]!, Data.mesons[21]!, Data.mesons[26]!, Data.mesons[29]!, Data.mesons[30]!]
def heavyLightTrain : Array Meson := #[Data.mesons[3]!, Data.mesons[5]!, Data.mesons[12]!]

def heavyResidual (p : Array Float) : Array Float :=
  heavyTrain.map fun row => (prediction (heavyParameters p) row-row.observed)/row.observed
def heavyLightResidual (fixed : Parameters) (p : Array Float) : Array Float :=
  heavyLightTrain.map fun row => (prediction (heavyLightParameters fixed p) row-row.observed)/row.observed

def heavyInitial : Array Float := #[1500,4800,0.4,0.18,5,0]
def heavyLower : Array Float := #[1100,4300,0.1,0.05,1,-900]
def heavyUpper : Array Float := #[2300,5700,1.5,0.5,15,600]
def lightInitial : Array Float := #[330,480,0]
def lightLower : Array Float := #[150,250,-900]
def lightUpper : Array Float := #[700,900,900]

def fitHeavy (iterations : Nat := 160) : FitResult :=
  Optimizer.fit heavyResidual heavyInitial heavyLower heavyUpper iterations
def fitHeavyLight (fixed : Parameters) (iterations : Nat := 160) : FitResult :=
  Optimizer.fit (heavyLightResidual fixed) lightInitial lightLower lightUpper iterations

theorem training_counts : heavyTrain.size = 6 ∧ heavyLightTrain.size = 3 := by decide

end Physics.ParticleFit.Radial
#print axioms Physics.ParticleFit.Radial.training_counts
