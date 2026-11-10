import FTN

/-! Literal observation/training data from the existing spectrum.py. No values
are FTN predictions; provenance and hashes are in particle-fit-manifest.json. -/
namespace Physics.ParticleFit.Data
structure Meson where
  id : String
  quark : String
  antiquark : String
  radial : Nat
  orbital : Nat
  spin : Nat
  total : Nat
  observed : Float
  deriving Repr, Inhabited
structure Baryon where
  id : String
  a : String
  b : String
  c : String
  pairZero : Bool
  decuplet : Bool
  observed : Float
  training : Bool
  deriving Repr, Inhabited

def heavyTraining : Array String := #["pdg.m070m", "pdg.m026m", "pdg.m057m", "pdg.m049m", "pdg.m078m", "pdg.m052m"]
def heavyLightTraining : Array String := #["pdg.m062m", "pdg.s074m", "pdg.s085m"]
def mesons : Array Meson := #[
  ⟨"pdg.s031m", "c", "n", 1, 0, 0, 0, 1869.66⟩,
  ⟨"pdg.s032m", "c", "n", 1, 0, 0, 0, 1864.84⟩,
  ⟨"pdg.m061m", "c", "n", 1, 0, 1, 1, 2006.86⟩,
  ⟨"pdg.m062m", "c", "n", 1, 0, 1, 1, 2010.27⟩,
  ⟨"pdg.s034m", "c", "s", 1, 0, 0, 0, 1968.35⟩,
  ⟨"pdg.s074m", "c", "s", 1, 0, 1, 1, 2112.2⟩,
  ⟨"pdg.m172m", "c", "s", 1, 1, 1, 0, 2317.8⟩,
  ⟨"pdg.m173m", "c", "s", 1, 1, 1, 1, 2459.5⟩,
  ⟨"pdg.m121m", "c", "s", 1, 1, 0, 1, 2535.1⟩,
  ⟨"pdg.m148m", "c", "s", 1, 1, 1, 2, 2569.1⟩,
  ⟨"pdg.s041m", "b", "n", 1, 0, 0, 0, 5279.41⟩,
  ⟨"pdg.s042m", "b", "n", 1, 0, 0, 0, 5279.72⟩,
  ⟨"pdg.s085m", "b", "n", 1, 0, 1, 1, 5324.75⟩,
  ⟨"pdg.s086m", "b", "s", 1, 0, 0, 0, 5366.93⟩,
  ⟨"pdg.s087m", "b", "s", 1, 0, 1, 1, 5415.4⟩,
  ⟨"pdg.s091m", "b", "c", 1, 0, 0, 0, 6274.47⟩,
  ⟨"pdg.m026m", "c", "c", 1, 0, 0, 0, 2984.1⟩,
  ⟨"pdg.m070m", "c", "c", 1, 0, 1, 1, 3096.9⟩,
  ⟨"pdg.m056m", "c", "c", 1, 1, 1, 0, 3415.5⟩,
  ⟨"pdg.m055m", "c", "c", 1, 1, 1, 1, 3510.7⟩,
  ⟨"pdg.m144m", "c", "c", 1, 1, 0, 1, 3525.4⟩,
  ⟨"pdg.m057m", "c", "c", 1, 1, 1, 2, 3556.2⟩,
  ⟨"pdg.m059m", "c", "c", 2, 0, 0, 0, 3637.8⟩,
  ⟨"pdg.m071m", "c", "c", 2, 0, 1, 1, 3686.1⟩,
  ⟨"pdg.m053m", "c", "c", 1, 2, 1, 1, 3773.7⟩,
  ⟨"pdg.m171m", "b", "b", 1, 0, 0, 0, 9398.7⟩,
  ⟨"pdg.m049m", "b", "b", 1, 0, 1, 1, 9460.4⟩,
  ⟨"pdg.m076m", "b", "b", 1, 1, 1, 0, 9859.4⟩,
  ⟨"pdg.m077m", "b", "b", 1, 1, 1, 1, 9892.8⟩,
  ⟨"pdg.m078m", "b", "b", 1, 1, 1, 2, 9912.2⟩,
  ⟨"pdg.m052m", "b", "b", 2, 0, 1, 1, 10023.4⟩,
  ⟨"pdg.m079m", "b", "b", 2, 1, 1, 0, 10232.5⟩,
  ⟨"pdg.m080m", "b", "b", 2, 1, 1, 1, 10255.5⟩,
  ⟨"pdg.m081m", "b", "b", 2, 1, 1, 2, 10268.7⟩,
  ⟨"pdg.m048m", "b", "b", 3, 0, 1, 1, 10355.1⟩,
  ⟨"pdg.m047m", "b", "b", 4, 0, 1, 1, 10579.4⟩
]
def baryons : Array Baryon := #[
  ⟨"particle.proton.mass", "n", "n", "n", false, false, 938.27, true⟩,
  ⟨"particle.neutron.mass", "n", "n", "n", false, false, 939.57, false⟩,
  ⟨"pdg.s018m", "n", "n", "s", true, false, 1115.68, true⟩,
  ⟨"pdg.s019m", "n", "n", "s", false, false, 1189.37, false⟩,
  ⟨"pdg.s021m", "n", "n", "s", false, false, 1192.64, false⟩,
  ⟨"pdg.s020m", "n", "n", "s", false, false, 1197.45, false⟩,
  ⟨"pdg.b043m_plus", "n", "n", "s", false, true, 1382.8, false⟩,
  ⟨"pdg.b043m0", "n", "n", "s", false, true, 1383.7, true⟩,
  ⟨"pdg.b043m_minus", "n", "n", "s", false, true, 1387.2, false⟩,
  ⟨"pdg.s023m", "s", "s", "n", false, false, 1314.86, false⟩,
  ⟨"pdg.s022m", "s", "s", "n", false, false, 1321.71, false⟩,
  ⟨"pdg.b049m0", "s", "s", "n", false, true, 1531.8, false⟩,
  ⟨"pdg.b049m_minus", "s", "s", "n", false, true, 1535.0, false⟩,
  ⟨"pdg.s024m", "s", "s", "s", false, true, 1672.45, true⟩,
  ⟨"pdg.s033m", "n", "n", "c", true, false, 2286.46, true⟩,
  ⟨"pdg.b104m_plus_plus", "n", "n", "c", false, false, 2453.97, false⟩,
  ⟨"pdg.b104m_plus", "n", "n", "c", false, false, 2452.65, false⟩,
  ⟨"pdg.b104m0", "n", "n", "c", false, false, 2453.75, false⟩,
  ⟨"pdg.b115m_plus_plus", "n", "n", "c", false, true, 2518.41, false⟩,
  ⟨"pdg.b115m_plus", "n", "n", "c", false, true, 2517.4, false⟩,
  ⟨"pdg.b115m0", "n", "n", "c", false, true, 2518.48, false⟩,
  ⟨"pdg.s045m", "n", "s", "c", true, false, 2467.79, false⟩,
  ⟨"pdg.s048m", "n", "s", "c", true, false, 2470.44, false⟩,
  ⟨"pdg.s047m", "s", "s", "c", false, false, 2695.2, false⟩,
  ⟨"pdg.s068m", "c", "c", "n", false, false, 3621.6, false⟩,
  ⟨"pdg.s040m", "n", "n", "b", true, false, 5619.6, true⟩,
  ⟨"pdg.s069m_minus", "n", "s", "b", true, false, 5797.0, false⟩,
  ⟨"pdg.s070m0", "n", "s", "b", true, false, 5791.9, false⟩,
  ⟨"pdg.s063m", "s", "s", "b", false, false, 6045.8, false⟩
 ]

theorem data_counts : mesons.size = 36 ∧ baryons.size = 29 ∧
    heavyTraining.size = 6 ∧ heavyLightTraining.size = 3 := by decide
end Physics.ParticleFit.Data
#print axioms Physics.ParticleFit.Data.data_counts
