import ParticleSpectrumNumerics

/-! Every heavy-pair and heavy-light radial case from spectrum.py. The parameter
vector is the old literal optimizer initializer, deliberately labelled unfitted.
This validates the calculation migration without inventing fitted parameters
or claiming observational agreement. The separate rotating light sector and
training optimizer are not replaced by this radial calculation. -/
namespace Physics.ParticleSpectrum.Cases
open Lean Numerics

structure Case where
  id : String
  quark : String
  antiquark : String
  radial : Nat
  orbital : Nat
  spin : Nat
  total : Nat
  observed : Float
  deriving Repr

def cases : List Case := [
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

theorem case_count : cases.length = 36 := by decide

def render (c : Case) (r : Result) : Json :=
  Json.mkObj [("id",toJson c.id),
    ("status",toJson ("unfitted_source_initializer_model_calculation" : String)),
    ("prediction_MeV",toJson r.value), ("observed_MeV",toJson c.observed),
    ("radial_energy_MeV",toJson r.radialEnergy),
    ("spin_spin_MeV",toJson r.spinSpin), ("spin_orbit_MeV",toJson r.spinOrbit),
    ("tensor_MeV",toJson r.tensor), ("eigenvector_residual",toJson r.residual),
    ("norm_error",toJson r.normError)]

end Physics.ParticleSpectrum.Cases
#print axioms Physics.ParticleSpectrum.Cases.case_count

def main (_args : List String) : IO UInt32 := do
  for c in Physics.ParticleSpectrum.Cases.cases do
    let r := Physics.ParticleSpectrum.Numerics.meson
      Physics.ParticleSpectrum.Numerics.initialParameters c.quark c.antiquark
      c.radial c.orbital c.spin c.total
    if !r.value.isFinite || !r.residual.isFinite || !r.normError.isFinite ||
        r.residual > 0.0001 || r.normError > 0.00000001 then
      IO.eprintln s!"Numerical eigenvector residual/normalization failure for {c.id}"
      return 2
    IO.println (Physics.ParticleSpectrum.Cases.render c r).compress
  return 0
