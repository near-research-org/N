module

public import ToN.FTN
public import ToE.StandardModel.Constants
public import ToE.StandardModel.Particle

namespace ToE.StandardModel

/-!
# Photon

A photon is two interacting primes (`ToN.Prime.interact`), spin 1 (`Particle.Spin`),
colorless singlet (`Particle.Color`), massless (`Particle.Mass` with zero coupling),
propagating at `c` with left (`Particle.Chirality`) and right (`Anti.Particle.Chirality`)
transverse polarizations.
-/

/-- Construct a photon from two interacting particles (primes). -/
public protected def Photon :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToN.Prime.interact

/-- Left-handed circularly polarized photon (`L`). -/
public protected def Photon.L :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Photon particle (ToE.StandardModel.Particle.Chirality particle)

/-- Right-handed circularly polarized photon (`R`). -/
public protected def Photon.R :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Photon particle (ToE.StandardModel.Anti.Particle.Chirality particle)

/-- Spin 1 (`4` steps of `ℏ`, full `360°` rotation). -/
public protected def Photon.spin :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToE.StandardModel.Particle.Spin
    (fun (step : ToE.StandardModel.Particle → ToE.StandardModel.Particle)
         (particle : ToE.StandardModel.Particle) =>
      step (step (step (step particle))))

/-- Colorless strong singlet (`3` steps of `ℏ`, `white`). -/
public protected def Photon.color :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToE.StandardModel.Particle.Color
    (fun (step : ToE.StandardModel.Particle → ToE.StandardModel.Particle)
         (particle : ToE.StandardModel.Particle) =>
      step (step (step particle)))

/-- Massless (`0` steps of `L ↔ R` mass coupling via `Particle.Mass`). -/
public protected def Photon.mass :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToE.StandardModel.Particle.Mass
    (fun (_ : ToE.StandardModel.Particle → ToE.StandardModel.Particle)
         (particle : ToE.StandardModel.Particle) =>
      particle)

/-- Propagate a photon by one step at speed `c` (`Eₚ (c tₚ)`). -/
public protected def Photon.propagate :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToE.StandardModel.Constants.Eₚ
    (ToE.StandardModel.Constants.c ToE.StandardModel.Constants.tₚ)

end ToE.StandardModel
