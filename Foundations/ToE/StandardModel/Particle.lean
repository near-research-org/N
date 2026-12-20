module

public import ToN.FTN
public import ToE.StandardModel.Constants

namespace ToE.StandardModel

/-!
# Particle

A Standard Model particle is a `ToN.Prime` directly, so `ToN.Prime.tick`,
`ToN.Prime.interact`, and `ToN.Anti.Prime.*` apply without wrappers. Particle
properties (`Particle.*`) are grouped first, followed by their exact antiparticle
conjugates (`Anti.Particle.*`).
-/

/-- A particle is a `ToN.Prime`.

`@[expose]` is required on `Particle` alone so downstream `module`s see that `Particle`
unfolds to `ToN.Prime` (returning `Prop`) and stay consistent with Lean's erased codegen. -/
@[expose] public protected def Particle : Type :=
  ToN.Prime

/-- Matter chirality: one forward angular-action quantum (`ℏ`), deducing left-handed (`L`)
chirality on a particle. -/
public protected def Particle.Chirality :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToE.StandardModel.Constants.ℏ

/-- Spin rotation: applies a pure rotation iterator `turn` to the forward angular-action
quantum `ℏ` (`0` steps for spin 0, `2` for spin 2, `4` for spin 1, `8` for spin 1/2). -/
public protected def Particle.Spin :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (turn : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    turn ToE.StandardModel.Constants.ℏ particle

/-- Color phase: applies a color phase iterator `phase` around the four-step `h` cycle
(`0` for red, `1` for green, `2` for blue, `3` for white). -/
public protected def Particle.Color :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (phase : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    phase ToE.StandardModel.Constants.ℏ particle

/-- Mass coupling: applies a pure coupling iterator `coupling` to the Planck mass
operator `mₚ` binding forward (`Particle.Chirality`) and reverse (`ToN.Anti.Prime.tick`)
chiralities (`0` steps for massless particles). -/
public protected def Particle.Mass :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (coupling : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Constants.mₚ
      (coupling (fun (p : ToE.StandardModel.Particle) =>
        ToN.Prime.interact (ToE.StandardModel.Particle.Chirality p) (ToN.Anti.Prime.tick p)))
      particle

/-- Energy: applies a pure frequency iterator `freq` to `tₚ` via the Planck energy operator
`Eₚ` (`E = h ν`). -/
public protected def Particle.Energy :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (freq : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Constants.Eₚ (freq ToE.StandardModel.Constants.tₚ) particle

/-- Antiparticle: directly `ToN.Anti.Prime` on a particle. -/
public protected def Anti.Particle :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  ToN.Anti.Prime

/-- Antimatter chirality: conjugate of `Particle.Chirality`, deducing opposite right-handed
(`R`) chirality (`ToN.Anti.Prime.tick`). -/
public protected def Anti.Particle.Chirality :
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Anti.Particle (ToE.StandardModel.Particle.Chirality particle)

/-- Antiparticle spin rotation: conjugate of `Particle.Spin`, reversing spin orientation
via `Anti.Particle`. -/
public protected def Anti.Particle.Spin :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (turn : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Anti.Particle (ToE.StandardModel.Particle.Spin turn particle)

/-- Antiparticle color phase: conjugate of `Particle.Color` (`0` for cyan, `1` for
magenta, `2` for yellow, `3` for black). -/
public protected def Anti.Particle.Color :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (phase : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Anti.Particle (ToE.StandardModel.Particle.Color phase particle)

/-- Antiparticle mass coupling: conjugate of `Particle.Mass` via `Anti.Particle`,
preserving identical `L ↔ R` mass coupling on antimatter. -/
public protected def Anti.Particle.Mass :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (coupling : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Anti.Particle (ToE.StandardModel.Particle.Mass coupling particle)

/-- Antiparticle energy: conjugate of `Particle.Energy` via `Anti.Particle`. -/
public protected def Anti.Particle.Energy :
    ((ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
      ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
    ToE.StandardModel.Particle → ToE.StandardModel.Particle :=
  fun (freq : (ToE.StandardModel.Particle → ToE.StandardModel.Particle) →
        ToE.StandardModel.Particle → ToE.StandardModel.Particle)
      (particle : ToE.StandardModel.Particle) =>
    ToE.StandardModel.Anti.Particle (ToE.StandardModel.Particle.Energy freq particle)

end ToE.StandardModel
