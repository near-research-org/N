module

public import ToN.FTN

namespace ToE.Constants

/-!
# Constants

Foundational physical constants derived directly from `ToN.FTN`.
-/

/-- Planck time (`tₚ`): one quarter-turn tick of a prime (`ToN.Prime.tick`). -/
public protected def tₚ : ToN.Prime → ToN.Prime :=
  ToN.Prime.tick

/-- Planck length (`ℓₚ`): one quarter-turn spatial step across a prime (`ToN.Prime.tick`). -/
public protected def ℓₚ : ToN.Prime → ToN.Prime :=
  ToN.Prime.tick

/-- Reduced Planck's constant (`ℏ`): one quarter-turn quantum of angular action (`ToE.Constants.tₚ`). -/
public protected def ℏ : ToN.Prime → ToN.Prime :=
  ToE.Constants.tₚ

/-- Planck's constant (`h`): one full four-quarter-turn cycle of `ℏ`. -/
public protected def h : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) =>
    ToE.Constants.ℏ (ToE.Constants.ℏ (ToE.Constants.ℏ (ToE.Constants.ℏ prime)))

/-- Planck energy (`Eₚ`): one quarter-turn step applied per `tₚ`. -/
public protected def Eₚ : (ToN.Prime → ToN.Prime) → ToN.Prime → ToN.Prime :=
  fun (step : ToN.Prime → ToN.Prime) (prime : ToN.Prime) => step prime

/-- Speed of light (`c`): identifies one tick of `tₚ` with one step of `ℓₚ`. -/
public protected def c : (ToN.Prime → ToN.Prime) → (ToN.Prime → ToN.Prime) :=
  fun (step : ToN.Prime → ToN.Prime) => step

end ToE.Constants
