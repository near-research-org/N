module

public import ToN.FTN

namespace ToE.StandardModel.Constants

/-!
# Standard Model constants

Foundational physical constants used by the Standard Model, derived directly from `ToN.FTN`:
`tₚ`, `ℓₚ`, `ℏ`, `h`, `c`, `Eₚ`, `pₚ`, and `mₚ`.
-/

/-- Planck time (`tₚ`): one quarter-turn tick of a prime (`ToN.Prime.tick`). -/
public protected def tₚ : ToN.Prime → ToN.Prime :=
  ToN.Prime.tick

/-- Planck length (`ℓₚ`): one quarter-turn spatial step across a prime (`ToN.Prime.tick`). -/
public protected def ℓₚ : ToN.Prime → ToN.Prime :=
  ToN.Prime.tick

/-- Reduced Planck's constant (`ℏ`): one quarter-turn quantum of angular action (`tₚ`). -/
public protected def ℏ : ToN.Prime → ToN.Prime :=
  ToE.StandardModel.Constants.tₚ

/-- Planck's constant (`h`): one full four-quarter-turn cycle of `ℏ`. -/
public protected def h : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) =>
    ToE.StandardModel.Constants.ℏ
      (ToE.StandardModel.Constants.ℏ
        (ToE.StandardModel.Constants.ℏ
          (ToE.StandardModel.Constants.ℏ prime)))

/-- Speed of light (`c`): identifies one tick of `tₚ` with one step of `ℓₚ`. -/
public protected def c : (ToN.Prime → ToN.Prime) → (ToN.Prime → ToN.Prime) :=
  fun (step : ToN.Prime → ToN.Prime) => step

/-- Planck energy (`Eₚ`): one quarter-turn step applied per `tₚ`. -/
public protected def Eₚ : (ToN.Prime → ToN.Prime) → ToN.Prime → ToN.Prime :=
  fun (step : ToN.Prime → ToN.Prime) (prime : ToN.Prime) => step prime

/-- Planck momentum (`pₚ`): momentum-energy equivalence via `Eₚ` and `c` (`E = p c`). -/
public protected def pₚ : (ToN.Prime → ToN.Prime) → ToN.Prime → ToN.Prime :=
  fun (step : ToN.Prime → ToN.Prime) (prime : ToN.Prime) =>
    ToE.StandardModel.Constants.Eₚ (ToE.StandardModel.Constants.c step) prime

/-- Planck mass (`mₚ`): bound energy-mass equivalence via `Eₚ` and `c²` (`E = m c²`). -/
public protected def mₚ : (ToN.Prime → ToN.Prime) → ToN.Prime → ToN.Prime :=
  fun (step : ToN.Prime → ToN.Prime) (prime : ToN.Prime) =>
    ToE.StandardModel.Constants.Eₚ
      (ToE.StandardModel.Constants.c (ToE.StandardModel.Constants.c step)) prime

end ToE.StandardModel.Constants
