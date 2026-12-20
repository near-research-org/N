module

public import ToN.FTN

namespace ToE.Constants

/-!
# Constants

Foundational physical constants derived directly from `ToN.FTN`.
-/

/-- One tick of Planck time: one quarter-turn of a prime (`ToN.Prime.tick`). -/
public protected def Planck.time : ToN.Prime → ToN.Prime :=
  ToN.Prime.tick

/-- One step of Planck length: one quarter-turn step across a prime (`ToN.Prime.tick`). -/
public protected def Planck.length : ToN.Prime → ToN.Prime :=
  ToN.Prime.tick

/-- Planck's constant: one full four-quarter-turn cycle of a prime. -/
public protected def Planck.h : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) =>
    Planck.time (Planck.time (Planck.time (Planck.time prime)))

/-- Energy unit: one quarter-turn step applied per `Planck.time`. -/
public protected def Planck.energy : (ToN.Prime → ToN.Prime) → ToN.Prime → ToN.Prime :=
  fun (step : ToN.Prime → ToN.Prime) (prime : ToN.Prime) => step prime

/-- Speed of light: identifies one tick of `Planck.time` with one step of `Planck.length`. -/
public protected def c : (ToN.Prime → ToN.Prime) → (ToN.Prime → ToN.Prime) :=
  fun (step : ToN.Prime → ToN.Prime) => step

end ToE.Constants
