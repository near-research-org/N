module

public import ToN.FTN
public import ToE.Constants

namespace ToE.StandardModel.Constants

/-!
# Standard Model constants

Discrete structural constants of the Standard Model built directly from `ToE.Constants.Planck.time`:
`Handedness` and `Color`.
-/

/-- Clockwise handedness: one quarter-turn (`+90°`, one step of `Planck.time`). -/
public protected def Handedness.clockwise : ToN.Prime → ToN.Prime :=
  ToE.Constants.Planck.time

/-- Counterclockwise handedness: three quarter-turns (`-90°`, opposite rotation on the
four-tick cycle). -/
public protected def Handedness.counterclockwise : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) =>
    Handedness.clockwise (Handedness.clockwise (Handedness.clockwise prime))

/-- Red color phase: zero quarter-turns of the four-tick `Planck.h` cycle. -/
public protected def Color.red : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) => prime

/-- Green color phase: one quarter-turn of the four-tick `Planck.h` cycle. -/
public protected def Color.green : ToN.Prime → ToN.Prime :=
  ToE.Constants.Planck.time

/-- Blue color phase: two quarter-turns of the four-tick `Planck.h` cycle. -/
public protected def Color.blue : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) => Color.green (Color.green prime)

/-- Colorless singlet (`white`, `black` in the antiparticle): three quarter-turns of the
four-tick `Planck.h` cycle. -/
public protected def Color.white : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) => Color.green (Color.blue prime)

end ToE.StandardModel.Constants
