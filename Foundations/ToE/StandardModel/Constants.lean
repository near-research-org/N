module

public import ToN.FTN
public import ToE.Constants

namespace ToE.StandardModel.Constants

/-!
# Standard Model constants

Discrete structural constants of the Standard Model built from `ToE.Constants.tₚ`
and `ToN.Anti.Prime.tick`: `Handedness` and `Color`.
-/

/-- Clockwise handedness: one forward quarter-turn (`+90°`, one step of `tₚ`). -/
public protected def Handedness.clockwise : ToN.Prime → ToN.Prime :=
  ToE.Constants.tₚ

/-- Counterclockwise handedness: one reverse quarter-turn (`-90°`, `ToN.Anti.Prime.tick`). -/
public protected def Handedness.counterclockwise : ToN.Prime → ToN.Prime :=
  ToN.Anti.Prime.tick

/-- Red color phase: zero quarter-turns of the four-tick `h` cycle. -/
public protected def Color.red : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) => prime

/-- Green color phase: one quarter-turn of the four-tick `h` cycle. -/
public protected def Color.green : ToN.Prime → ToN.Prime :=
  ToE.Constants.tₚ

/-- Blue color phase: two quarter-turns of the four-tick `h` cycle. -/
public protected def Color.blue : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) => Color.green (Color.green prime)

/-- Colorless singlet (`white`, `black` in the antiparticle): three quarter-turns of the
four-tick `h` cycle. -/
public protected def Color.white : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) => Color.green (Color.blue prime)

end ToE.StandardModel.Constants
