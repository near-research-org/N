module

prelude

public import ToN.FTN
public import ToE.Constants

public section

namespace ToE.StandardModel.Constants

open ToN

/-!
# Standard Model constants

Discrete structural constants of the Standard Model built directly from `Category.tick`:
`Handedness`, `Charge`, and `Color`.
-/

/-- Clockwise handedness: one quarter-turn (`+90°`, one tick of `Category.tick`). -/
def Handedness.clockwise : Category → Category :=
  Category.tick

/-- Counterclockwise handedness: three quarter-turns (`-90°`, opposite rotation on the
four-tick cycle). -/
def Handedness.counterclockwise : Category → Category :=
  fun category => category.tick.tick.tick

/-- Positive charge (`θ`, agreement): zero quarter-turns. -/
def Charge.θ : Category → Category :=
  fun category => category

/-- Neutral charge (`π`, orthogonality): one quarter-turn. -/
def Charge.π : Category → Category :=
  Category.tick

/-- Negative charge (`τ`, contradiction): two quarter-turns. -/
def Charge.τ : Category → Category :=
  fun category => category.tick.tick

/-- Red color phase: zero quarter-turns of the four-tick `Planck.h` cycle. -/
def Color.red : Category → Category :=
  fun category => category

/-- Green color phase: one quarter-turn of the four-tick `Planck.h` cycle. -/
def Color.green : Category → Category :=
  Category.tick

/-- Blue color phase: two quarter-turns of the four-tick `Planck.h` cycle. -/
def Color.blue : Category → Category :=
  fun category => category.tick.tick

/-- Colorless singlet (`white`, `black` in the antiparticle): three quarter-turns of the
four-tick `Planck.h` cycle. -/
def Color.white : Category → Category :=
  fun category => category.tick.tick.tick

end ToE.StandardModel.Constants
