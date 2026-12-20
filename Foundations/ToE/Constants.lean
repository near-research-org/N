module

prelude

public import ToN.FTN

public section

namespace ToE.Constants

open ToN

/-!
# Constants

Foundational physical constants derived directly from `ToN.FTN`.
-/

/-- One tick of Planck time: one quarter-turn of a category (`Category.tick`). -/
def Planck.time : Category → Category :=
  Category.tick

/-- One step of Planck length: one quarter-turn step across a category (`Category.tick`). -/
def Planck.length : Category → Category :=
  Category.tick

/-- Planck's constant: one full four-quarter-turn cycle of a category. -/
def Planck.h : Category → Category :=
  fun category => category.tick.tick.tick.tick

/-- Energy unit: one quarter-turn tick applied per `Planck.time`. -/
def Planck.energy : (Category → Category) → Category → Category :=
  fun tick category => tick category

/-- Speed of light: identifies one tick of `Planck.time` with one step of `Planck.length`. -/
def c : (Category → Category) → (Category → Category) :=
  fun step => step

end ToE.Constants
