module

public import N

/-!
# Physical constants

Base layer for the Theory of Everything. Defines N's foundational constants directly
from `N`: `Planck.time`, `Planck.length`, `Planck.h`, `Planck.energy` (one quarter-turn
per tick), and the speed of light `c`.
-/

@[expose] public section

namespace ToE.Constants

open N

/-- First prime (`1`), one universe above `Sort 0`: one tick of Planck time. -/
abbrev Planck.time : Sort 1 := Prime.{0} False

/-- First prime (`1`): one step of Planck length. -/
abbrev Planck.length : Sort 1 := Prime.{0} False

/-- Planck's constant as the fourth prime (`Sort 4`), matching one full four-quarter-turn cycle. -/
abbrev Planck.h : Sort 4 := Prime.{3} (Prime.{2} (Prime.{1} (Prime.{0} False)))

/-- N's energy unit: one quarter-turn (`Category.turn`) per tick of `Planck.time`. -/
abbrev Planck.energy.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶} :
    Planck.time → Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent → Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent :=
  fun _ category => category.turn

/-- Speed of light identifies one tick of `Planck.time` with one step of `Planck.length`. -/
abbrev c : Planck.time → Planck.length := fun step => step

end ToE.Constants
