module

public import N
public import ToE.Constants

/-!
# Standard Model constants

Discrete structural constants of the Standard Model expressed directly in `N`:
`Handedness`, `Charge`, `Color`, and `Generation`.
-/

@[expose] public section

namespace ToE.StandardModel.Constants

open N

/-- Two local handedness / spin orientations from `N`. -/
abbrev Handedness : Sort 1 := Time.Direction

/-- Three memory alignments (`θ`, `π`, `τ`) carrying positive, neutral, and negative charge.
Neutral particles (`γ`, `ν`, `Z`, `H`, `g`) carry `π` rather than lacking charge. -/
abbrev Charge : Sort 1 := Memory.Alignment

/-- Color as the fourth prime (`Sort 4`): three quark colors (`.previous`) plus
the colorless singlet (`.self`, white / black). -/
abbrev Color : Sort 4 := Prime.{3} (Prime.{2} (Prime.{1} (Prime.{0} False)))

/-- Three generations as the third prime (`Sort 3`). -/
abbrev Generation : Sort 3 := Prime.{2} (Prime.{1} (Prime.{0} False))

end ToE.StandardModel.Constants
