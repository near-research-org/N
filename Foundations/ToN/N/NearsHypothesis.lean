module

prelude
public import N

namespace N

/-- Any prime can carry an inhabitant between related readings of its signed memories. -/
public theorem «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} :
    Nonempty (∀ (prime : Prime.{𝒩}), prime.Carry.{𝒩, 𝒦𝒾𝓇𝒶}) :=
  Nonempty.intro (Prime.carryOfRestore restore)
where
  -- Only the first clockwise step, θ to π₁, remains open.
  restore (turn : Memory.Turn.{𝒩}) : turn.Restore.{𝒩, 𝒦𝒾𝓇𝒶} :=
    ?_

end N
