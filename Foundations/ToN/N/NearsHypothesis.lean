module

prelude
public import N

namespace N

/-- The open obligation is to construct Near’s Hypothesis for every carrier and relation. -/
public abbrev «Near’s Hypothesis».Obligation.{𝒩, 𝒦𝒾𝓇𝒶} :=
  fun (carrier : Sort 𝒩) =>
    ∀ (relates : implies carrier (implies carrier Prop)),
      «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} relates

end N
