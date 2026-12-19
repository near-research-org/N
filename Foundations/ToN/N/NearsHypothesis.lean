module

prelude
public import N

namespace N

/-- A single construction transports inhabitants for every carrier and relation.
Keep its witness available to the definition of choice. -/
public theorem «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} :
    Nonempty (∀ (carrier : Sort 𝒩), «Near’s Hypothesis».Obligation.{𝒩, 𝒦𝒾𝓇𝒶} carrier) :=
  Nonempty.intro construct
where
  construct (carrier : Sort 𝒩) (relates : implies carrier (implies carrier Prop)) :
      PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} relates :=
    ?_

end N
