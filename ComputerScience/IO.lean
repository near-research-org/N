prelude
import N.Primes

dynamize Memory      as μ¹
    with Durable     as ↑
      or Propagating as ─
     and Ephemeral   as ↓

dynamize Compute as λ₁
    with Input   as ↻
      or Idle    as ∅
     and Output  as ↺

dynamize μ¹ and λ₁ as Core     and 𝒞₁¹
    with ↑  and ∅  as Stored   and s
      or ─  and ↻  as Read     and r
     and ↓  and ∅  as Volatile and v

dynamize μ¹ and λ₁ as Core     and 𝒞₁¹
    with ↓  and ∅  as Volatile and v
      or ─  and ↺  as Write    and w
     and ↑  and ∅  as Stored   and s

dynamize μ¹ and λ₁ as Core     and 𝒞₁¹
    with ─  and ∅  as Rest     and z
