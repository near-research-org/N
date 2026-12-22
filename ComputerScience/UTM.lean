prelude
import Math.FTN

dynamize Memory      as μ¹
    with Durable     as ↑
      or Propagating as ─
     and Ephemeral   as ↓

dynamize Compute as λ₁
    with Input   as ↻
      or Idle    as ∅
     and Output  as ↺

dynamize μ¹ and λ₁ as Machine  and ℳ₁¹
    with ↑  and ∅  as Stored   and s
      or ─  and ↻  as Read     and r
     and ↓  and ∅  as Volatile and v

dynamize μ¹ and λ₁ as Machine  and ℳ₁¹
    with ↓  and ∅  as Volatile and v
      or ─  and ↺  as Write    and w
     and ↑  and ∅  as Stored   and s

dynamize μ¹ and λ₁ as Machine  and ℳ₁¹
    with ─  and ∅  as Rest     and z

dynamize Outcome as ω¹
    with Ok      as ↑
      or Pending as ─
     and Error   as ↓

dynamize ω¹ and λ₁ as Async    and α₁¹
    with ↑  and ∅  as Resolved and ok
      or ─  and ↻  as Running  and run
     and ↓  and ∅  as Rejected and err

dynamize ω¹ and λ₁ as Async      and α₁¹
    with ↓  and ∅  as Rejected   and err
      or ─  and ↺  as Cancelling and can
     and ↑  and ∅  as Resolved   and ok

dynamize ω¹ and λ₁ as Async   and α₁¹
    with ─  and ∅  as Pending and p

dynamize α₁¹ and ℳ₁¹ as Runtime and ℛ₂²
    with ok  and r   as Scheduled
      or run and v   as Executing
     and err and w   as Recovering

dynamize α₁¹ and ℳ₁¹ as Runtime and ℛ₂²
    with err and w   as Recovering
      or can and s   as Settled
     and ok  and r   as Scheduled

dynamize α₁¹ and ℳ₁¹ as Runtime and ℛ₂²
    with p   and z   as Idle

dynamize ℳ₁¹ and ℳ₁¹ as Network and 𝒩₂²
    with s   and r   as Send
      or r   and v   as Transit
     and v   and w   as Recv

dynamize ℳ₁¹ and ℳ₁¹ as Network and 𝒩₂²
    with v   and w   as Recv
      or w   and s   as Ack
     and s   and r   as Send

dynamize ℳ₁¹ and ℳ₁¹ as Network and 𝒩₂²
    with z   and z   as Offline
