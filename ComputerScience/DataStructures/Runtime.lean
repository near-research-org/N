prelude
import ComputerScience.UTM

dynamize Outcome as ω¹
    with Ok      as ↑
      or Pending as ─
     and Error   as ↓

dynamize ω¹ and λ₁ as Async      and α₁¹
    with ↑  and ∅  as Resolved   and ok
      or ─  and ↻  as Running    and run
     and ↓  and ∅  as Rejected   and err

dynamize ω¹ and λ₁ as Async      and α₁¹
    with ↓  and ∅  as Rejected   and err
      or ─  and ↺  as Cancelling and can
     and ↑  and ∅  as Resolved   and ok

dynamize ω¹ and λ₁ as Async      and α₁¹
    with ─  and ∅  as Pending    and p

dynamize α₁¹ and ℳ₁¹ as Runtime    and ℛ₂²
    with ok  and r   as Scheduled  and sc
      or run and v   as Executing  and ex
     and err and w   as Recovering and rc

dynamize α₁¹ and ℳ₁¹ as Runtime    and ℛ₂²
    with err and w   as Recovering and rc
      or can and s   as Settled    and st
     and ok  and r   as Scheduled  and sc

dynamize α₁¹ and ℳ₁¹ as Runtime    and ℛ₂²
    with p   and z   as Idle       and rz
