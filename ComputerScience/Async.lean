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
