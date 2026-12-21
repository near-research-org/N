prelude
import N.Primes

dynamize Memory      as μ
    loop Durable     as ↑
    then Propagating as ─
    then Ephemeral   as ↓
    then Propagating as ─
    loop Durable     as ↑

dynamize Memory      as μ̄
    loop Ephemeral   as ↓
    then Propagating as ─
    then Durable     as ↑
    then Propagating as ─
    loop Ephemeral   as ↓

dynamize Compute as λ
    loop Input   as ↻
    then Idle    as ∅
    then Output  as ↺
    then Idle    as ∅
    loop Input   as ↻

dynamize Compute as λ̄
    loop Output  as ↺
    then Idle    as ∅
    then Input   as ↻
    then Idle    as ∅
    loop Output  as ↺

structure Register as ℛ
     with Memory   as ↓
      and Compute  as λ

dynamize Register as  ℛ
    loop        ↓ and ↻
    then        ↓ and ∅
    then        ↓ and ↺
    then        ↓ and ∅
    loop        ↓ and ↻

dynamize Register as  ℛ
    loop        ↑ and ↺
    then        ↑ and ∅
    then        ↑ and ↻
    then        ↑ and ∅
    loop        ↑ and ↺
