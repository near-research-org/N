prelude
import N

enumerate Memory      as μ
     with Durable     as ↑
       or Propagating as ─
      and Ephemeral   as ↓

enumerate Compute as λ
     with Input   as ↻
       or Idle    as ∅
      and Output  as ↺

structure Register as ℛ
     with Memory   as ↓
      and Compute  as λ

dynamize Register as  ℛ
    with        ↓ and ↻
    then        ↓ and ∅
    then        ↓ and ↺
    then        ↓ and ∅
     and        ↓ and ↻
