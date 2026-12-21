prelude
import N.Primes

enumerate Memory      as μ
     with Durable     as ↑
       or Propagating as ─
       or Ephemeral   as ↓

enumerate Compute as λ
     with Input   as ↻
       or Idle    as ∅
       or Output  as ↺

structure Register as ℛ
     with Memory   as ↓
      and Compute  as λ

dynamize Register as  ℛ
    with        ↓ and ↻
    then        ↓ and ∅
    then        ↓ and ↺
     and        ↓ and ∅
