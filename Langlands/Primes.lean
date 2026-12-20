prelude
import N

structure Prime
     with Memory as θ
      and Time   as ε

dynamize Prime as  ℙ
    with     ↑ and ↻
    then     ─ and ↻
    then     ↓ and ↻
     and     ─ and ↻

dynamize Prime
    with     ─ and ∅

structure Composite as ζ¹₀
     with Memory    as θ

structure Composite as ζ⁰₁
     with Time      as ε

structure Composite as ζ¹₁
     with Memory    as θ
      and Time      as ε

structure Composite as ζ²₀
     with First     as θ
      and Second    as θ

structure Composite as ζ⁰₂
     with First     as ε
      and Second    as ε

structure Composite as ζ²₂
     with First     as Prime
      and Second    as Prime

dynamize Composite as  ζ²₂
    with         ℙ and ℙ̄
     and         ─ and ∅
