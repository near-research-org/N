module
prelude
public import Verifier
public meta import Sugar

enumerate Polarity   as θ
     with Positivity as ↑
       or Neutrality as ─
       or Negativity as ↓

enumerate Evolution         as ε
     with Clockwise         as ↻
       or Staticwise        as ∅
       or Counter-clockwise as ↺

structure Prime     as ℙ
     with Polarity  as θ
      and Evolution as ε

dynamize Prime as  ℙ
    with     ↑ and ↻ as π
    then     ─ and ↻
    then     ↓ and ↻
     and     ─ and ↻
