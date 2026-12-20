prelude
import N

structure Wave      as σ
     with Amplitude as θ
      and Rotation  as ε

dynamize Wave as  σ
    with    ↑ and ↻ as cos
    then    ─ and ↻ as sin
    then    ↓ and ↻ as cos̄
     and    ─ and ↻ as sin̄

dynamize Wave as  σ
    with    ↑ and ∅ as 1

structure Circle as 𝕊
     with X      as σ
      and Y      as σ

dynamize Circle as  𝕊
    with    cos and sin
    then    sin and cos̄
    then    cos̄ and sin̄
     and    sin̄ and cos
