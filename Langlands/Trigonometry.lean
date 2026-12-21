prelude
import Langlands.Tensors

structure Wave      as σ
     with Amplitude as 𝒰
      and Rotation  as 𝒟

dynamize Wave as  σ
    with    ↑ and ↻ as cos
    then    ─ and ↻ as sin
    then    ↓ and ↻ as cos'
     and    ─ and ↻ as sin'

dynamize Wave as  σ
    with    ↑ and ∅ as 1

structure Circle as 𝕊₂²
     with X      as σ
      and Y      as σ

dynamize Circle as  𝕊₂²
    with    cos and sin
    then    sin and cos'
    then   cos' and sin'
     and   sin' and cos
