prelude
import Langlands.Tensors

structure Wave      as σ
     with Amplitude as 𝒰
      and Rotation  as 𝒟

dynamize Wave as  σ
    loop    ↑ and ↻ as cos
    then    ─ and ↻ as sin
    then    ↓ and ↻ as cos'
    then    ─ and ↻ as sin'
    loop    ↑ and ↻ as cos

dynamize Wave as  σ
    loop    ↓ and ↺ as cos̄
    then    ─ and ↺ as sin̄
    then    ↑ and ↺ as cos'̄
    then    ─ and ↺ as sin'̄
    loop    ↓ and ↺ as cos̄

dynamize Wave as  σ
    with    ↑ and ∅ as 1

structure Circle as 𝕊₂²
     with X      as σ
      and Y      as σ

dynamize Circle as  𝕊₂²
    loop    cos and sin
    then    sin and cos'
    then   cos' and sin'
    then   sin' and cos
    loop    cos and sin

dynamize Circle as  𝕊₂²
    loop    cos̄ and sin̄
    then    sin̄ and cos'̄
    then   cos'̄ and sin'̄
    then   sin'̄ and cos̄
    loop    cos̄ and sin̄
