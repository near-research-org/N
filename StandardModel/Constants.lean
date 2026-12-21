prelude
import N.Primes

-- Fundamental quantum numbers shared across every Standard Model particle.
dynamize Charge   as q
    loop Positive as ↑
    then Neutral  as ─
    then Negative as ↓
    then Neutral  as ─
    loop Positive as ↑

dynamize Charge   as q̄
    loop Negative as ↓
    then Neutral  as ─
    then Positive as ↑
    then Neutral  as ─
    loop Negative as ↓

dynamize Helicity as χ
    loop Right    as ↻
    then Zero     as ∅
    then Left     as ↺
    then Zero     as ∅
    loop Right    as ↻

dynamize Helicity as χ̄
    loop Left     as ↺
    then Zero     as ∅
    then Right    as ↻
    then Zero     as ∅
    loop Left     as ↺

-- Spin carrier (σ) and electromagnetic field tensor (ℱ₂²).
structure Spin     as σ
     with Charge   as q
      and Helicity as χ

dynamize Spin as  σ
    loop    ↑ and ↻ as r
    then    ─ and ↻ as g
    then    ↓ and ↻ as b
    then    ─ and ↻ as w
    loop    ↑ and ↻ as r

dynamize Spin as  σ
    loop    ↓ and ↺ as r̄
    then    ─ and ↺ as ḡ
    then    ↑ and ↺ as b̄
    then    ─ and ↺ as w̄
    loop    ↓ and ↺ as r̄

structure Field    as ℱ₂²
     with Electric as σ
      and Magnetic as σ

-- Planck natural units: one Memory step (ℓ) per one Time tick (t) sets c = 1.
structure Length as ℓ
     with Step   as θ

structure Time as t
     with Tick as ε

-- Speed of light (c = ℓₚ / tₚ = 1): couples one Planck step with one Planck tick.
structure Light  as c
     with Length as θ
      and Time   as ε

-- Reduced Planck action (ℏ) and full 4-tick Planck quantum (h = 4ℏ).
structure Action as ℏ
     with Length as θ
      and Time   as ε

dynamize Action as  h
    loop      ↑ and ↻
    then      ─ and ↻
    then      ↓ and ↻
    then      ─ and ↻
    loop      ↑ and ↻

dynamize Action as  h̄
    loop      ↓ and ↺
    then      ─ and ↺
    then      ↑ and ↺
    then      ─ and ↺
    loop      ↓ and ↺

-- Planck energy (Eₚ), momentum (pₚ = Eₚ / c), and rest mass (mₚ = Eₚ / c²).
structure Energy as E
     with Action as ℏ

structure Momentum as p
     with Energy   as E

structure Mass   as m
     with Energy as E
