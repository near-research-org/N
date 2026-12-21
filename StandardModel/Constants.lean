prelude
import N.Primes

-- Fundamental quantum numbers shared across every Standard Model particle.
enumerate Charge   as q
     with Positive as ↑
       or Neutral  as ─
       or Negative as ↓

enumerate Helicity as χ
     with Right    as ↻
       or Zero     as ∅
       or Left     as ↺

-- Spin carrier (σ) and electromagnetic field tensor (ℱ₂²).
structure Spin     as σ
     with Charge   as q
      and Helicity as χ

dynamize Spin as  σ
    with    ↑ and ↻ as r
    then    ─ and ↻ as g
    then    ↓ and ↻ as b
     and    ─ and ↻ as w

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
    with      ↑ and ↻
    then      ─ and ↻
    then      ↓ and ↻
     and      ─ and ↻

-- Planck energy (Eₚ), momentum (pₚ = Eₚ / c), and rest mass (mₚ = Eₚ / c²).
structure Energy as E
     with Action as ℏ

structure Momentum as p
     with Energy   as E

structure Mass   as m
     with Energy as E
