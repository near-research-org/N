prelude
import N

-- Fundamental quantum numbers shared across every Standard Model particle.
enumerate Charge   as q
     with Positive as ↑
       or Neutral  as ─
      and Negative as ↓

enumerate Helicity as χ
     with Right    as ↻
       or Zero     as ∅
      and Left     as ↺

-- Spin carrier (σ) and electromagnetic field tensor (ℱ).
structure Spin         as σ
     with Polarization as θ
      and Helicity     as ε

dynamize Spin as  σ
    with    ↑ and ↻ as r
    then    ─ and ↻ as g
    then    ↓ and ↻ as b
     and    ─ and ↻ as w

structure Field    as ℱ
     with Electric as σ
      and Magnetic as σ

-- Planck natural units: one Memory step (ℓ¹₀) per one Time tick (t⁰₁) sets c = 1.
structure Length as ℓ¹₀
     with Step   as θ

structure Time as t⁰₁
     with Tick as ε

-- Speed of light (c = ℓₚ / tₚ = 1): couples one Planck step with one Planck tick.
structure Light  as c¹₁
     with Length as θ
      and Time   as ε

-- Reduced Planck action (ℏ) and full 4-tick Planck quantum (h = 4ℏ).
structure Action as ℏ¹₁
     with Length as θ
      and Time   as ε

dynamize Action as  h
    with      ↑ and ↻
    then      ─ and ↻
    then      ↓ and ↻
     and      ─ and ↻

-- Planck energy (Eₚ), momentum (pₚ = Eₚ / c), and rest mass (mₚ = Eₚ / c²).
structure Energy as E¹₁
     with Action as ℏ¹₁

structure Momentum as p¹₁
     with Energy   as E¹₁

structure Mass   as m¹₁
     with Energy as E¹₁
