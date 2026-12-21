prelude
import N.Primes

-- One 3-SAT clause: a ternary choice picking which of 3 literals tries to hold.
dynamize Clause as 𝒞
    loop First  as ↑
    then Second as ─
    then Third  as ↓
    then Second as ─
    loop First  as ↑

dynamize Clause as 𝒞̄
    loop Third  as ↓
    then Second as ─
    then First  as ↑
    then Second as ─
    loop Third  as ↓

-- A clause paired with Time (ε) so it can be evaluated: rank (1, 1).
structure Choice as 𝒮
     with Clause as 𝒞
      and Time   as ε

-- Sweeping through the 3 choices over Time gives a 4-tick wave (x, p, z, w) and its duals.
dynamize Choice as  𝒮
    loop      ↑ and ↻ as x
    then      ─ and ↻ as p
    then      ↓ and ↻ as z
    then      ─ and ↻ as w
    loop      ↑ and ↻ as x

dynamize Choice as  𝒮
    loop      ↓ and ↺ as x̄
    then      ─ and ↺ as p̄
    then      ↑ and ↺ as z̄
    then      ─ and ↺ as w̄
    loop      ↓ and ↺ as x̄

-- A 2-clause formula where every choice of ClauseA meets its opposite in ClauseB.
structure Formula as ℱ₂²
     with ClauseA as 𝒮
      and ClauseB as 𝒮

-- UNSAT: every single choice (x, p, z, w) collides with its opposite and halts at (─, ∅).
-- Zero surviving moving orbits exist.
dynamize Formula as  UNSAT
    with       x and x̄
     and       ─ and ∅

dynamize Formula as  UNSAT
    with       p and p̄
     and       ─ and ∅

dynamize Formula as  UNSAT
    with       z and z̄
     and       ─ and ∅

dynamize Formula as  UNSAT
    with       w and w̄
     and       ─ and ∅
