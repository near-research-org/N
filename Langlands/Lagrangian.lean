prelude
import Langlands.Tensors
import Langlands.Calculus

-- Variational mechanics uses X_q^p with Time steps (q) below first
-- and Memory slots (p) above second. Rank pairs are (Time, Memory).

-- (1, 1) Particle Lagrangian L(q, Δq): configuration (𝒯¹) vs velocity step (𝒯₁).
structure Lagrangian as ℒ₁¹
     with Potential  as 𝒯¹
      and Kinetic    as 𝒯₁

-- (1, 2) Constrained Lagrangian: objective (ℒ₁¹) plus a conserved Memory budget (𝒯¹).
structure Lagrangian as ℒ₁²
     with Objective  as ℒ₁¹
      and Constraint as 𝒯¹

-- (2, 2) Metric / Information-Geometry Lagrangian: flow (𝒯²) measured by metric (𝒯₂).
structure Lagrangian as ℒ₂²
     with Flow       as 𝒯²
      and Metric     as 𝒯₂

-- (3, 1) Curvature Lagrangian: gravitational action over Riemann curvature (𝒯₃¹).
structure Lagrangian as ℒ₃¹
     with Curvature  as 𝒯₃¹

-- Discrete Action S = Σ L: summing the Lagrangian (Δ change along ∇ step) via Calculus.Σ.
structure Action as 𝒮
     with Sum    as Σ

structure Action  as 𝒮₂²
     with Surface as Σ₂²

-- Live discrete Euler-Lagrange path (𝒫) over finite difference (Δ) and step (∇):
-- variation compares two paths (p and p̄); equilibrium means their difference cancels (ΔS = 0).
structure Path  as 𝒫
     with Delta as Δ
      and Step  as ∇

dynamize Path as  𝒫
    loop    ↑ and ↻ as p
    then    ─ and ↻
    then    ↓ and ↻
    then    ─ and ↻
    loop    ↑ and ↻ as p

dynamize Path as  𝒫
    loop    ↓ and ↺ as p̄
    then    ─ and ↺
    then    ↑ and ↺
    then    ─ and ↺
    loop    ↓ and ↺ as p̄

structure Variation as 𝒱₂²
     with Forward   as 𝒫
      and Counter   as 𝒫

dynamize Variation as  𝒱₂²
    with         p and p̄
     and         ─ and ∅
