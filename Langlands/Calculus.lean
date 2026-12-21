prelude
import Langlands.Tensors

-- Finite (discrete) calculus: forward difference (Δ), gradient/step (∇), and summation (Σ).
enumerate Derivative as Δ
     with Increasing as ↑
       or Stationary as ─
       or Decreasing as ↓

-- Second discrete derivative / curvature (Δ²).
structure Derivative as Δ²
     with First      as Δ
      and Second     as Δ

enumerate Nabla    as ∇
     with Forward  as ↻
       or Static   as ∅
       or Backward as ↺

-- Laplacian (∇₂): second spatial difference used in waves, heat, and Navier-Stokes.
structure Nabla  as ∇₂
     with First  as ∇
      and Second as ∇

-- 1D discrete summation (Σ): summing finite differences along a step direction.
structure Summation  as Σ
     with Derivative as Δ
      and Nabla      as ∇

-- Zero net sum / stationary conservation (Σ = 0).
dynamize Summation as  Σ
    with         ─ and ∅ as 0

-- 2D surface summation (Σ₂², discrete Stokes) and 3D volume summation (Σ₃³, divergence).
structure Summation as Σ₂²
     with Outer     as Σ
      and Inner     as Σ

structure Summation as Σ₃³
     with Surface   as Σ₂²
      and Depth     as Σ
