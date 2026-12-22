prelude
import Langlands.Tensors

dynamize Derivative as Δ¹
    with Increasing as ↑
      or Stationary as ─
     and Decreasing as ↓

dynamize Nabla    as ∇₁
    with Forward  as ↻
      or Static   as ∅
     and Backward as ↺

dynamize Δ¹ and Δ¹ as SecondDifference and Δ²
    with ↑  and ─
      or ─  and ↑
     and ↓  and ─

dynamize Δ¹ and Δ¹ as SecondDifference and Δ²
    with ↓  and ─
      or ─  and ↓
     and ↑  and ─

dynamize Δ¹ and Δ¹ as SecondDifference and Δ²
    with ─  and ─

dynamize ∇₁ and ∇₁ as Laplacian and ∇₂
    with ↻  and ∅
      or ∅  and ↻
     and ↺  and ∅

dynamize ∇₁ and ∇₁ as Laplacian and ∇₂
    with ↺  and ∅
      or ∅  and ↺
     and ↻  and ∅

dynamize ∇₁ and ∇₁ as Laplacian and ∇₂
    with ∅  and ∅

-- Pair each signed difference with a directed step.
dynamize Δ¹ and ∇₁ as Summation and Σ₁¹
    with ↑  and ∅  as sum0
      or ─  and ↻  as sum1
     and ↓  and ∅  as sum2

dynamize Δ¹ and ∇₁ as Summation and Σ₁¹
    with ↓  and ∅  as sum2
      or ─  and ↺  as sum3
     and ↑  and ∅  as sum0

dynamize Δ¹ and ∇₁ as Summation and Σ₁¹
    with ─  and ∅  as sumEq

-- Iterate along a second direction offset by one tick.
dynamize Σ₁¹   and Σ₁¹   as SurfaceSum and Σ₂²
    with sum0  and sum1  as surface0
      or sum1  and sum2  as surface1
     and sum2  and sum3  as surface2

dynamize Σ₁¹   and Σ₁¹   as SurfaceSum and Σ₂²
    with sum2  and sum3  as surface2
      or sum3  and sum0  as surface3
     and sum0  and sum1  as surface0

dynamize Σ₁¹   and Σ₁¹   as SurfaceSum and Σ₂²
    with sumEq and sumEq as surfaceEq

dynamize Σ₂²       and Σ₁¹   as VolumeSum and Σ₃³
    with surface0  and sum2
      or surface1  and sum3
     and surface2  and sum0

dynamize Σ₂²       and Σ₁¹   as VolumeSum and Σ₃³
    with surface2  and sum0
      or surface3  and sum1
     and surface0  and sum2

dynamize Σ₂²       and Σ₁¹   as VolumeSum and Σ₃³
    with surfaceEq and sumEq
