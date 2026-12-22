prelude
import Langlands.Tensors
import Langlands.Calculus

-- Configuration and velocity form the two arguments of L.
dynamize 𝒰¹ and 𝒟₁ as DiscreteLagrangian and ℒ₁¹
    with ↑  and ∅  as lag0
      or ─  and ↻  as lag1
     and ↓  and ∅  as lag2

dynamize 𝒰¹ and 𝒟₁ as DiscreteLagrangian and ℒ₁¹
    with ↓  and ∅  as lag2
      or ─  and ↺  as lag3
     and ↑  and ∅  as lag0

dynamize 𝒰¹ and 𝒟₁ as DiscreteLagrangian and ℒ₁¹
    with ─  and ∅  as lagEq

dynamize 𝒯²     and 𝒯₂       as MetricLagrangian and ℒ₂²
    with flow0  and metric1
      or flow1  and metric2
     and flow2  and metric3

dynamize 𝒯²     and 𝒯₂       as MetricLagrangian and ℒ₂²
    with flow2  and metric3
      or flow3  and metric0
     and flow0  and metric1

dynamize 𝒯²     and 𝒯₂       as MetricLagrangian and ℒ₂²
    with flowEq and metricEq

dynamize ℒ₁¹   and 𝒯₂       as CurvatureLagrangian and ℒ₃¹
    with lag0  and metric1
      or lag1  and metric2
     and lag2  and metric3

dynamize ℒ₁¹   and 𝒯₂       as CurvatureLagrangian and ℒ₃¹
    with lag2  and metric3
      or lag3  and metric0
     and lag0  and metric1

dynamize ℒ₁¹   and 𝒯₂       as CurvatureLagrangian and ℒ₃¹
    with lagEq and metricEq

-- The four samples of a discrete path.
dynamize Δ¹ and ∇₁ as Path   and 𝒫₁¹
    with ↑  and ∅  as path0
      or ─  and ↻  as path1
     and ↓  and ∅  as path2

dynamize Δ¹ and ∇₁ as Path   and 𝒫₁¹
    with ↓  and ∅  as path2
      or ─  and ↺  as path3
     and ↑  and ∅  as path0

dynamize Δ¹ and ∇₁ as Path   and 𝒫₁¹
    with ─  and ∅  as pathEq

-- Pair the Lagrangian with its summation phase.
dynamize ℒ₁¹   and Σ₁¹   as Action and 𝒮₂²
    with lag0  and sum1
      or lag1  and sum2
     and lag2  and sum3

dynamize ℒ₁¹   and Σ₁¹   as Action and 𝒮₂²
    with lag2  and sum3
      or lag3  and sum0
     and lag0  and sum1

dynamize ℒ₁¹   and Σ₁¹   as Action and 𝒮₂²
    with lagEq and sumEq

-- A variation pairs every sample with the opposite sample two ticks later.
dynamize 𝒫₁¹    and 𝒫₁¹    as Variation and 𝒱₂²
    with path0  and path2
      or path1  and path3
     and path2  and path0

dynamize 𝒫₁¹    and 𝒫₁¹    as Variation and 𝒱₂²
    with path2  and path0
      or path3  and path1
     and path0  and path2

dynamize 𝒫₁¹    and 𝒫₁¹    as Variation and 𝒱₂²
    with pathEq and pathEq
