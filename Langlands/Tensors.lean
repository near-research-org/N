prelude
import N.Primes

dynamize Contravariant as 𝒰¹
    with Positive      as ↑
      or Neutral       as ─
     and Negative      as ↓

dynamize Covariant as 𝒟₁
    with Forward   as ↻
      or Static    as ∅
     and Backward  as ↺

-- A mixed tensor has one contravariant and one covariant slot.
dynamize 𝒰¹ and 𝒟₁ as Tensor and 𝒯₁¹
    with ↑  and ∅  as mix0
      or ─  and ↻  as mix1
     and ↓  and ∅  as mix2

dynamize 𝒰¹ and 𝒟₁ as Tensor and 𝒯₁¹
    with ↓  and ∅  as mix2
      or ─  and ↺  as mix3
     and ↑  and ∅  as mix0

dynamize 𝒰¹ and 𝒟₁ as Tensor and 𝒯₁¹
    with ─  and ∅  as mixEq

-- The two contravariant slots advance in quadrature.
dynamize 𝒰¹ and 𝒰¹ as Bivector and 𝒯²
    with ↑  and ─  as flow0
      or ─  and ↑  as flow1
     and ↓  and ─  as flow2

dynamize 𝒰¹ and 𝒰¹ as Bivector and 𝒯²
    with ↓  and ─  as flow2
      or ─  and ↓  as flow3
     and ↑  and ─  as flow0

dynamize 𝒰¹ and 𝒰¹ as Bivector and 𝒯²
    with ─  and ─  as flowEq

-- A metric has two covariant slots.
dynamize 𝒟₁ and 𝒟₁ as Metric   and 𝒯₂
    with ↻  and ∅  as metric0
      or ∅  and ↻  as metric1
     and ↺  and ∅  as metric2

dynamize 𝒟₁ and 𝒟₁ as Metric   and 𝒯₂
    with ↺  and ∅  as metric2
      or ∅  and ↺  as metric3
     and ↻  and ∅  as metric0

dynamize 𝒟₁ and 𝒟₁ as Metric   and 𝒯₂
    with ∅  and ∅  as metricEq

-- The curvature tensor combines one mixed pair with two covariant slots.
dynamize 𝒯₁¹   and 𝒯₂       as Curvature and 𝒯₃¹
    with mix0  and metric1
      or mix1  and metric2
     and mix2  and metric3

dynamize 𝒯₁¹   and 𝒯₂       as Curvature and 𝒯₃¹
    with mix2  and metric3
      or mix3  and metric0
     and mix0  and metric1

dynamize 𝒯₁¹   and 𝒯₂       as Curvature and 𝒯₃¹
    with mixEq and metricEq
