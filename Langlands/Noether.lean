prelude
import Langlands.Lagrangian

dynamize Charge    as q¹
    with Gain      as ↑
      or Conserved as ─
     and Loss      as ↓

dynamize Symmetry  as τ₁
    with Shift     as ↻
      or Invariant as ∅
     and Reverse   as ↺

dynamize q¹ and τ₁ as Current  and 𝒥₁¹
    with ↑  and ∅  as Inflow   and ji
      or ─  and ↻  as Flux     and jf
     and ↓  and ∅  as Outflow  and jo

dynamize q¹ and τ₁ as Current  and 𝒥₁¹
    with ↓  and ∅  as Outflow  and jo
      or ─  and ↺  as Backflow and jb
     and ↑  and ∅  as Inflow   and ji

dynamize q¹ and τ₁ as Current  and 𝒥₁¹
    with ─  and ∅  as Balanced and j0

dynamize 𝒥₁¹ and 𝒥₁¹ as Conservation and 𝒩₂²
    with ji  and jo  as Transfer     and n0
      or jf  and jb  as Exchange     and n1
     and jo  and ji  as Return       and n2

dynamize 𝒥₁¹ and 𝒥₁¹ as Conservation and 𝒩₂²
    with jo  and ji  as Return       and n2
      or jb  and jf  as Counterflow  and n3
     and ji  and jo  as Transfer     and n0

dynamize 𝒥₁¹ and 𝒥₁¹ as Conservation and 𝒩₂²
    with j0  and j0  as Equilibrium  and nEq

dynamize ℒ₁¹   and 𝒥₁¹ as EulerLagrange and ℰ₂²
    with lag0  and jo  as Drain         and e0
      or lag1  and jb  as Damp          and e1
     and lag2  and ji  as Fund          and e2

dynamize ℒ₁¹   and 𝒥₁¹ as EulerLagrange and ℰ₂²
    with lag2  and ji  as Fund          and e2
      or lag3  and jf  as Amplify       and e3
     and lag0  and jo  as Drain         and e0

dynamize ℒ₁¹   and 𝒥₁¹ as EulerLagrange and ℰ₂²
    with lagEq and j0  as Minimum       and eEq
