prelude
import Economics.FTE
import Math.Noether
import Math.Reals

dynamize $₁¹ and 𝒥₁¹ as Allocation and 𝒜₂²
    with P   and jb  as Compound   and f0
      or d   and ji  as Invest     and f1
     and c   and jf  as Arbitraged and f2

dynamize $₁¹ and 𝒥₁¹ as Allocation and 𝒜₂²
    with c   and jf  as Arbitraged and f2
      or m   and jo  as Liquidate  and f3
     and P   and jb  as Compound   and f0

dynamize $₁¹ and 𝒥₁¹ as Allocation and 𝒜₂²
    with eq  and j0  as Cleared    and fEq

dynamize $₁¹ and ℝ₁¹ as Growth   and 𝒢₂²
    with P   and Δ   as Surplus  and g0
      or d   and r   as Frontier and g1
     and c   and δ   as Refine   and g2

dynamize $₁¹ and ℝ₁¹ as Growth   and 𝒢₂²
    with c   and δ   as Refine   and g2
      or m   and l   as Harvest  and g3
     and P   and Δ   as Surplus  and g0

dynamize $₁¹ and ℝ₁¹ as Growth   and 𝒢₂²
    with eq  and o   as Steady   and gEq
