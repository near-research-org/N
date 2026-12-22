prelude
import Economics.NearHypotheses
import Langlands.Noether
import Langlands.Reals

dynamize ℋ₁¹ and 𝒥₁¹ as Allocation and 𝒜₂²
    with c   and jb  as Compound   and f0
      or x   and ji  as Invest     and f1
     and a   and jf  as Arbitraged and f2

dynamize ℋ₁¹ and 𝒥₁¹ as Allocation and 𝒜₂²
    with a   and jf  as Arbitraged and f2
      or xp  and jo  as Liquidate  and f3
     and c   and jb  as Compound   and f0

dynamize ℋ₁¹ and 𝒥₁¹ as Allocation and 𝒜₂²
    with eq  and j0  as Cleared    and fEq

dynamize ℋ₁¹ and ℝ₁¹ as Growth   and 𝒢₂²
    with c   and Δ   as Surplus  and g0
      or x   and r   as Frontier and g1
     and a   and δ   as Refine   and g2

dynamize ℋ₁¹ and ℝ₁¹ as Growth   and 𝒢₂²
    with a   and δ   as Refine   and g2
      or xp  and l   as Harvest  and g3
     and c   and Δ   as Surplus  and g0

dynamize ℋ₁¹ and ℝ₁¹ as Growth   and 𝒢₂²
    with eq  and o   as Steady   and gEq
