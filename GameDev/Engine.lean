prelude
import Math.FTN

dynamize Form    as f¹
    with Solid   as ↑
      or Surface as ─
     and Void    as ↓

dynamize Light   as ℓ₁
    with Emit    as ↻
      or Ambient as ∅
     and Absorb  as ↺

dynamize f¹ and ℓ₁ as Scene  and 𝒮₁¹
    with ↑  and ∅  as Volume and V
      or ─  and ↻  as Lit    and l
     and ↓  and ∅  as Space  and s

dynamize f¹ and ℓ₁ as Scene  and 𝒮₁¹
    with ↓  and ∅  as Space  and s
      or ─  and ↺  as Shadow and d
     and ↑  and ∅  as Volume and V

dynamize f¹ and ℓ₁ as Scene  and 𝒮₁¹
    with ─  and ∅  as Mesh   and m
