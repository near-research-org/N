prelude
import Math.FTN

dynamize Trit     as t¹
    with PlusOne  as ↑
      or Zero     as ─
     and MinusOne as ↓

dynamize Scale   as s₁
    with ZoomIn  as ↻
      or Unit    as ∅
     and ZoomOut as ↺

dynamize t¹ and s₁ as Real    and ℝ₁¹
    with ↑  and ∅  as Right   and r
      or ─  and ↻  as Finer   and δ
     and ↓  and ∅  as Left    and l

dynamize t¹ and s₁ as Real    and ℝ₁¹
    with ↓  and ∅  as Left    and l
      or ─  and ↺  as Coarser and Δ
     and ↑  and ∅  as Right   and r

dynamize t¹ and s₁ as Real    and ℝ₁¹
    with ─  and ∅  as Origin  and o
