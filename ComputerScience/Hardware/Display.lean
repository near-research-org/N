prelude
import Math.FTN

dynamize Channel as c¹
    with Red     as ↑
      or White   as ─
     and Blue    as ↓

dynamize Channel as c¹
    with Green   as ↑
      or White   as ─
     and Red     as ↓

dynamize Channel as c¹
    with Blue    as ↑
      or White   as ─
     and Green   as ↓

dynamize Channel as c¹
    with Gray    as ─

dynamize Channel as c¹
    with Cyan    as ↓
      or Black   as ─
     and Yellow  as ↑

dynamize Channel as c¹
    with Magenta as ↓
      or Black   as ─
     and Cyan    as ↑

dynamize Channel as c¹
    with Yellow  as ↓
      or Black   as ─
     and Magenta as ↑

dynamize Phase   as φ₁
    with Advance as ↻
      or Lock    as ∅
     and Retard  as ↺

dynamize c¹ and φ₁ as Pixel     and π₁¹
    with ↑  and ∅  as Highlight and H
      or ─  and ↻  as Tint      and t
     and ↓  and ∅  as Shadow    and S

dynamize c¹ and φ₁ as Pixel     and π₁¹
    with ↓  and ∅  as Shadow    and S
      or ─  and ↺  as Shade     and d
     and ↑  and ∅  as Highlight and H

dynamize c¹ and φ₁ as Pixel     and π₁¹
    with ─  and ∅  as Midtone   and m

dynamize π₁¹ and π₁¹ as Display and 𝒟₂²
    with H   and t   as Front   and fr
      or t   and S   as Blend   and bl
     and S   and d   as Back    and bk

dynamize π₁¹ and π₁¹ as Display and 𝒟₂²
    with S   and d   as Back    and bk
      or d   and H   as Swap    and sw
     and H   and t   as Front   and fr

dynamize π₁¹ and π₁¹ as Display and 𝒟₂²
    with m   and m   as Blank   and bn
