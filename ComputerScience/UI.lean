prelude
import ComputerScience.UTM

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

dynamize π₁¹ and ℳ₁¹ as UI        and 𝒰₂²
    with H   and r   as Rendered  and ur
      or t   and v   as Updated   and uv
     and S   and w   as Changed   and uw

dynamize π₁¹ and ℳ₁¹ as UI        and 𝒰₂²
    with S   and w   as Changed   and uw
      or d   and s   as Committed and us
     and H   and r   as Rendered  and ur

dynamize π₁¹ and ℳ₁¹ as UI        and 𝒰₂²
    with m   and z   as Idle      and ui
