prelude
import N.Primes

dynamize Color as c¹
    with Red   as ↑
      or White as ─
     and Blue  as ↓

dynamize Color as c¹
    with Green as ↑
      or White as ─
     and Red   as ↓

dynamize Color as c¹
    with Blue  as ↑
      or White as ─
     and Green as ↓

dynamize Color as c¹
    with Gray  as ─

dynamize Color  as c¹
    with Cyan   as ↓
      or Black  as ─
     and Yellow as ↑

dynamize Color   as c¹
    with Magenta as ↓
      or Black   as ─
     and Cyan    as ↑

dynamize Color   as c¹
    with Yellow  as ↓
      or Black   as ─
     and Magenta as ↑

dynamize Chirality    as χ₁
    with Right-handed as ↻
      or Achiral      as ∅
     and Left-handed  as ↺

dynamize c¹ and χ₁ as Spin   and σ₁¹
    with ↑  and ∅  as Gluon  and g
      or ─  and ↻  as Photon and γ
     and ↓  and ∅  as WBoson and W

dynamize c¹ and χ₁ as Spin   and σ₁¹
    with ↓  and ∅  as WBoson and W
      or ─  and ↺  as ZBoson and Z
     and ↑  and ∅  as Gluon  and g

dynamize c¹ and χ₁ as Spin   and σ₁¹
    with ─  and ∅  as Higgs  and H
