prelude
import ToN.N

structure Spin         as σ
     with Polarization as θ
      and Helicity     as ε

dynamize Spin as  σ
    with    ↑ and ↻ as r
    then    ─ and ↻ as g
    then    ↓ and ↻ as b
     and    ─ and ↻ as w

dynamize Spin as  σ
    with    ─ and ∅ as H

dynamize Spin as  σ
    with    ↓ and ↺ as r̄
    then    ─ and ↺ as ḡ
    then    ↑ and ↺ as b̄
     and    ─ and ↺ as w̄

structure Field    as ℱ
     with Electric as σ
      and Magnetic as σ

structure Photon   as γ
     with Electric as σ
      and Magnetic as σ

dynamize Photon as  γ
    with      r and r
    then      g and g
    then      b and b
     and      w and w

dynamize Photon as  γ
    with      r and r̄
     and      ─ and ∅
