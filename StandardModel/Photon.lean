prelude
import StandardModel.Constants

structure Photon   as γ₂²
     with Electric as σ
      and Magnetic as σ

dynamize Photon as  γ₂²
    loop      r and r
    then      g and g
    then      b and b
    then      w and w
    loop      r and r

dynamize Photon as  γ₂²
    loop      r̄ and r̄
    then      ḡ and ḡ
    then      b̄ and b̄
    then      w̄ and w̄
    loop      r̄ and r̄

dynamize Photon as  γ₂²
    with      r and r̄
     and      ─ and ∅
