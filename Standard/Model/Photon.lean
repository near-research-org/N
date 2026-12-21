prelude
import Standard.Model.Constants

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
