prelude
import StandardModel.Constants

-- Higgs boson (H): electrically neutral (─), spin-0 (∅), self-dual (H̄ = H).
structure Higgs    as ℋ
     with Charge   as q
      and Helicity as χ

dynamize Higgs as  ℋ
    with     ─ and ∅ as H
