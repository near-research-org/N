prelude
import StandardModel.Spin

-- Higgs boson (H): electrically neutral (─), spin-0 (∅), self-dual (H̄ = H).
structure Higgs     as ℋ
     with Color     as c
      and Chirality as χ

dynamize Higgs as  ℋ
    with     ─ and ∅ as H
