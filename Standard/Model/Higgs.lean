prelude
import Standard.Model.Constants

-- Rank-(0, 0) scalar vacuum: neutral charge (─) and zero helicity (∅).
structure Scalar   as ℋ⁰₀
     with Charge   as ─
      and Helicity as ∅

-- Higgs boson (H): electrically neutral (─), spin-0 (∅), self-dual (H̄ = H).
structure Higgs    as ℋ¹₁
     with Charge   as q
      and Helicity as χ

dynamize Higgs as  ℋ¹₁
    with     ─ and ∅ as H
