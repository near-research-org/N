prelude
import N.Primes

dynamize Incentive   as γ¹
    with Cooperative as ↑
      or Neutral     as ─
     and Adversarial as ↓

dynamize Strategy as π₁
    with Explore  as ↻
      or Hold     as ∅
     and Exploit  as ↺

dynamize γ¹ and π₁ as Hypothesis and ℋ₁¹
    with ↑  and ∅  as Cooperate  and c
      or ─  and ↻  as Explore    and x
     and ↓  and ∅  as Compete    and a

dynamize γ¹ and π₁ as Hypothesis and ℋ₁¹
    with ↓  and ∅  as Compete    and a
      or ─  and ↺  as Exploit    and xp
     and ↑  and ∅  as Cooperate  and c

dynamize γ¹ and π₁ as Hypothesis and ℋ₁¹
    with ─  and ∅  as Standstill and eq

dynamize ℋ₁¹ and ℋ₁¹ as Market      and ℳ₂²
    with c   and x   as Arbitrage   and m0
      or x   and a   as Discover    and m1
     and a   and xp  as Contest     and m2

dynamize ℋ₁¹ and ℋ₁¹ as Market      and ℳ₂²
    with a   and xp  as Contest     and m2
      or xp  and c   as Consolidate and m3
     and c   and x   as Arbitrage   and m0

dynamize ℋ₁¹ and ℋ₁¹ as Market      and ℳ₂²
    with eq  and eq  as Clearing    and mEq
