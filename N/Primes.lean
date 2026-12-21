module
prelude
public import Verifier
public meta import Sugar

dynamize Polarity   as θ
    loop Positivity as ↑
    then Neutrality as ─
    then Negativity as ↓
    then Neutrality as ─
    loop Positivity as ↑

dynamize Evolution         as ε
    loop Clockwise         as ↻
    then Staticwise        as ∅
    then Counter-clockwise as ↺
    then Staticwise        as ∅
    loop Clockwise         as ↻

dynamize θ and ε as Prime as ℙ
    loop ↑ and ∅ as Tau   as τ
    then ─ and ↻ as Iota  as ι
    then ↓ and ∅ as Pi    as π
    then ─ and ↺ as Iota  as ι
    loop ↑ and ∅ as Tau   as τ
