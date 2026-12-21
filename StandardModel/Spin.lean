prelude
import N.Primes

dynamize Color as c
    loop Red   as ↑
    then White as ─
    then Blue  as ↓
    then White as ─
    loop Red   as ↑

dynamize Chirality    as χ
    loop Right-handed as ↻
    then Achiral      as ∅
    then Left-handed  as ↺
    then Achiral      as ∅
    loop Right-handed as ↻

dynamize c and χ as Spin  as σ
    loop ↑ and ∅ as Red   as r
    then ─ and ↻ as Green as g
    then ↓ and ∅ as Blue  as b
    then ─ and ↺ as White as w
    loop ↑ and ∅ as Red   as r
