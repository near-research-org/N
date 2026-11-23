# FTN

The authoritative theory is `../FTN.lean`. It contains N's clock, birth rule,
spin, accumulated force and transition relation, plus executable finite
readings proved equal to the mathematical definitions.

n/experiments/math/GRH and n/experiments/math/PvsNP import it. N1 is the AI model built on it. ToE is the proposed
home of the derived physics model and its observation interface; its existing
assumptions and Python predictions have not been migrated by the math change.

Use `OVERVIEW.md` and `../src/check.py` (run with `nix run .#check`). Historical definitions of the repository
split and the native-kernel workflow are preserved in `history/2026-11-09/`.

Status: shared Lean foundation; unconditional benchmark proofs remain open.
