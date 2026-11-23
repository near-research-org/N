# 081: RH as "the births never lock above the equal split" (draft)

**Status:** a draft. The Lean translation was written before the N1 statement, which breaks
N1-first. It is kept as material for the N1 kernel (FTN/src/GOAL.md, phase 2). The N1 statement comes
next.

**The reading.**
- **Locking.** A zero of ζ at β + iγ is the births locking to the growing-time rhythm γ, with growth
  β − ½.
- **RH** is that no rhythm locks right of the equal split.

**Checked in Locking.lean** (Lean 4.34.1 with Mathlib; standard axioms):
- `prime_clocks_independent`: unique factorization in log form. No two different collections of
  prime clocks turn at the same total rate.
- `doubling_positivity`: 3 + 4 cos θ + cos 2θ ≥ 0. Locking anti-phase at a rhythm forces locking in
  phase at the double rhythm.
- `no_lock_from_one`: no zero on or right of Re s = 1 (Mathlib's nonvanishing theorem, Mertens'
  argument).
- `rh_iff_no_lock_above_half`: RH ⇔ no zero right of the equal split, via ζ's mirror (the
  functional equation).
- `coupling_energy_finite_iff`: Σ_p p^(−2σ) is finite exactly when σ > ½.

**The hole.** Transfer the unlocking from Re s ≥ 1, where the Euler product and the doubling
positivity hold, into the strip ½ < Re s < 1. Independence alone is not enough: Davenport–Heilbronn
has the mirror without independence and zeros off the line. The births need both at once.
