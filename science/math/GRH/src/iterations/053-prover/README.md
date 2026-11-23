# 053 — The N prover, draft 0

Verita are composed from axiomata by N's steps, and Lean checks every step. The
syntax is provisional.

- [Prover.lean](Prover.lean):
  - `Law`: the registry of axiomata. Each law carries its Lean proof: fold, square-next,
    folded-next, stacking, period (ring τp), ◆-alternation, real-axis,
    positive-stacking, one-sided (Landau).
  - `Verita P`: a proof object built from law, rewrite, climb (chain induction),
    split (glyph case), and glue steps (join, use, every, at, trans, symm, congr,
    assume, hyp), plus `arith` (bookkeeping) and `hole` (a labelled missing law).
  - `sound`: every verita is true, given its holes.
  - `trace`: reads the proof back as N steps and counts laws against arithmetic.
- [PositiveStacking.lean](PositiveStacking.lean): an upper bound for the class walk
  passes to the direction walk (all stacking coefficients are +1).
- [HoleGraph.lean](HoleGraph.lean): every known form of the kernel, wired as a
  derivation down to RH with exactly one hole.

## Worked derivation

`foldedWalk_eq_scale`: the folded walk is the square scale. It is a climb along the
chain whose steps use the laws folded-next, the climb hypothesis, fold and
square-next, plus one arithmetic step.

## The kernel

```
law one-sided (Landau)    ← 052, with Codex's Landau lemma: proved
law positive-stacking     ← proved
HOLE: the class walk never rises above C·x^(1/2+ε)
```

`kernel_reduces : OneSidedClassBound → RiemannHypothesis`, standard axioms only.
Other forms in the hole graph:

| hole | path to RH |
| --- | --- |
| direction walk, one side | one-sided |
| class walk, one side | positive-stacking, one-sided |
| class walk, both sides | two ⇒ one, positive-stacking, one-sided |
| leftover^(2k) ≤ D·N^(k+1) (whole numbers) | power ⇔ no-priors ⇔ ε, two ⇒ one, one-sided |

## Next

- **Choose the most N-native hole.** [WeilHole.lean](WeilHole.lean) and
  [SeeThroughKernel.lean](SeeThroughKernel.lean) already encode the Weil forms.
  Each retains its positivity-to-RH criterion and positivity itself as explicit
  hypotheses; this is not a proof of either hole.
- **The pairing question.** Every positivity proved so far came from a pairing: the
  fold pairs sub-words with their complements, and ◆-alternation pairs consecutive
  words, which made η positive. Is there a pairing of chain words, by ◆ or by the
  period-p laws, under which the walk's upward steps are always matched, up to the
  see-through scale? That would be a native attack on the one-sided hole.

## Status

Historical Lean proof-object soundness and conditional RH reductions.
Cancellation is unproved; the Weil and see-through routes still expose
criterion and positivity holes rather than silently assuming them.
