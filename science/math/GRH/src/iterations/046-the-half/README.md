# 046 — The 1/2 in RH, with no priors

RH's decimal half is the exponent 1/2 (zeros on the line Re s = 1/2, or a walk
of size N^(1/2+ε)). Read in glyph N1, the 1/2 is not a decimal at all. It is
**the see-through words**.

## Where the 1/2 comes from

Inside a word W, every sub-word d has a complement (the rest of W). This pairing
has a fixed point, a sub-word equal to its own complement, exactly when W is
see-through (W = UU). So the folded walk counts fixed points of the pairing,
and that count up to N is the square scale U (`folded_walk_eq_sqrt`, 041).

**The 1/2 is the fixed point of the sub-word ↔ complement pairing.** Classically
the same picture is the hyperbola d ↔ N/d meeting itself at √N, and analytically
the line Re s = 1/2 is the fixed line of s ↔ 1 − s. The last link is an analogy
here, not a proof.

## Two walks, one stacking (exact)

Every word splits uniquely into its class (no paired glyphs) times one
see-through word UU. So there are two walks:

- the **direction walk** L: one step per word, by its direction;
- the **class walk** M: one step per class-only word, by its direction, and no
  step for words that have a paired glyph.

They differ only by stacking over the see-through words:

- L(N) = Σ over UU ≤ N of M(N / UU);
- M(N) = Σ over UU ≤ N of μ(U) · L(N / UU).

Both identities are checked at 201 cutoffs up to 10⁷ ([half.py](half.py)). They
are classical (λ = μ * 1_squares).

**Proved in Lean** ([Stacking.lean](Stacking.lean), standard axioms only; it
imports `SquaresUnmatched` from 041):

- `fold_eq_seeThrough`: λ * ζ = the see-through words (the fold);
- `unfold_eq_liouville`: (see-through words) * μ = λ (unfolding is the fold, then μ);
- `direction_from_classes`: each word's direction, read off its see-through splittings;
- `walk_stacks_class_walks`: Σ_{n ≤ N} λ(n) = Σ_{U ≤ √N} Σ_{m ≤ N / UU} μ(m).

So "L stays near the square scale" and "M stays near the square scale" are the
same statement, and both are RH.

## What the stacking hides: the 1/2 shows up twice

| N | L | M | U = ⌊√N⌋ | L / U | mean L / U up to N |
| --- | --- | --- | --- | --- | --- |
| 10³ | −14 | 2 | 31 | −0.45 | −0.60 |
| 10⁵ | −288 | −48 | 316 | −0.91 | −0.69 |
| 10⁷ | −842 | 1037 | 3162 | −0.27 | −0.70 |

- The class walk M is balanced: it is positive at 49% of cutoffs.
- The direction walk L is **one-sided**: it is positive at exactly one cutoff
  (N = 1) up to 10⁷. Its average is about −0.69·U. That is the see-through
  words themselves, a real main term equal to U/ζ(1/2) with 1/ζ(1/2) = −0.6848.
  (L does turn positive near N ≈ 9·10⁸: Haselgrove, Tanaka.)
- Neither walk has gone past 1.33·U up to 10⁷.

So for the direction walk, the square scale appears twice:

1. as a **main term**, from the see-through words. This is exact structure,
   already proved by the fold;
2. as the **size of the oscillation**, from the zeros. That is RH.

## RH, read this way

**RH: the oscillation of the walk is no larger than the see-through words,
up to a k-fold factor for every k.** The 1/2 is a count of fixed points of the
pairing, not a decimal. RH says nothing that comes from the zeros grows faster
than the fixed points do.

That is the hidden structure: one exact symmetry (sub-word ↔ complement) fixes
the scale, and RH asks whether the irregular part also respects it.

## Open

- The inverse stacking M(N) = Σ_{UU ≤ N} μ(U)·L(N / UU) was subsequently
  proved as `class_walk_unstacks` in
  [047/InverseStacking.lean](../047-walk-to-rh/InverseStacking.lean).
- A glyph-level reason why the oscillation would respect the pairing's scale.
  Classically that reason is the functional equation, which needs additive
  structure (Beurling, 041).

## Status

Historical Lean verification of fold and stacking; inverse stacking is now
in [047](../047-walk-to-rh/InverseStacking.lean). The measured bias is a finite
record, not a proved pointwise asymptotic for the walk.
