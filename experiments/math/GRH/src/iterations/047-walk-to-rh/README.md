# 047 — From the glyph walk to Mathlib's `RiemannHypothesis`

The no-priors statement (045) now implies Mathlib's own `RiemannHypothesis`,
the zeros-of-ζ definition, in Lean. Standard axioms only, no `sorry`. To check
everything from source, in order, run [build.sh](build.sh).

```lean
theorem noPriors_implies_RH
    (h : ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ, leftover N ≤ C * Nat.sqrt N * root_k k N) :
    RiemannHypothesis
```

In words: if, for every level k, some word C makes the unmatched leftover of even
words against odd words fit inside C · (square scale) · (k-fold scale), then every
nontrivial zero of ζ lies on Re s = 1/2. The whole-number form
`leftover N ^ (2k) ≤ D · N ^ (k+1)` gives RH too (`powerForm_implies_RH`).

## The chain

| step | file | what it says |
| --- | --- | --- |
| fold | [041 SquaresUnmatched](../041-glyph-bridge/SquaresUnmatched.lean) | λ summed over sub-words = the see-through words |
| stacking | [046 Stacking](../046-the-half/Stacking.lean) | L(N) = Σ_{UU ≤ N} M(N / UU) |
| inverse stacking | [InverseStacking](InverseStacking.lean) | M(N) = Σ_{UU ≤ N} μ(U) · L(N / UU); squares compose like their roots (`onSquares_mul`) |
| no priors ⇔ ε | [045 NoPriors](../045-rh-no-priors/NoPriors.lean) (Codex) | the glyph bound is exactly the N^(1/2+ε) bound |
| direction → class | [ClassBound](ClassBound.lean) | an L bound gives an M bound, because Σ 1/U^(1+2ε) converges |
| class → right half | [NoZerosRight](NoZerosRight.lean) | an M bound gives no zeros with Re s > 1/2 |
| right → all | [Reflect](Reflect.lean) | the functional equation s ↔ 1 − s mirrors the right half onto the left |
| assembly | [WalkToRH](WalkToRH.lean) | `walkBound_implies_RH`, `noPriors_implies_RH`, `powerForm_implies_RH` |

**How the right half is cleared.**

- 1/ζ(s) = Σ μ(n) n^(−s), but only for Re s > 1.
- Regroup it by the class walk (Abel): Σ M(n)·(n^(−s) − (n+1)^(−s)). Each gap is at
  most |s|·n^(−σ−1), so with M(n) ≪ n^(1/2+ε) the regrouped series converges and is
  holomorphic all the way down to Re s > 1/2 + ε.
- (s − 1)ζ(s), with its removable singularity filled in, is entire. Their product
  minus (s − 1) vanishes on Re s > 1, so by the identity theorem it vanishes on the
  whole half-plane.
- A zero ρ of ζ there would make that product −(ρ − 1) ≠ 0. That is a contradiction.

**How the left half follows.** The fixed line of s ↔ 1 − s is Re s = 1/2, the same
1/2 as the see-through scale (046). A zero left of the line reflects to the right,
unless the cosine factor vanishes, and that happens only at the trivial zeros
and at 0, where ζ(0) = −1/2.

## The θ dictionary (walk exponent → zeros)

`walkTheta_confines_zeros`: if the direction walk has exponent θ
(|L(N)| ≪ N^(θ+ε) for every ε, with 1/2 ≤ θ < 1), then every nontrivial zero
of ζ lies in the strip 1 − θ ≤ Re s ≤ θ. At θ = 1/2 the strip is the line: RH.
Pieces: `classTheta_of_walkTheta`, `no_zeros_right_of_classTheta`,
`zero_reflects` (a zero left of the line mirrors to one on the right) and
`zeros_in_strip`.

The converse was subsequently completed in
[048/Results.lean](../048-littlewood/Results.lean),
`zeroFreeAbove_iff_walkBound`.

## Unconditional, from the OpenAI library ([Unconditional.lean](Unconditional.lean))

Two theorems in the openai-slice are proved and compiled, with standard axioms:
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` and
`OAI.OrdinaryTwoPointCorrelations.liouville_log_saving`. Wired in here:

- `zeros_in_eighths_strip`: every nontrivial zero has 1/8 ≤ Re s ≤ 7/8. The
  left edge is the mirror of OpenAI's right edge.
- `shift_law`: |Σ_{n ≤ N} λ(n)·λ(n+1)| ≤ C·N / (log N)^c. In N terms, a
  word's direction and the next word's direction are unrelated on average. This
  is the two-point case of the parity wall (032, Chowla with one shift), now
  unconditional.

## What this is, and what it is not

- **It is** a formal, machine-checked bridge from the glyph statement to the
  official RH. Every word of the no-priors form now provably means RH or something
  stronger.
- **It is not** a proof of RH. The walk bound itself is still open.
- **The converse is in 048.** `RH_iff_noPriors` and `RH_iff_powerForm` complete
  the equivalences. They do not prove either side unconditionally.

The wall is now one statement, entirely inside N: the leftover of the
even/odd matching fits under the see-through words, up to any k-fold factor.
Everything between that statement and Mathlib's RH is proved.

## Status

Historical Lean verification of conditional walk-to-RH bridges and the stated
imported unconditional results. [048](../048-littlewood/README.md) completes the
converse dictionary. Neither folder proves the square-root walk bound.
