# 088: Growing time — sizes of turns, as N1 rules (design)

**Context.** Pedro, 2026-11-05. The finite clocks are done in N1:
- Parseval for every clock, from a raw signal (`N/src/lang/lib/signal.n`);
- the spacing between clocks and the large sieve on a common clock (`N/src/lang/lib/sieve.n`).

That large sieve has the size L of the common clock as its constant, and L grows like e^Q. The
classical constant is N + Q². RH's own rhythms, n^(−iτ), are not on any finite clock at all. Both
gaps need turns that have a **size**: how far a turn is from home, and how big a sum of arrows is.
This note writes that down as N1 rules **before proving anything**. The draft is
[`growing.draft.n`](growing.draft.n). It loads against the whole library, but it holds rules
only, with no theorems.

**Approval.** Pedro approved the chord rule (G3) on 2026-11-06. Its classical
certificate (sin increasing up to half a turn, as the squared chord) is Lean-checked in
[090](../090-n-kernel/).

## What is missing, and why it is exactly one rule

Everything so far is algebra of arrows:
- composing (S3);
- the mirror (S6);
- the law of turning;
- squares, and sums of squares.

That algebra cannot measure. On a clock of size L, the arrows cannot tell the first click from the
k-th click (k sharing no factor with L). Replacing every arrow w by w^k preserves composing,
mirrors and the law of turning (the Galois symmetry of the clock).

So no argument made of squares can prove that one click is a short chord, |1 − w|² ≤ C/L². The
same argument, moved by the symmetry, would prove |1 − w^k|² ≤ C/L² for every k coprime to L,
which is false: a click near half a turn has chord near 4.

**What tells the first click from the k-th is S1: the order of the ticks.** The next click is the
next one. So growing time needs one rule that ties S1's order to S3's arrows. Everything else can
be library.

## The rules (draft)

**G1. Composing points, for every clock** (space, S3). Turns add and masses compose:
`cpt(at(it(D, H), M), at(it(E, H), N)) = at(it(D + E, H), mul(M, N))`. Lists compose point by point
(`cpts`).
- This is one rule for every Q. It replaces `comp3` and the generated `cmp_q`, just as
  `turn.cancelw` replaced the per-clock laws of turning.
- **The mirror** (`mr`): on the clock of size Q + 1, one click back is Q clicks forward. That is a
  definition, not a new rule.
- **The size of a turned sum, squared:** `ab2(Z)` is Z composed with its mirror, |Z|².

**G2. The order** (library).
- `nonneg(Z)`: Z is at least zero. Squares are (`nonneg.sq`), and so are sums and products of what
  is.
- `ge(Y, Z)`: Y is Z plus something at least zero, plus null walks.
- This replaces `below`, which allowed squares only. The cone now has room for the chord law.

**G3. The chord law** (space: S1's order read on S3's arrows). The one new rule:

```
chd(K, L) = |1 − w^K|²  on the L-clock                       (definition)
chord.grow:  tick(K), 2(K + 1) ≤ L  ⊢  chd(K + 1, L) ≥ chd(K, L)
```

Up to half a turn, the chord grows with the turn. Classically: sin is increasing on [0, π/2]. That
is in Mathlib, so the rule can be cross-checked against an imported fact once it is used.

**G4. Fine clocks** (library). `arc(A, M)`: the M + 1 rhythms starting at A. Points that sit apart
get disjoint arcs.

**G5. Growing time** (library, counting only).
- **The size of a reading:** `lg(N, K)` is how many doublings fit under N^K, so log₂ N is
  lg(N, K)/K to within 1/K.
  - This is S1 counting: how many deep homecomings of the 2-clock (2, 4, 8, …) pass before the K-th
    deep homecoming of N. A logarithm is one clock counting another.
- **The growing-time turn** of reading N under rhythm T, at resolution K, is T·lg(N, K) clicks of
  the clock of size L·K (`gt`). It is a place on a clock, refined as K grows.
  - n^(−iτ) is this field: the arrow of a flower is the product of its petals' arrows (S3), because
    lg is additive to within one click.

## What the rules should give (proof plan, nothing proved yet)

1. **Cauchy–Schwarz as a square identity.** Lagrange's identity for n turned sums:
   n·Σ|x_k|² − |Σ x_k|² = Σ_{j<k} |x_j − x_k|². Library only (G1, G2).
2. **The chord bound on every clock: chord ≤ C·arc**, |1 − w^n|² ≤ C n²/L² (with C = 64, say).
   - Cauchy–Schwarz gives |1 − w^n|² ≤ n² |1 − w|².
   - The two halves of a square (the parallelogram law, from the mirror) give
     |1 − w|² + |1 + w|² = 4.
   - Doubling: |1 − w²|² = |1 − w|²(4 − |1 − w|²).
   - With `chord.grow`, every chord up to a quarter turn is at most 2, the quarter chord is exactly
     2, and halving back down from the quarter turn gives |1 − w|² ≤ C/L².
   - On a clock that is not a power of 2, compare it with a power-of-2 clock inside their common
     clock (`sieve.n`), again using `chord.grow`.
3. **One step changes the energy little** (squares only). For neighbouring places S, S′:
   2λ(|S′|² − |S|²) ≤ λ²|S′ − S|² + |S′ + S|². The certificate is |λ(S′ − S) − (S′ + S)|²; no square
   roots are needed.
4. **Gallagher on a fine clock.** Points on the fine L-clock sit M + 1 clicks apart (spacing
   δ = (M + 1)/L), each in its own arc.
   - Within an arc, the point's energy is at most the arc's average plus the steps along it.
   - Summing:
     - the averages give δ^(−1)·Σ|G|², from Parseval on the fine clock (have it);
     - the steps give the differenced signal G_n(1 − w^n), which is Parseval again plus the chord
       bound (2).
   - **Result:** Σ_r |S(α_r)|² ≤ (δ^(−1) + cN)·Σ|G_n|², with c about 16 by this route. Gallagher's
     own constant is π, and the optimal form is δ^(−1) + N − 1.
5. **The arithmetic large sieve.** Turns a/q with q ≤ Q sit at least 1/Q² apart (`spacing`, already
   checked). On a fine clock divisible by every q this gives
   Σ_{q≤Q} Σ_a |S(a/q)|² ≤ (Q² + cN)·Σ|G_n|²: the classical large sieve, up to the constant.
6. **Growing time: mean values of Dirichlet polynomials.** With the readings at log n (G5) instead of
   at n, the same steps bound Σ_r |Σ a_n n^(−iτ_r)|² for rhythms τ_r spaced apart. The input is the
   spacing of the log n's, log(n + 1) − log n ≥ 1/(n + 1), which is counting again. This is the mean
   value theorem behind zero-density estimates.

## Status

- **Design only.**
  - The draft loads against the library (21 rules). There are no theorems, and nothing is proved.
  - **One new rule of space is proposed:** `chord.grow`. It needs Pedro's approval before anything
    is built on it.
  - G1's `cpt.at` is S3 written once for every clock. It agrees with the per-clock `comp3` and
    `cmp_q` already checked.
- **What this buys:**
  - the large sieve with the classical shape N + Q²;
  - the mean value theorem for n^(−iτ).
  These are the standard tools for zero-density estimates and Bombieri–Vinogradov.
- **What it does not buy:** uniform unlocking (082), which is RH. The wall is unchanged.

## The decision for Pedro

Should the chord law enter as a **rule of space**, or as an **imported Mathlib fact**?

- **As a rule of space (recommended).** It is what S1's order means for S3's arrows, and it is the
  only place the order enters. Mathlib's monotonicity of sin is then the cross-check.
- **As an imported fact.** The same fact, but the proofs record a Mathlib dependency instead of a
  rule of space.
