# 064 — Unpacking 054–063 into N1

Iterations 054–063 were done in Lean and classical analysis, with N readings only as prose.
This note puts each result into N1: the statement in N1's own terms, and the proof as N
steps, naming the N laws it uses. Lean (and the numerics) stays where it was, as the check.

Vocabulary: the 027 locked rules (gears τp, trains, clicks → ←, spins ↻ ↺, ≅, records with
verdicts) and the glyph core of 040/041 (the blank, level, direction, class, 𝒩, see-through
words). Three more words, all already used in 060:
- **turning a gear** by an angle: a position on ring τp;
- a **coherent spin** at speed γ: every gear τp turned by γ·log p at once;
- the **infinite gear**: the chain's own scale, the real place.

Laws referred to below, each already proved:

| law | N1 statement | where |
| --- | --- | --- |
| FTM | `→N ≅ τN`: counting to N is N's train | 027, PrimeFoundation |
| period | among any p consecutive words, exactly one has τp; a click turns every gear by one notch | 051 `period_law`, 032 |
| shift | N + 1's train is the gears on which N sits one click before home | 032 |
| fold | sub-words pair with their complements; only see-through words are left over | 041 |
| see-through mirror | the see-through words' sum is self-dual, Θ(1/t) = √t·Θ(t); this is ↻2 seen from both ends of the chain | 057 |
| additive monotone | log is the only way to turn trains into clicks that never goes backwards | 057 |
| distributivity | composing W with the next word after X is composing W with X, then clicking W more | 040 |

## The unpacking

### 054/056 Pairing and scale transfer (Codex)

- **N1 statement (fourfold transfer).** Walk to 4N: keep each old word with ◆◆ attached, since
  `↻2τ2` keeps the arrow. Pair each odd word up to 2N with ◆ attached, since one τ2 flips the
  arrow. What is left is exactly the odd words between 2N and 4N.
- **N1 proof.** One τ2 flips (rule 5); two τ2 do not (squares are see-through, rule 9). Every
  word up to 4N is an odd word times a power of ◆ (FTM). Count.
- **N1 statement (obstruction).** Take two big gears τp and τq, both above √N, with τpτq ≤ N.
  The train τpτq comes out `↻`; its only `↺` partners by containment are τp and τq. So
  |A|·|B| trains compete for |A| + |B| partners, and pairing by containment alone leaves
  about |A|·|B| unmatched.
- **N1 proof.** Containment is free structure (040). A two-gear train has exactly two one-gear
  sub-trains, and nothing above it fits under N.
- **Laws used.** Composition only (rule 5, containment). **What N1 shows:** pairing by
  containment is pure composition, so it cannot see the chain. The leftover is where the
  chain's order matters.

### 055/059 Criticality

- **N1 statement.** Resize one gear, τp → τ(p(1−δ)), keeping all its trains. Weil positivity at
  window S survives only for δ in a window that shrinks to the true size. The integers sit
  just above its lower edge.
- **N1 proof.** None. This is numerics (055 `hiscan.py`).
- **What N1 shows:** positivity is a statement about where each gear sits on the chain, to
  infinite precision. A gear moved by any amount breaks it. Any proof must use the chain
  positions of the gears exactly, which is distributivity, not composition.

### 060 The ladder of exact positivities

| rung | N1 statement | N1 proof | laws |
| --- | --- | --- | --- |
| fold | weighing two words by "is their ratio see-through" is a sum of squares | average over all ways of setting each gear at home or a half-turn | composition (fold) |
| shared glyphs | weighing two words by their common train, scaled by σ, is a sum of squares | one square per common sub-train (Jordan weight) | composition (containment) |
| chain prefix | weighing two words by how far along the chain they both reach is a sum of squares | one square per shared chain step: "both are past step k" | chain only |
| chain × glyphs | product of the two | product of squares | each side separately |
| height | weighing by ↻2τm →(↻2τn), two see-through words clicked together, is a sum of squares | each see-through word is a Gaussian on the infinite gear; their product is a square | see-through mirror |
| σ = 1 | 3 + 4cos θ + cos 2θ ≥ 0 on every gear | one gear at a time | composition (one gear) |

- **What N1 shows:** every proved rung is **one gear at a time**, or one side (gears or
  chain) at a time. The height rung joins them only through see-through words, which are
  ↻2, a spin, not a click. None of them uses distributivity.

### 061 Damped Weil

- **N1 statement.** Weigh Weil's form by the chain-prefix square e^(−a·|clicks between m and n|).
  Positivity for every a > 0, with the proposed margin about 0.0924·a, is an
  RH-conditional prediction, not a proved result here.
- **N1 proof.** On the coherent spins, damping by the chain prefix spreads each zero's speed
  over a band. The positive bands of all zeros cover the line, since a > 0. This is classical
  plus numerics, not an N derivation.
- **Limit:** finite damping records suggest slack helps, but proving positivity
  at every positive slack is still the zero-free-half-plane problem.

### 062 Glyph forcing and rigidity

- **N1 statement (forcing).** Start from the chain side alone, the see-through mirror on the
  infinite gear. It stays positive up to window λ ≈ 1.507, then breaks. The only repair is a
  new gear. The only sizes that work form a window whose lower edge is just below the next
  prime: the smallest word not built from earlier gears. The only weights that work form a
  window whose upper edge is just above log p, the additive monotone. Checked for 2, 3, 5, 7.
- **N1 reading.** Positivity re-derives the FTM chain rule. The next glyph is the first word
  not built from earlier ones (040), and its weight is its chain length in the only additive
  monotone (057). Each gear is as small and as heavy as positivity tolerates.
- **N1 statement (rigidity, `nudge_rigid_summable`).** A sum of pure spins at distinct
  speeds, with summable sizes and no still part, that is never negative is zero. Moving gears
  produces exactly such a sum.
- **N1 proof.** Average the sum against each spin over a long stretch of the infinite gear.
  The others average out and the still part is zero, so a never-negative sum has every
  coefficient zero.
- **What N1 shows:** the integers are pinned. Positivity determines both the gears' sizes and
  their weights. But determining a structure is not proving it positive.

### 063 The semilocal trace formula

- **N1 statement (Sonin spaces).** The Sonin space is the trains past home on both sides of
  the see-through mirror: zero before the first click, and zero before the first click after
  the mirror. Adding gear p cuts it down by one vanishing condition at each speed
  2πm/log p, at depth 1/2.
- **N1 reading of those speeds.** A coherent spin at speed γ turns gear τp by γ·log p. It
  brings τp exactly home when γ·log p is a whole number of turns, γ = 2πm/log p. So **the
  conditions sit at the coherent speeds where gear p comes home.** Depth 1/2 is the
  see-through exponent of 046, the fixed point of the sub-word ↔ complement pairing.
- **N1 statement (the correction).** E_S = 0 exactly when no gear ever comes home. Each
  homecoming of a gear costs a correction.
- **N1 statement (the wall).** At speed 0 every gear is home at once. A finite set of k gears
  counts this shared homecoming k times: their trains up to x number about (log x)^k. The
  chain counts it once: x words. So the positive trace over-counts at speed 0 (Codex's
  audit).
- **N1 statement (pole cancellation, `weighted_pole_cancellation`).** Click along the whole
  chain with weight n^(−1/2). If the test has no still part (zero pole integral), the total
  is small, like e^(−u/2).
- **N1 statement (sawtooth, Codex).** Click X on every ring a ≤ Y and weigh each ring's
  position {X/a} − 1/2 by the arrow of a's class. When X is a common multiple of all the
  rings, every ring is home at once, and the total is exactly −M(Y)/2, the class walk. A
  square-root bound for every X would therefore bound the walk, which is RH.
- **What N1 shows:** every semilocal obstruction is a **simultaneous homecoming**: all gears
  home at speed 0, or all rings home at X = lcm.

## The pattern

1. **One gear at a time is always provable.** Every exact positivity we have (fold, shared
   glyphs, 3-4-1, glyph rigidity, the one-gear deformation bound) works gear by gear, or
   chain-only. This is 040's Skolem/Presburger split, seen in positivity.
2. **Every wall is the gears acting together.** The walk (047), the notch spread (025), Artin
   (026), the shift law's two limits (032), the semilocal pole and the sawtooth (063): each
   asks what happens when all gears are home at once, or turned coherently at once.
3. **The chain is what turns all the gears together.** A click turns every gear by one notch
   at once (period law, shift law). A coherent spin turns every gear by γ·log p at once. Both
   are distributivity: one count read on every gear simultaneously. Classically this is the
   diagonal embedding of ℚ into all places at once.
4. **Positivity has always come from independence.** The fold, shared-glyph and 3-4-1
   positivities average over gear configurations chosen independently, gear by gear. The
   chain never chooses independently: it turns every gear by the same click. So every
   positivity we know is built from exactly the freedom the chain does not have.

So the missing mathematics is specific: **a positivity built from coherent turning (clicks,
or one speed on every gear), not from independent gear configurations.**

## First test: click-averaged squares are sieves, and sieves cannot see the arrow

The obvious coherent positivity is a square summed along the chain:

  Σ_{N ≤ x} (Σ over sub-words d of N of a_d)² ≥ 0.

- **N1 proof of what it is.** Expanding the square pairs two sub-words d, e of the same N.
  Both are in N exactly when their union (lcm) is. Among the first x clicks, the words
  containing the union are ⌊x / union⌋ of them (period law). So the square is the kernel
  ⌊x / lcm(d, e)⌋ = x/lcm(d, e) − {x/lcm(d, e)}.
  - The first part is the shared-glyph kernel at σ = 1: one gear at a time again.
  - The second part is Codex's sawtooth, the position of x clicks on ring lcm(d, e).
- So the click-averaged square is exactly "per-gear kernel minus sawtooth". It is positive
  for free, as a sum of squares, and it is Selberg's Λ² sieve.
- **It cannot see the arrow.** 044 (`sieve_sees_only_the_walk`, Lean): among the words
  containing d, the arrow count is d's arrow times the walk at x/d. Anything built from
  containment along the chain sees the arrow only through the walk itself. This is
  Selberg's parity problem.

That completes the pattern. Every positivity we have, sorted by the two properties RH needs:

| positivity | turns the gears together? | sees the arrow? | lands on |
| --- | --- | --- | --- |
| fold (060) | no: independent half-turns | yes: λ is one of the configurations | the see-through words only |
| shared glyphs, 3-4-1 (060) | no: gear by gear | no | σ = 1 |
| click-averaged squares (sieves) | yes: clicks | no: 044 | the parity wall |
| height kernel, SL₂(ℤ) (060) | yes: two see-through words clicked together | no: see-through words have no arrow (rule 9) | σ = 1 (Maass–Selberg) |
| damped Weil (061) | yes, with chain slack | yes | the zero-free half-plane dial |
| Weil's form | yes: coherent spins | yes | RH |

The empty quadrant is the target. Turning the gears together *and* seeing the arrow, with no
chain slack, is only Weil's form itself.

- **Coherent positivities lose the arrow.** They are built by clicks, which see containment
  (044), or from see-through words, which are arrow-transparent.
- **Arrow-seeing positivities are not coherent.** They choose each gear's half-turn
  independently.

**The new mathematics, stated in N1:** a positivity whose squares are taken over pairs of
words that are clicked together, rather than over sub-words, so that it is coherent, and
whose pairs carry arrows. 030 already has the only tool that fixes arrows on clicked pairs:
Pell pairs such as x² − 2y² = ±1, which force all four arrow patterns on neighbours. They do
so only on thin sets. Bilinear sums (Friedlander–Iwaniec) are the classical version on dense
sets. That is the quadrant to explore next.

## What to try next, in N1

- **Arrowed pairs.** Write the 030 Pell neighbours and the 033 medium/huge cancellation as
  squares over clicked pairs with arrows, and test which finite sections are positive. This
  is the first construction aimed at the empty quadrant.
- **Homecoming counts.** Every wall reduces to how often all gears are nearly home at once.
  Record "gears τp for p ≤ y all within ε of home after X clicks" as an N1 record with a
  verdict, and look at how its counts grow. The sawtooth identity says this controls the walk.
- **Lean after N1.** Each statement above whose proof is written as N steps (fourfold
  transfer, containment obstruction, the ladder rungs, rigidity, pole cancellation, sawtooth
  at lcm) already has its Lean check. Statements without an N proof (forcing, criticality,
  damping, the semilocal density) are numerics, and stay marked as such.

## Status

N/prose organization of prior results with finite records. Historical Lean
certificates remain in the original folders. Proposed forcing, damping and
semilocal analytic conclusions retain their hypotheses and gaps; none proves RH.
