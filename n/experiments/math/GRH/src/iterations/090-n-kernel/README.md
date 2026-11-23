# 090 — Near's Hypothesis, formal form: the balance law at the core syntax

**Naming (Pedro, 2026-11-06).** The balance law below is adopted as the formal
mathematical form of **Near's Hypothesis** ([NEAR-HYPOTHESIS.md](../../NEAR-HYPOTHESIS.md)):
the fundamental theorem of mathematics and Near's Hypothesis are merged — one statement,
Near's name. The middle syntax (spins/arrows/rings) may change freely so long as its
pieces prove; the conjecture itself stays here, at the core. As the chain below shows,
Near's Hypothesis (formal) conditionally proves the Riemann hypothesis.

**Context.** Pedro, 2026-11-06: repeat 089's isolation one layer down. State the kernel
in N's own syntax — 𝒩, placements, the movie — so the ring/arrow/spin layer becomes
translation to prove, and the one open statement lives at the foundation
([N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md), [N1.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md), [FTM.md](https://github.com/near-research-org/FTN/blob/main/src/FTM.md)).
Paper only; nothing in this folder is N1-checked or Lean-checked.

**The decisive fact**, from N1's own module list ([N1.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md), "Not yet
in the movie"): the missing items are already named in the N language —
*"a square law that bounds well … and Weil's positivity, across all rhythms; rhythms other
than finite clocks (growing time, n^(−iτ)); weighting by the sphere (n^(−σ)); the mirror (S6)."*
The kernel below is exactly those words made one statement.

## The N kernel (conjecture): the balance law

**In N1's words.** In every frame, for every clock the frame affords and every
arrangement of masses within the budget — home and its mirror removed — the energy the
rolled birth arrows place on the clicks where births come home is at most the energy the
arrangement's own squares supply. Squares bound, uniformly: across every finite clock,
and in the limit of growing time with the sphere weight at the half.

**In FTM's words.** Composing one kind of thing — 𝒩 with itself, axiomatic verita from
isomorphic axiomata — leaves no rhythm where the births' verita outweigh their squares.
One symbol, no conspiracy.

**Bracket sketch** (library form; the formal `.n` statement is the deliverable of the
phase 3 work, GOAL.md): a law of every frame, by the movie's induction — holds at the
first frame, survives one tick — asserting `below(pull-energy(births, in-phase), square-energy(arrangement))`
for every clock and every budgeted arrangement with `home`, `mirror`, `rhythm-0` removed.

**Own-syntax statement (2026-11-06): the finite-clock face is stated and
kernel-checked as [`N/src/lang/lib/near.n`](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/lang/lib/near.n)** — the
general-clock rolled pull `qreel` (every clock rolls the births' arrows by its own
turning) and the target `near.movie`: for every k and every clock there is C such
that in every frame the rolled pull splits into a turned-balanced part and a
remainder of fair-coin size. It generalizes `grh4.movie` from the 4-clock to every
clock, with a per-clock constant (GRH strength per clock via the residue
decomposition; the uniform-in-clock form is deliberately not stated). Stated, never
a rule, not proved. The growing-time face still needs T3's two rules.

## The dictionary (ring layer ⇄ N layer)

| ring/arrow layer (084, 089) | N layer (movie) |
| --- | --- |
| arrangement h on [−a, a] | masses the budget 2a allows |
| shift τ_s, arrows w^k | clicks; τ-spins composed (FTM: →Nτp) |
| rhythm t, rings 2πm/log p | clicks where the birth p comes home |
| energy ‖h‖², squares | square.n: a pull composed with itself |
| Parseval, Ψ_X form | parseval.n / signal.n, per clock |
| clocks inside a common clock | sieve.n: spacing, large sieve constant L |
| growing time n^(−iτ) | 088's chord law G3 (S1's order on S3's arrows) |
| sphere weight n^(−σ) | not yet in the movie (N1.md) |
| home and mirror (S6) | not yet in the movie (N1.md) |
| NRC (089) | the balance law at growing time, σ = ½ |

## What is already proven on the ring/spin side (kernel-checked, cited)

- **Parseval for every clock, from the raw signal** — `N/src/lang/lib/parseval.n`,
  `signal.n` (N1-checked; N1.md).
- **Turn arithmetic for every period; the law of turning** — `turns.n` (N1-checked).
- **The first bounding square law** (plain rhythm ≤ twice the readings' energies) —
  `square.n` (N1-checked). The kernel is this law made uniform.
- **Spacing and the large sieve at constant L** — `sieve.n` (N1-checked).
- **Per-tick divisor balance; the whole-universe identity Σ μ(d)⌊N/d⌋ = 1; the twisted
  form** — 085, 086 (N1 kernel-checked).
- **Lean side (089):** the conjecture's statement compiles; term positivity; the
  reach-locality lemma `shiftDiff_of_out_of_reach` (out-of-reach births cost exactly
  their jump) — fresh kernel check, standard axioms.

## What remains to prove in the translation (named, in order)

- **T1.** The balance law at a finite clock is the uniform square law: derive the
  Ψ-form of 089 on a clock of size L from `parseval.n` + `square.n`. Routine shape;
  to write and N1-check.
- **T2.** Growing time: the chord law (088 G3, S1's order read on S3's arrows —
  **awaiting Pedro's approval**, recorded in 088) and with it mean values of n^(−iτ),
  so finite clocks converge to the growing-time statement.
- **T3.** The sphere weight at the half and the mirror (S6) as movie rules: the two
  "not yet" items; with T1–T2 they turn the balance law into 089's NRC exactly.

## Status

- **The balance law — Near's Hypothesis, formal form: OPEN.** It is 089's NRC pushed
  into the core syntax: equivalent weight relocated, nothing diluted away and nothing
  proved by renaming. Through T1–T3, 089, 084 and Weil's criterion (020, Lean-checked):
  **Near's Hypothesis (formal) ⇒ RH** — the conditional proof, with T1–T3 the named
  links still to write.
- T1 is writable now; T2 waits on the 088 rule approval; T3 needs two new movie rules,
  named above, from N1.md's own list.
- Naming: whether the balance law is "the content of the fundamental theorem of
  mathematics" is Pedro's call; FTM.md as written is the composition law (τ2τ3 ≅ τ3τ2),
  which does not by itself imply the balance law, and this folder does not claim it does.
