# 074 — Two drawings, readers, and where RH sits among them

073 narrowed RH to "home's energy is at most the average", which needs +1 and merging to be
independent on the agreeing line. This step adds the notation for that and sorts every reader we
have used.

## Provisional notation

- **[provisional] Chain drawing.** `→n` is n clicks: counting by +1. It reuses 027's clicks
  ("clicks alone are a number").
- **Flower drawing.** The bracket form `( … )` (066).
- **The agreeing line.** `→n ≅ ( … )` is the named rule of space linking the two drawings (066).
  - **Cheap in each drawing.** +1 is cheap in the chain drawing; merging is cheap in the flower
    drawing.
  - **Between them.** Going from chain to flower is factoring.
- **[provisional] Reader.** `R⟨→n⟩` reads the chain drawing and gives a turn; `R⟨( … )⟩` reads the
  flower drawing. Cost classes:
  - **chain-cheap:** a short record on clicks (digits, periods, rotations);
  - **flower-cheap:** a short record on petals (μ, λ);
  - **both-cheap:** merging multiplies its turns, and +1 changes it periodically or slowly.

## Which readers are cheap in both drawings

These are classical theorems, declared as analytic interpretations:
- **Periodic under +1, and merging multiplies:** a Dirichlet character χ. A completely
  multiplicative periodic function is a character.
- **Slowly changing under +1, and merging multiplies,** with values on the circle: a time turn
  n^(−iτ). This is Kátai's conjecture, proved by Wirsing, Tang and Shao. Erdős (1946) proved the
  additive version: if f adds under merging and f(n+1) − f(n) → 0, then f = c·log n.

**So the both-cheap readers are exactly χ(n) · n^(−iτ),** the twists that define the Dirichlet
L-functions. **The time turns are the only turnings that are compatible with both drawings.** That
is why they are the hard case (072).

## Near's Hypothesis, as a statement about readers (candidate)

> **The class arrow does not see the chain drawing.** For every chain-cheap reader R,
> Σ≤N μ · R ≲ N^(½), with constants depending on R's cost.

It must be about the chain drawing. μ trivially sees flower readers: Σ μ·μ grows like N.

**Instances:**

| reader | drawing | status |
| --- | --- | --- |
| 1 (constant) | both | **RH**: Mertens, M(N) ≲ N^(½) |
| χ(n) n^(−iτ) | both | **GRH**: 070 checked "twisted walk bound ⇒ GRH" |
| bounded-depth circuits on binary digits | chain | o(N) proved: Green 2012 |
| digit sums | chain | proved along the primes: Mauduit–Rivat 2010 |
| rotations e(nα) | chain | log savings, unconditional: Davenport 1937 |
| zero-entropy sequences | chain | o(N): Sarnak's conjecture, open |
| μ(n+1), the neighbour's arrow | +1 | Chowla: open; log-averaged two-point case proved by Tao, 2016 |
| μ, λ | flower | false: they correlate fully |

**The full form and hardness.** In its full form, with readers of polylogarithmic cost, the
hypothesis implies that μ cannot be computed cheaply from the chain drawing. A cheap chain reader
that computed μ would correlate fully. So **RH is the both-cheap corner of a hypothesis whose full
form says factoring-like questions are hard.** Known as the Möbius randomness principle
(Iwaniec–Kowalski, Sarnak); Near's Hypothesis gives it its N1 reason: walking the line back is
hard.

## Records (`readers.py`, `readers.txt`, μ to 10⁷)

The exponent is fitted to the largest |Σ≤N μ·R| at N = 10⁵, 10⁶ and 10⁷.

| reader | drawing | exponent |
| --- | --- | --- |
| 1 | both | 0.469 |
| χ₄ | both | 0.547 |
| n^(−20i) | both | 0.491 |
| e(n/3) | chain | 0.496 |
| e(n√2) | chain | 0.496 |
| Thue–Morse | chain | 0.547 |
| μ(n+1) | +1 | 0.583 |
| λ(n) | flower | 1.000 |
| μ(n) | flower | 1.000 |

Every chain reader and both-cheap reader sits near ½; flower readers sit at 1. Three decades
cannot tell 0.5 from 0.5 + ε.

## Why the both-cheap corner is the hardest

- **For a chain-only reader,** μ·R has no Euler product. Proofs go through bilinear splits
  (Vinogradov's Type I/II sums), which use both drawings, and they give log savings without RH.
- **For a both-cheap reader,** μ·R is itself a turning of placement. Its walk is controlled
  exactly by the zeros of one L-function (072): placement turns the question into a question
  about zeros and gives nothing more.
- **So what is missing** is a method that uses both drawings at once **and** reaches power
  savings. No such method is known.

## Stuck

- **Writing the cost classes as N1 records.** What a "short record on clicks" is needs the 067
  checker extended to the chain drawing. This is task 1 of [GOAL-RH](../../GOAL-RH.md).
- **The exact cost bound.** It must be one that makes the hypothesis neither false (lookup tables)
  nor empty.
- **The both-cheap instance itself.** Proving it is GRH.

## Status

- **Provisional notation, marked.**
- **Declared classical theorems.** The classification (characters; Erdős; Kátai/Wirsing–Tang–Shao)
  and the instance table.
- **Records.** Finite, up to 10⁷.
- **No Lean.** None.
- **Candidate, not a proof.** The proposed connection to the L-function family still
  needs a precise cost model and a proved reader characterization. The classical
  theorems cited above do not establish that unrestricted claim. Neither RH nor
  Near's Hypothesis is proved here.
