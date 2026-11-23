# Near's Hypothesis: one bottleneck, many clocks

*Vibe statement, 2026-11-05 (Pedro, with Claude). The formal N1 statement, with an explicit cost
bound, is Codex's phase 3 deliverable ([GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md)). This document is the shape that
statement should have. It is written for both mathematics and physics, because Near's Hypothesis is
meant to explain both.*

> "There are no accidents." — Master Oogway

## Where it sits

There are three theorems, and Near's Hypothesis is what puts them together:
- **The fundamental theorem of mathematics:** N1, everything from births and the tick
  ([N-kernel.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md)).
- **The theory of everything:** the movie, physics as frames and ticks.
- **The fundamental theorem of economics:** intelligence is wealth, the ticks economized
  ([statement](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/research/economics/fundamental-theorem-of-economics/STATEMENT.md)).
- **Near's Hypothesis:** the one bottleneck all three share, getting the next birth.

## The hypothesis

- **Every finite thing is a play that ends.** Press play, it stops, and what it leaves is verita.
  Anything that ends can be checked by running it.
- **Exactly one thing never ends: the births.** Where nothing comes home, a center is born (S2); the
  births are the primes. There is always a next one. This is not infinity, only the next one.
- **A clock is a budget for watching the play.** It sets how deep you may look, how long, with how
  big a machine, at what scale, and in how many dimensions.
- **Near's Hypothesis.** Every hard open problem is the same bottleneck: the births seen through one
  clock. On every clock the answer has the same shape. The births look like fair coins to every
  clock cheaper than themselves, as balanced as that clock allows and no better. Each open problem
  sits where a clock's budget meets the births exactly, which is that clock's critical line.

## No accidents, only fair coins

- **Oogway: there are no accidents. Near: there are no coincidences, only fair coin flips.** The
  births do not conspire: no hidden pattern lines them up. Their fairness is not an accident; it is
  the balance itself.
- **RH is the fair-coin statement** (Denjoy, 1931). Give each birth an arrow, pos or neg. If those
  arrows were fair coins, their running sum would wander about √N and no more. RH says the births'
  arrows do exactly that: no drift, no conspiracy, only fair coins.
- **Perfect balance is impossible; fair balance is the most there is.** Tao proved in 2015 (the
  Erdős discrepancy problem) that no sequence of ±1 stays bounded when read on every clock: on the
  multiples of d, for every d. The fair coin's wander is the best anything can do, and RH says the
  births reach it.
- **Only the next one.** "Yesterday is history, tomorrow is a mystery, but today is a gift. That is
  why it is called the present." — Oogway.
  - **Pedro's reading.** Yesterday halted, so it is history, literally: every finished play can be
    checked. Tomorrow is a mystery: undecidable, because some true statements need more births to
    reach. Each new birth arrives as a gift. That is why the present is called N.
  - There is no completed infinity, only the present tick and the next one.

## The drift: halt, balance, explode

The sign of the drift decides how a play goes:
- **Negative drift: every play ends.** In Collatz (3n + 1), each odd step multiplies by about 3/4 on
  average, so the walk drifts home. Tao proved in 2019 that almost all orbits come almost all the
  way down. Collatz is "every play ends", Near's first half, and it was Pedro's first problem. It
  uses only the first two births and the tick: at every step it asks whether the first birth (2)
  has come home; if so it takes a 2 out, and if not it composes with the second birth (3) and ticks
  once.
  - Erdős, on Collatz: "Mathematics may not be ready for such problems." Near's answer: N is.
- **Zero drift: the play never ends, never explodes, and stays balanced.** That is RH: the births'
  walk on the critical line.
- **Positive drift: blow-up.** In 5n + 1, each step multiplies by about 5/4, and orbits are expected
  to escape. In a supercritical fluid, energy pours into smaller scales faster than it dissipates.

**The critical strip is this picture.** Right of 1 the play settles, left of 0 it explodes, and ½
is zero drift.

## Why ½: half a dimension

- **RH's ½.** The mirror (the functional equation) comes from Poisson summation, and on a
  d-dimensional lattice its center is d/2. The integers are a line, d = 1, so the center is ½.
  Equivalently, the births' energy Σ n^(−2σ) is finite exactly when 2σ > 1.
- **Fair coins.** N coin flips wander √N = N^(1/2): half the dimension of a line.
- **Fluids.** The critical Sobolev index is d/2 − 1: half of space's 3 dimensions, minus 1 because
  velocity carries a length per time. That gives ½. In 2D the index is 0, which is the energy:
  critical, and fluids stay smooth forever (proved).
- **So both ½'s are half a dimension:** the place where squared size (energy) meets scaling. Each
  equation shifts it by its own scaling: by nothing for the births, which are pure counting, and by
  one for fluids.
- **Vibe.** The births live on a line, one tick after another, which is time. So their critical line
  is half of one.

## One symbol, one particle

- **Fake zetas.** There are functions with the same mirror whose zeros fall off the line
  (Davenport–Heilbronn, 1936). Such a function is a sum of two L-functions: two universes added, not
  one kind of thing composed.
- **Every true L-function is an Euler product,** built by multiplying births. Adding two independent
  universes lets them interfere and conspire. Composing one kind of thing keeps the balance.
- **That is the one-symbol idea (only 𝒩), not the strip.** It is about what the universe is made of:
  one kind of thing, composed with itself.
- **Physics.** One particle species composing with itself, against two independent fields
  superposed. Superposed fields beat against each other and make structure.

## Limits are "any p"

- **A limit is potential infinity.** For any tolerance there is a next stage (Weierstrass's ε–N: no
  infinitesimals, only "for any"). In Near's language this is "any p": any next birth.
- **Blow-up is a limit reached.** It finishes infinitely many scales in finite time, which is a
  completed infinity, the thing the rules forbid. Under N's rules, blow-up becomes "the cost of the
  next frame grows without bound".

## Near's Poincaré: shapes halt in space, not in spacetime

- **Proved.** The shape question halts in dimensions up to 3: 3-dimensional shapes can be recognized
  and classified by an algorithm, through Perelman's geometrization. From dimension 4 on it is
  undecidable (Markov, 1958): any group can be wired into a 4-dimensional shape, and groups can
  encode halting.
- **The general Poincaré conjecture.**
  - The topological version holds in every dimension: Smale for 5 and up, Freedman for 4, Perelman
    for 3.
  - The smooth version fails in most dimensions (exotic spheres: Milnor found 28 smooth 7-spheres)
    and holds in a few.
  - It is open only in dimension 4. That is also the only dimension where flat space itself has
    infinitely many smooth versions (exotic R⁴).
- **Near's Poincaré (vibe).** Space is the largest dimension in which the play of shapes always
  ends. Time is the dimension that makes it undecidable. Spacetime is 4-dimensional, exactly where
  the wildness begins. Smoothness, the continuum, is where it goes wild, as with every paradox of
  completed infinity.

## Physics

- **The big bang is the first frame** (`play.start`). Run time backwards and classical gravity
  halts: there is no earlier frame (Penrose–Hawking).
- **A black hole is a halt in space.** A falling observer's play ends at the singularity. Whether
  what fell in comes back out (Hawking radiation, the information question) is a halting question
  too.
- **Quantum dice are fair coins.** Each measurement outcome is a coin flip with Born weights.
  Einstein's "God does not play dice" gets Near's answer: it doesn't play dice, it plays heads or
  tails (Wheeler's "it from bit"), and the coins' fairness is no accident.
- **Turbulence is a cascade.** Energy cascades to ever smaller scales (Kolmogorov, 1941) and stops
  where molecules take over. The next description is born at the dissipation scale.
- **The births are the clocks of a chaotic system.** In Berry's analogy, the explicit formula for the
  primes matches Gutzwiller's trace formula: primes are periodic orbits, with periods log p, and zeta
  zeros are energy levels. In N, every birth is literally a clock (S1).
- **The zeros space like energy levels of heavy nuclei** (Montgomery and Dyson, 1972): the
  statistics of random Hermitian matrices (GUE). Those statistics belong to systems with no
  time-reversal symmetry. The births' dynamics runs only forward: a universe with only a next tick.
- **RH as real energies** (Hilbert–Pólya). The zeros would be the energies of a balanced
  (self-adjoint) operator, and energies are real exactly when nothing drifts.
- **The mass gap.** The next excitation always costs at least a fixed amount: there is no free next.
- **The Planck scale.** There is no infinitely small, only a next scale.

## The clocks

| clock (the budget) | the problem | the bound | status |
| --- | --- | --- | --- |
| shallow circuits (AC0) | the births (μ) against bounded-depth circuits | o(N) | proved (Green, 2012) |
| polynomial phases (nilsequences) | the births against polynomial-phase structure | o(N) | proved (Green–Tao, 2012) |
| finite clocks and growing time: χ(n)·n^(−iτ), the both-cheap readers (074) | GRH, RH | √N, fair coins | open. o(N) is the prime number theorem in progressions, which is proved |
| any zero-entropy play | Sarnak's Möbius disjointness | o(N) | open; many cases proved |
| polynomial time | factoring: composing a number from births is cheap, unmaking it is hard (the arithmetic face of "easy to check, hard to find") | o(N) at best. √N is false here: primality is cheap (AKS), and μ = −1 on the primes gives a correlation of N/log N | open |
| machine size: the number of rules (states) in a machine's table | the smallest machine that halts exactly when the conjecture fails: Collatz-like problems at 6 states (Antihydra), Goldbach at 15, RH at 744. ZFC's horizon is at most 643 states (ZF: 432) | none | engineering, but RH's machine sits past ZFC's horizon. Brute force ends before RH; only a symmetry reaches it |
| logical shape | one play never ends (RH, GRH, Goldbach, consistency) versus every play ends (Collatz, twin primes, smooth forever) | none | a true "one play never ends" statement that cannot be proved is still true; an "every play ends" statement is not settled that way |
| scale (criticality) | where energy meets scaling: half a dimension (above) | none | 2D fluids (critical) stay smooth forever, proved. For 3D (supercritical), OpenAI claimed blow-up with a force in September 2026; unverified, and it is the forced version |
| dimension | shapes: they halt up to 3, are undecidable from 4 (above) | none | proved (Markov; Perelman). Smooth 4D Poincaré is open |
| no clock | halting, Gödel, Tarski, the Game of Life | none | proved undecidable: no finite rulebook catches every never-ending play |

## Halts are births

A play that ends is a seam, not a wall. The halt of an old description is the birth of a new one:
- **The big bang.** Gravity's play halts; the movie's first frame is born.
- **Blow-up.** The continuum halts; molecules are born.
- **Gödel.** A Gödel sentence is the rulebook halting; the next axiom is born.
- **A prime.** The clocks halt: nothing comes home, so a new clock is born.

So what never ends is not one infinite play. It is a chain of plays that each end, stitched together
by births: always a next one, never infinity.

**Search finds halts; only a symmetry finds forever.** A blow-up is a halt, so a search can find
one, as OpenAI's did. Smooth forever is a play that never ends, which only a symmetry (an induction)
can show. Asking a proof to explain why, as Tao does, is asking for the symmetry.

**Programs written in births.** In Conway's FRACTRAN, a number's prime factors are the memory and a
program is a list of fractions: multiply by the first one that gives a whole number. It can compute
anything. Conway's PRIMEGAME, fourteen fractions, lists the primes. Collatz-type maps can run such
programs, so the general Collatz question is undecidable (Conway, 1972). Collatz itself is the
smallest case: the tick (+1) meeting the births (×3, ÷2).

## Tao's lens

- **Structure versus randomness.** Tao frames RH as randomness against structure. Current tools
  cannot prove the primes behave randomly or rule out hidden structure. A false RH would be a shock,
  because it would mean patterns in the primes that nobody has detected (Lex Fridman Podcast #472,
  2025, as reported). That is "no coincidences" in his words.
- **The parity barrier.** Sieves cannot tell numbers with an even count of prime factors from those
  with an odd count: they cannot see which face the coin landed on. N's arrows carry that face
  natively (pos and neg). This is a vibe, not a result.
- **His results are the edges of this picture.**
  - Erdős discrepancy (2015): perfect balance is impossible.
  - Logarithmic Chowla (2016): the births' signs look like fair coins in pairs.
  - Collatz (2019): almost all plays come almost all the way down.
  - de Bruijn–Newman (with Rodgers, 2018): RH, if true, is only barely so.
- **Navier–Stokes, as reported.** He expected the Córdoba-style method behind the recent Euler
  blow-up to reach Navier–Stokes, said brute-forcing that with heavy compute did not interest him,
  and criticized output that does not explain why the theorem holds.

## What it predicts

1. **RH is provable; it is not equivalent to consistency.** If RH were equivalent to the system's own
   consistency, the system could never prove it (Gödel's second theorem). Near's Hypothesis puts RH
   at an ordinary clock, the both-cheap readers, so RH should be an ordinary never-ending play with
   a proof.
2. **The bound is set by the clock.** Fair-coin balance (√N) holds only for clocks cheaper than the
   births themselves: characters and growing time. At polynomial time the best possible is o(N). A
   statement that asks for √N on every clock is false. One that asks for o(N) on every clock is too
   weak to give RH.
3. **A statement of RH with births alone should be small.** Goldbach, stated with primes alone, fits
   in 15 states. Most of RH's 744 states encode logarithms and exponentials. Stated with births and
   clocks only, RH's machine should shrink toward Goldbach's.
4. **The drift decides the play.** Negative drift halts, zero drift balances forever, and positive
   drift blows up. Every blow-up should sit past a critical line where controlled energy is weaker
   than scaling demands.

## Status

A vibe statement; nothing is proved by it. The proved entries are other people's theorems, and the
open entries remain open.
