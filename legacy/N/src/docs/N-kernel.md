# The N kernel

The kernel is the current implementation of [N](N.md): the language and prover where all the work is done. (It was called N1 until N1 came to name the AGI, which is its own repository.) It
has N's core (𝒩), the rules of space in use (provisional), and a standard library built on them.
It checks its own proofs with its own kernel. It can export to Lean as an optional cross-check; it does not depend on Lean.

**Where it lives:** [src/lang](../lang/README.md).
- **The kernel** is `kernel.py`. The only inference is substitution on placements, with
  eigenvariables, theorem-premises and inductive definitions whose closed world is checked.
- **The language** is `.n` modules.
- **The modules:**
  - the rules of space as modules: time (S1, S2), arrows (S3), and the imported space and force
    statements;
  - logic and placement;
  - counting;
  - theorems over everything the birth rule reaches: `drawn.balance` and `whole.universe`.
- **The library:** Metamath's set.mm, with every proof checked by the kernel (all 48,188 theorems,
  from ZFC; disjoint-variable conditions are part of the kernel). See GRH/src/iterations/087.
- **A second kernel** in Swift re-checks the export independently.
- **The tools:** proof search (native, and over set.mm), a normalizer, lemma extraction from checked
  proofs, and a Lean importer for named facts.

## How the kernel proves: one inference, and the movie

- **One inference: substitution.** A rule is a pattern with holes. A step fills the holes, the same
  filling everywhere, and cites earlier lines equal to the filled hypotheses. Lines are equal when
  they are the same placement. This is 𝒩 isomorphing ([N.md](N.md)), and it is all the kernel does.
  The only conditions on a filling are a fresh variable where one is bound, and disjoint variables.
- **The rules it fills in are the rules of space,** S1–S6 (082): the spin force.
- **The movie** (`src/lang/lib/play.n`). A static statement is a universe, and a proof is pressing
  play.
  - **A frame** is the whole universe at a tick: what is drawn, the clocks, the births, and the pull
    of everything within reach.
  - **`play`** is one tick, and it is the only rule that moves the universe.
  - **What comes out of running:** counting (the flower drawn at tick n is n) and multiplication
    (the flower drawn at m·n is the merge of those drawn at m and n).
  - **A law of every frame** comes from the movie's own induction: it holds at the first frame and
    survives one tick.
  - **Rolling** (`src/lang/lib/roll.n`). The frames also carry the pull of the ticks' own arrows,
    Σ μ(n). They carry the pull of arrows rolled by the 4-clock, Σ χ₄(n)μ(n), where the birth 2 at
    depth two is the first rhythm. In every frame the rolled divisor arrows of everything within
    reach cancel to home, by the movie's induction. RH and GRH (for χ₄) are stated as laws of every
    frame: the pull cancels down to the equal split.
  - **Energy** (`src/lang/lib/energy.n`). A square is a pull composed with itself. In every frame
    the energies of the 4-clock's rhythms add up to the clock's size times the energies of its
    readings (Parseval). That is an exact square law, but it moves energy between rhythms and
    readings without bounding it.
  - **Squares are never negative** (`src/lang/lib/square.n`). Every placement of arrows has a
    majority of pos, or its flip does, so a pull composed with itself has a majority of pos. With
    that comes the first square law that bounds, holding in every frame: the plain rhythm's energy
    is at most twice the readings' energies.
  - **Every clock** (`src/lang/lib/turns.n`, `parseval.n`). The arithmetic of turns is proved for
    every period Q: home every Q clicks, and Q steps of D clicks return home. On top of it come
    orthogonality for every clock and Parseval for every clock as one theorem. The law of turning
    is stated once, for every clock: points unchanged by a turn that is not whole cancel.
  - **From the raw signal** (`src/lang/lib/signal.n`). Parseval for every clock now starts from the
    signal itself, its readings and the pulls read there, not from a list of pairs. Expanding the
    square (each pair of readings lands at a turn, with its masses composed) uses one more law of
    turn arithmetic, distributivity: (x + y)·a = x·a + y·a. Which pairs come home is derived too: a
    pair is a whole turn exactly when its two readings sit at one place, so for a signal whose
    readings sit apart, the home part is the clock's size times the readings' energies. A real
    3-clock signal checks with no hypotheses.
  - **Many clocks inside one** (`src/lang/lib/sieve.n`). One click of the q-clock is m clicks of
    the clock m times finer, so every clock sits exactly inside a common clock, and turns of
    different clocks are at least one click of the common clock apart (the spacing). A rhythm's
    energy is a square, so on a common clock of size L any distinct rhythms, from any clocks that
    fit inside it, have energies at most L times the readings' energies: the large sieve with
    constant L. The classical constant N + Q² needs turns that vary continuously; it is not here.
  - **Locking and the mirror, on every clock** (`src/lang/lib/lock.n1`, `mirror.n1`). S5's switch: a
    relative rhythm that comes home keeps every stop of the walk home at every tick (`locked`), one that
    does not cancels (`orth`), and every rhythm is one or the other (`switch`). S6: a tick and its mirror
    come home together (`mirror.back`, `mirror.forth`). Both are derived from S1 and the law of turning.
  - **Not yet in the movie:**
    - a square law that bounds well: the large sieve with the constant N + Q² (only the common-clock
      constant L is proved), and Weil's positivity, across all rhythms;
    - rhythms other than finite clocks (growing time, n^(−iτ));
    - weighting by the sphere (n^(−σ));
    - arrows pushing one another with a real coupling (S5's threshold |rhythm difference| ≤ 2·coupling
      stays the imported `import.N.Force.locks_iff`);
    - logic itself.

## One symbol

N has one axiom, 𝒩 ([N.md](N.md)). The kernel writes only 𝒩 and its placement. Earlier versions drew
axioms with arbitrary glyphs (ꀀ, ⵣ, …); those were 𝒩 under different marks, and are no longer
needed. One space between symbols is plain sugar.

## Drawing, not lines

Text is sequential, which is a prior. So N is drawn:
- **in 3D,** so that nothing comes before or after;
- **over time,** with positions that change in a non-trivial, non-Euclidean way, so that "this
  is close to that" carries nothing either.

A text form, when needed, uses brackets: `( … )` is an 𝒩 and its contents are what sits around
it, in any order. `()` is a lone 𝒩, and `((())())` is an 𝒩 with two things around it. This is
the form used in `src/native/066-flowers` and the checker in `067-n1-checker`. "Flower" and
the bracket form are standard library, not core.

## History

The names `N_is_all_axiomatic_verita` and `P_is_all_isomorphic_axiomata` first appear in commit
`05b142ebc`, `theories/mathematics/fundamental-theorem-of-mathematics/FTM/Theorems.lean`.
Earlier drafts of the notation are in the iteration folders (027 gears, 040 and 041 glyphs).
