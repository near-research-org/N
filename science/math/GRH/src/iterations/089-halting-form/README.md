# 089: RH as one machine that never halts

## The N1 statement

`N/src/lang/lib/rh_machine.n`, target `rh.machine`. The machine checks, at every tick N:

    4A² + N⁴B² < 144·N³·B² + 4·A·N²·B,   where A/B = 1 + 1/2 + … + 1/δ(N)

The parts:

- **δ(N)** is the product of lcm(1..m) over m < N.
- **lcm(1..m)** is the product of η(j) over j ≤ m.
- **η is read off the movie.** If exactly one center comes home at tick j, η(j) is its period. A birth is its own period. If two or more centers come home, η(j) = 1.

Only ticks, plus and times appear. There is no ε, no subtraction and no fraction.

## Theorem 1: RH is one machine never halting (classical)

Davis, Matiyasevich and Robinson (1976): RH holds exactly when (H(δ(n)) − n²/2)² < 36n³ for every n. Clearing denominators gives the statement above.

The machine plays the movie and checks the inequality at each tick. It halts exactly when RH is false. The equivalence is the 1976 theorem; it is not derived in N1.

## Theorem 2: if RH is undecidable, RH is true

**Proof.** Suppose RH is false. Then the machine halts at some finite tick k. Each of the k steps is an application of a rule, so the run is a finite proof that RH is false, and RH is decidable. Contrapositive: undecidable means the machine never halts, so RH is true. ∎

**Consequences:**
- The halting theorem says no single method decides every machine. RH is one machine, so the halting theorem does not make it undecidable.
- Proving RH undecidable would already prove RH.
- Every route to RH, halting or direct, is a proof that this machine never halts. That proof is an invariant I(N) with three properties: I holds at tick 1, I(N) implies I(N+1), and I(N) implies the check at N. In N1 this is `tick.induct`.

## Toward the invariant

The check itself does not carry from N to N+1, so the invariant has to be about the movie's state. The first rung makes the machine's lcm part of that state.

**Target `lcm.odometers`:** `st(T, F, Cs, K)` implies lcm(1..T) = ∏ over the clocks of B^(number of digits − 1).

The lcm is read straight from the clocks' odometers. Its proof by `st.induct` has three cases:

| case | status |
| --- | --- |
| `lcm.odometers.start` | proved, kernel-checked |
| `lcm.odometers.birth` | target: the new clock has two digits and gives T = η(T) |
| `lcm.odometers.home` | target: the clocks that gain a digit at T multiply to η(T) |

The home case is unique factorization read in the movie. A center comes home alone exactly when T is a power of its period, and only then does its odometer gain a digit.

## Status

- **Stated in N1:** RH (`rh.machine`), exact, with the equivalence classical.
- **Proved here:** Theorem 2, a short meta-proof.
- **Kernel-checked:** `lcm.odometers.start`.
- **Open:**
  - `lcm.odometers.birth` and `lcm.odometers.home`;
  - after them, the invariant itself, which is RH.

