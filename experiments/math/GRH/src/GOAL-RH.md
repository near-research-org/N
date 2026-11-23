# Goal: one question about the birth rule (RH)

**Repository:** `near-research-org/fundamental-theory-of-n` (private), local at `~/Developer/Near/N`, branch `main`.
Read first: [AGENTS.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/AGENTS.md), [N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md), [N-kernel.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md).

**Out of scope.** The migration and transpiler work ([GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md), `N/src/`) runs separately,
in another session. Do not touch it. This goal is only the question below.

## The question

**The birth rule** (`src/iterations/075-birth-rule`) is one rule of space:

> At every tick, every center advances one click, all at once. A center born at tick b comes home
> every b ticks, and deeper every b², b³, … ticks. At a tick where nothing comes home, a new center
> is born there, drawn around the flower of the number of births so far. The flower of a tick is
> the merge of the centers that come home at it.

- **Generation is certified.** With tick 1 initialized without a birth, it draws every
  positive counting number's flower (Lean proof in 078, following the 20,000-tick record).
  - **Births are the primes.**
  - **+1 is a tick; merging adds home-depth multiplicities.** Simultaneous homecoming
    alone gives the least common period, not the product when periods overlap.
  - **The generated drawings agree with 066's arithmetic interpretation.** Reading the
    tick back from an unordered drawing and discharging the 067 line holes is separate work.
- **The arrow of a tick:** + if an even number of centers come home, − if odd, 0 if any comes home
  twice deep. That is μ.

> **Why do the arrows balance like fair coin flips?** After N ticks, |the sum of the arrows| ≲
> N^(½+ε). That is RH.

## What is already established (do not redo; build on it)

| step | result |
| --- | --- |
| 065 | RH is the arrow energy at the one homecoming. Every coherent positivity is blind there. |
| 071 | Recurrence (Bagchi): finite turned trains reach ζ on zero-free discs and hit Rouché's floor at zeros. Home is reached only through turned trains. |
| 072 | Home's walk, minus the line's count, converges like almost every turning (records to 10⁸). Provisional complex-spin notation. |
| 073 | The mirror (from +1) fixes each zero pair's product at the average energy, so RH needs only an upper bound. Mirror alone fails (Davenport–Heilbronn); placement alone is not ζ. |
| 074 | Two drawings (chain, flower) and readers. Readers cheap in both are exactly χ(n)·n^(−iτ), so RH/GRH is the both-cheap corner of Near's Hypothesis. |
| 075 | Birth-rule records: partial-center direction tallies deviate up to 65√N at the recorded cutoff. General cancellation is not proved; the displayed prime product is only the first-depth period. |
| 076 | −2 = 1/ζ(0) is a residue contribution, not the whole thermal sum at every temperature. RH is expressed through weighted scale-energy finiteness. Reversibility alone does not imply that bound; zero-wave expansions need their analytic hypotheses. |
| 078 | Gap births are primes; home depths give factorization; generated flowers equal the Matula–Göbel drawings, all Lean-certified. Complete-cycle arrow functions are not Cauchy in the invariant square norm, so odometer conservation does not directly pass to the full walk. |
| 079 | The exact pair-floor identity and Q(10)=−1 are Lean-certified. A one-sided lower bound for Q is still needed. The partial-center drift is derived in N/prose using classical prime-count and Mertens estimates, not RH. |

**The wall, the same from every direction.**
- **Counting alone** (+1, the tick) gives proofs, but only weak ones.
- **Merging alone** (coming home together) gives proofs, but only weak ones.
- **The balance needs both at once,** with square-root precision.
- **The birth rule is the only place they touch:** a center is born exactly where nothing comes
  home.

## Tasks

0. **The birth rule as a rule of space in the 067 checker.** Replace the named hole "agreeing
   line" with it. Prove, as N steps, that it draws the 066 flowers. Each N step gets its Lean
   lemma only after the N proof.
1. **Find what a birth preserves.** Look for a quantity the rule keeps level because a center is
   born exactly at a gap, and because the newborn's period is the current tick.
   - **Candidates to test on records:**
     - running totals over a full period of the existing centers;
     - the energy of the arrows over windows;
     - anything a birth restores that the ticks between births disturb.
   - **The test.** Report which survive to 10⁸.
2. **Relate tick-time conservation to the required scale-time bound** (076). Tick-time is the
   odometer (+1 on the profinite integers), which preserves Haar measure. RH requires the
   weighted scale-energy bound; it is not a consequence of reversibility or literal constant energy.
   State precisely, in N1, what the carrying over would require of the birth rule.
3. **Near's Hypothesis as an N1 statement about readers** (074), with an explicit cost bound that
   is neither false nor empty:
   - Green's theorem (μ against bounded-depth circuits) as a checked instance;
   - RH as a stated instance.
4. **The narrowed chain as checker records.** Write 071–076 as records, with every analytic
   interpretation a named hole. The checker must print RH ⇐ (one named statement) ∧ (named
   analytic holes).

## Rules

- **N1 first. Lean last.** Numerics are records, labelled as such.
- **Provisional notation is allowed, but marked.**
- **Say when a result is a known equivalence,** and cite it. Do not claim novelty for
  rediscovery.
- Every README ends with an honest status.
- **Each step gets its own folder,** `src/iterations/0NN-name/` (next free number), with the N1
  statement, the N proof and the laws used, records, and the status. Add a line to
  `src/README.md`.
