# 071 — Recurrence: RH as the prime train coming back to itself

The bridge from physics (`N/research/physics/theory/numerics/bridge`) put RH as a statement about prime
spins turning over time and coming back. This step writes it in N1, checks finite cases, and
follows it down until it is stuck.

## N1 statement, before any Lean

Library words from 066 and 070: flower, petal, merge, place on the agreeing line, turn.

- **Turns on petals.** Give every prime center (a flower made by a new center around) a turn,
  any fraction of a full turn. A flower's turn is the sum of its petals' turns: merging centers
  adds turns. One flower with all turns zero is **home**.
- **Time turns.** At time τ, each flower turns by τ times the logarithm of its place. Merging
  adds these turns, because places multiply under merging (agreeing line, 066).
- **A finite turned train** is finitely many prime centers, each with its turn. Its **state** at
  weight s adds turn × place^(−s) over every flower built only from those centers. Each such
  flower is one merge of its petals: placement is unordered, with multiplicity. So the state is
  a product over the centers, Π (1 − turn · p^(−s))^(−1).
- **The home train over all centers is ζ.**

**The statement:**

> For every small disc in ½ < Re s < 1, finite turned trains come as close to the home train's
> state as wanted.
>
> Equivalently (Bagchi): the time turns bring the whole train back near home's state with
> positive frequency.

This is RH.

## N steps and their analytic interpretation

1. **The time turns are independent.**
   - **Statement.** No whole-number balance of prime centers' time turns is zero, unless all
     counts are zero.
   - **N proof.** A balance Σ k_p log p = 0 says two different petal multisets have the same
     place. Different petal multisets are different flowers (placement keeps multiplicity), and
     the agreeing line gives different flowers different places (066).
   - **Laws.** Placement, the agreeing line.
   - **Record R1.** The smallest |k₂log2 + k₃log3 + k₅log5 + k₇log7| over k ∈ [−6, 6]⁴ is
     1.9×10⁻⁴, never 0.
2. **The time line reaches every finite set of turns,** with frequency equal to the share of the
   circle-product they fill.
   - **Analytic interpretation.** Kronecker–Weyl, from step 1. This is a declared
     interpretation, not a placement law.
   - **Record R2.** Turns of 2, 3, 5, 7 within 0.3 of random targets: 8.38×10⁻⁵ of the time,
     against (0.3/π)⁴ = 8.32×10⁻⁵ expected.
3. **A finite turned train is never zero,** for Re s > 0. Each factor has |turn · p^(−s)| < 1.
   - **Zeros are full turns.** Around any circle, each gear's state makes 0 full turns, and so
     does any finite train. ζ makes as many full turns as it has zeros inside (argument
     principle).
   - **Record R5.** Gears 2, 3 and 101 make +0.000 turns around the circle at the first zero; ζ
     makes +1.000 there, and −0.000 around a zero-free circle at 0.75 + 50i.
4. **Rouché's obstruction.** On a disc where ζ has a zero, no finite turned train comes within
   min|ζ| (on the circle) of ζ: it would then have the same number of zeros, and it has none.
   - **Record R3 (`trains.txt`).** On the disc of radius 0.05 around ½ + 14.1347i, the best fits
     with fitted turns stay at 0.080, 0.049, 0.045, 0.043 for primes ≤ 30, 100, 300, 1000. The
     floor is 0.039.
5. **No obstruction without a zero.**
   - **Analytic interpretation.** Bagchi's denseness lemma, unconditional: on a disc where ζ has
     no zero, finite turned trains come arbitrarily close.
   - **Record R3.** On the disc of radius 0.05 around 0.75 + 50i: errors 2.3×10⁻³, 2.1×10⁻⁴,
     1.0×10⁻⁴, 1.3×10⁻⁵ for primes ≤ 30, 100, 300, 1000. The floor would be 0.35, and nothing
     stops the error.
6. **Chain.** Steps 3–5 give the equivalence: RH ⇔ no disc right of ½ has Rouché's obstruction
   ⇔ the statement above. Bagchi turns it into recurrence of the time line. The physics reading
   (bridge 004) is that the pull of a prime universe is finite for every exponent above ½.

## What the records show beyond the theorems

**The home train is not a limit of home trains.**
- **The partial products drift.** With every turn at home, the partial products
  Π_{p≤P}(1 − p^(−s))^(−1) do not converge to ζ in the strip. Their logarithm carries a drift of
  size P^(1−σ)/(|1−s| log P).
- **Record R4b.** At 0.75 + 5i the error grows: 0.12, 0.14, 0.22, 0.34, 0.55, 0.91 for primes up
  to 10⁶, tracking about twice that drift. At 0.75 + 50i the drift is hidden by 1/|1−s| until
  very large P (R4).
- **The trains that do match are turned away from home.** At primes ≤ 300 the fitted turns are
  spread around the circle: mean resultant length 0.086, where all-home would be 1 and evenly
  spread about 0.13.
- **What this means.** The home train's state in the strip is reached only through turned
  trains, never through home ones. RH is about which turned trains reach it.

**Why ½ is the edge.** The time line can bring the first P gears near any turns (step 2). The
gears beyond P add a part whose spread is Σ_{p>P} p^(−2σ). That spread shrinks to 0 exactly when
σ > ½: the same divergence that made the spin law exact at σ ≤ ½ (physics numerics 002).

## Stuck

Every step except 5 is an N proof, a finite record, or Rouché. What N1 cannot say yet:

1. **Fractional turns.** Turns are any fraction of a full turn, and time turns by τ log(place).
   The first is 065's missing notation; the second needs a logarithm of a place. 070 has turns
   at roots of unity only.
2. **"Almost every" against "every".**
   - **What is known for almost every turn assignment.** The infinite train converges and is
     never zero right of ½. The proof is the second-moment bound: the spread Σ p^(−2σ) is
     finite.
   - **What RH needs.** That the one assignment home, continued, has no zero there.
   - **Same as 065.** Every coherent positivity is blind at the one homecoming. Here, every
     averaging argument covers almost every turn assignment and misses the one at home.
3. **Records have no "closeness."** "As close as wanted" and "within ε" need a running bound and
   "at most" (027 open item 1, 065 item 3).

**The narrowing.** RH is that the home turn assignment is not one of the exceptional ones. In
the language of turns: infinitely many gears each make no full turn around any loop right of ½,
and RH says they still make none together. Averages already show this for almost every way of
turning them; home is the case averages cannot see.

## Status

- **N proofs.** Step 1 and the factorization of the state, from placement and the agreeing line.
- **Theorems used as declared analytic interpretations.**
  - Kronecker–Weyl;
  - the argument principle and Rouché;
  - Bagchi's denseness lemma and his recurrence theorem (1981).
- **Records.** `trains.py` (R3) and `records.py` (R1, R2, R4, R4b, R5); outputs in `trains.txt`
  and `records.txt`. They are finite numerical checks.
- **No Lean.** Nothing is in Lean yet; none goes in before the N1 statement is complete.
- The step locates the difficulty: home against
  "almost every" turn assignment.
