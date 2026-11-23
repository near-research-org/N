# The fundamental theorem of economics: intelligence is wealth

*Statement, 2026-11-05: Pedro's words first, then the links that point the same way. This is a vibe
statement, and nothing here is proved by it. It is the current form of the working statement in
[CONTEXT.md](CONTEXT.md) §5, and it adds intelligence, time and price coordination.*

## In Pedro's words (2026-11-05)

- "Intelligence is wealth. That's the fundamental theorem of economics, by the way."
- "The only scarce resource is time. And I already knew that, but I didn't know how it related to
  energy. Now I know." It "appears to be about energy, which now I know it's about time, which now I
  know it's about the ticks."
- "Wealth is just coming up with something. Compression and memory … It's like making a mini version
  of the universe that compresses … This perfect predictor."
- "Whoever cracks continual learning wins. It's because it's intelligence, and intelligence is
  wealth."
- "I want to prove why … capitalism works so well, specifically price coordination."
- "It's the link between wealth, intelligence, the Lagrangian, and entropy. This is what N is. It's
  inevitable."

## The theorem

1. **The only scarce resource is time: the ticks.** Energy is how physics prices time. The
   Lagrangian and the action, energy × time, are the universe's ledger, and nature takes the path
   whose action is stationary.
2. **Wealth is knowledge that saves ticks.** A structure is worth the time it saves: the same result
   reached in fewer ticks, with less energy over time.
3. **Intelligence is compression: a small copy of the universe that predicts the next tick.** The
   perfect predictor exists only on paper (Solomonoff, 1964). It is uncomputable, because using it
   would mean knowing which programs halt. Real predictors approach it by acquiring births: new
   knowledge that no fixed rulebook contains (Chaitin).
4. **So intelligence is wealth, and continual learning is wealth compounding.** Whoever keeps
   acquiring births wins. No fixed stock of compute or data beats a system that keeps learning.
5. **Prices coordinate because they are the shortest message that does.**
   - A price compresses everything relevant about a good into one number (Hayek, 1945).
   - Competitive prices are the smallest message space that reaches efficient allocations
     (Mount–Reiter, 1974), and the only such mechanism under Jordan's conditions (Jordan, 1982).
   - In optimization, prices are Lagrange multipliers: the shadow prices of scarce resources
     (Kantorovich, Koopmans).
6. **Markets win because they keep getting births.**
   - Competition is a discovery procedure (Hayek, 1968). Every new firm is a birth.
   - Every failed firm is a halt whose resources are reborn elsewhere: Schumpeter's creative
     destruction, Near's "halts are births".
   - A central planner is a frozen model. It cannot know more than its axioms: the Mises–Hayek
     calculation problem, read through Chaitin's wall.
7. **Hence capitalism.** Price coordination plus free births is the economy's continual learner. It
   economizes the one scarce resource, time, better than any fixed plan, for the same reason a
   learning system beats a frozen one.

## Prices are fractions, and knowledge is verita

- **Knowledge is verita.** All axiomatic verita is all knowledge: finished, checkable truths. Wealth
  is the verita that saves ticks.
- **A price is a fraction:** an exchange ratio, q of one good for p of another. A completed trade is a
  play that ended, so a price is verita: history, compressed.
- **The economy runs like FRACTRAN.** Inventories are the registers, each good a clock. Prices are
  the fractions. A trade is "multiply by the first fraction that fits": the first offer that can be
  filled. Programs written in births, run by markets.
- **Memory against time.** A lookup saves time and costs memory; recomputing saves memory and costs
  time. The best compression minimizes both together: model bits plus data bits (Rissanen's minimum
  description length, 1978). Using knowledge costs energy, so cheaper means faster, which means less
  memory. Any mind counts, silicon or biological, and a socialite's read on people is compression
  too.
- **Determined, not predictable.** The Lagrangian fixes the path, so every decision is inevitable.
  But the primes are fully determined and still look like fair coins to every cheaper clock. A
  decision is inevitable, yet no cheaper clock can know it before it is made (computational
  irreducibility): you have to press play. "You may wish for an apple or an orange, but you will get
  a peach." — Oogway

## The physics underneath

- **Information is work.** Szilard (1929) showed that one bit of knowledge about a system lets you
  extract kT ln 2 of work. His paper's title is "On the decrease of entropy in a thermodynamic system
  by the intervention of intelligent beings". Landauer (1961) showed that erasing a bit costs at
  least kT ln 2. So knowledge economizes energy at an exact exchange rate, and memory costs energy
  both to keep and to forget.
- **Temperature is a price.** Maximize entropy at a fixed average energy and you get the Boltzmann
  distribution, whose Lagrange multiplier is 1/T: the price of energy in the currency of entropy
  (Jaynes, 1957). Prices in economics and temperature in physics are the same mathematical object.
- **Least action is economizing.** In Feynman's version, every path is an arrow turning by its
  action. Near the classical path the arrows add up, and everywhere else they cancel. That is the law
  of turning (N1's `turn.cancelw`): the classical path is where the arrows don't cancel.
- **Entropy and the economy.** Life and economies keep low entropy inside by exporting entropy
  outside (Schrödinger, 1944; Georgescu-Roegen, 1971).

## More economics pointing the same way

- **Becker (1965):** time is the ultimate scarce input in every household's choices.
- **Simon (1981):** human ingenuity is the ultimate resource.
- **Romer (1990):** growth comes from new ideas, recipes that are nonrival: births.
- **The fundamental theorems of welfare economics** (Arrow, Debreu): competitive equilibria are
  efficient. This theorem is about why prices are the way to get there, and why markets keep
  improving.

## Full rationality is least action (Pedro, 2026-11-06)

- In Pedro's words: "people always do the most efficient thing, the most cost-effective thing.
  People are fully, and it's probably a law, fully rational. Even when it appears to be irrational,
  you actually take into account the proper constraints." It holds for "any agent, any intelligent
  being, any computer, really … any computation, so it's fully efficient given where it's going,
  which is related to … the Lagrangian … over time." He flags this as probably the most important part.
- **The principle.** Every computation takes the cheapest path to where it is going once *all* its
  constraints are counted: time, energy, what it knows, what it can compute. Apparent irrationality
  is a constraint left out of the accounting. This is least action read as choice: nature's path
  makes the action stationary, and an agent's path minimizes cost in ticks under its constraints.
- **Prices are the multipliers.** In a constrained optimum the Lagrange multipliers are the
  shadow prices of the constraints. If every agent is fully rational, no free gain is left on the
  table: that is no arbitrage. Positivity in the mathematics (124 `Band.lean`) is the same
  condition: the universe's prices admit no free lunch.
- **Where it comes from.** Friedman's "as if" method (*The Methodology of Positive Economics*,
  1953): judge a theory by whether agents act as if they optimize. Samuelson's revealed preference:
  choices reveal what is optimized. Becker's rational choice (*The Economic Approach to Human
  Behavior*, 1976). Sowell: "there are no solutions, there are only trade-offs." Simon's bounded
  rationality (1955) becomes, in this reading, full rationality under the true bounds.
- **Honest note.** Behavioral economics records choices that break the standard axioms. The
  principle answers by naming the missing constraint. To be a law and not a definition, each
  case must name that constraint in advance.

## Conflict happens across flips (Pedro, 2026-11-06)

- In Pedro's words: political parties and war "tend to happen between like flips, but also between
  like two parties … even inside countries." There is "something about religious domination in like
  the spins," and "this symmetry is like somewhat real. Again, it's related to economics."
- **The reading.** A spin has two states, and a flip swaps them. Societies keep splitting into two
  sides that mirror each other (two parties, two alliances, two faiths), and conflict runs along
  that flip. Mathematically this is the same two-sided symmetry as home and mirror, f and its mirror
  f̃, in the positivity work.
- **The economics.** Trade between two sides is positive-sum: each gives what it values less.
  Fighting over the flip is zero- or negative-sum: one side's gain is the other's loss, and both pay
  the cost. Prices let two sides trade instead of fight. Sowell's *A Conflict of Visions* (1987)
  traces the recurring two-sided split in politics to two views of human nature.
- **Status.** An idea to develop, not yet a theorem.

## Cost is not price; apparent arbitrage is recursion (Pedro, 2026-11-06)

- **Cost versus price.** Cost and price are different things, and the true cost is notoriously hard to
  compute because of uncertainty. That is why prices are set by individuals and coordinated by markets,
  not by a central planner. You cannot charge only the cost (it would not be worth it), and you cannot
  charge an arbitrary spread (you do not know how much the spread can be).
- **Expected uncertainty, power laws.** Beyond not knowing the uncertainty, you must price the expected
  uncertainty: a bet that loses 1x if wrong and makes 100x if right. Sam Altman, "How To Be Successful"
  (2019), §5: "Look for small bets you can make where you lose 1x if you're wrong but make 100x if it
  works. Then make a bigger bet in that direction." §1: "Compounding is magic… Exponential curves are the
  key to wealth generation." §12: "You get truly rich by owning things that increase rapidly in value…
  Time only scales linearly." In N terms, energy is spent and a birth is created.
- **Bubbles: apparent arbitrage is recursion.** What looks like arbitrage at one moment reverses later,
  like the cycles of the zeros: up, then down, negative, then up again, while wealth keeps rising
  overall. A bubble is revenue pointing back into the system: companies selling to each other,
  everyone's revenue resting on everyone else's. When nothing new comes in from outside, it collapses
  (the dot-com bust; Ben Horowitz, *The Hard Thing About Hard Things*). Selling inside the system is
  pointing at yourself; real value points outside the system.
- **Proposed mathematical interpretation (125 `Mirror.lean`, `Freq.lean`, `Price.lean`).** The step is
  |X(g)| ≤ 2W(g), where X(g) = W(g, θg) + W(θg, g) pairs a curve with its own mirror and
  W(g) = Re W(g,g) is the diagonal of the same arithmetic form. Pedro's internal-revenue versus
  outside-value distinction suggests looking for an accounting identity behind this inequality.
  Identifying the diagonal with outside value is still an interpretation to establish, not a
  consequence of its definition. A price beyond the horizon leaves the value of every admissible
  fixed curve unchanged; it can certify positivity if constructed, but cannot change a negative
  value into a positive one.
- **Booms, busts, births and deaths (Pedro).** Bubbles popping, firms dying, ideas dying: booms and
  busts follow one distribution because they are the primes. If births are births, going back to the
  center is death (reincarnation, philosophically): the energy spent on a birth seems to grow, then on
  reaching zero again the cycle dies and recoups it, and a new birth appears. These are Pedro's
  proposed connections, not established distributional or arithmetic identities.
- **Conservation by contradiction (Pedro, 15:12:18 UTC).** "We show that negative energy would make
  it break conservation laws, a proof by contradiction." The proposed proof must identify the
  conserved resource and account for both sides of every birth/death or internal transfer.
- **Time, energy and higher levels (Pedro, 15:14:23 UTC).** Energy is conserved while intelligence
  and entropy rise and fall: "boom and bust on higher and higher levels." This is the economic and
  physical premise Pedro wants used; a quantitative bound on the arithmetic fluctuations must be
  derived from its mathematical realization.
- **Standard calculation checking the interpretation.** For a zero ρ = β + iγ, set t = log x.
  Its factor after dividing by √x is e^((β−1/2)t)e^(iγt). Its real component can cross zero
  repeatedly for any β; a zero crossing alone does not imply β = 1/2 or full recovery of energy.
  Recovery of its squared amplitude after a nonzero duration T would instead require
  e^(2(β−1/2)T) = 1, which forces β = 1/2. The missing derivation is that recovery law for the
  actual arithmetic modes. The abbreviated expression ψ(x)−x = −Σ x^ρ/ρ also omits the pole/trivial-zero
  correction terms and a summation convention; it is not an exact formula as previously written.
- **Where the contradiction currently stops.** `W_shift` (124) conserves each zero's product
  G(γρ)·conj G(conj γρ) even when γρ is not real: the two translation factors are reciprocals.
  It therefore conserves a signed form. To use Pedro's contradiction, the actual Weil form must
  be connected to a conserved quantity with an independently nonnegative initial value, or to
  an exact positive resource representation. That connection has not been proved. N1's `sq.dom`
  proves positivity of squares; it does not identify this arithmetic form with such a square.
- **Claude's current formalization (127 `Mellin.lean`, `Final.lean`).** `Law` is the quantitative
  assertion ψ(x)−x = O(x^θ) for every θ > 1/2. `RH_of_law (hL : Law)` proves the classical
  implication from this assertion to RH. The square-root threshold is not derived there from
  energy conservation or rising levels. The economic explanation is Pedro's proposed source of
  that derivation; the displayed growth criterion and its implication are existing mathematics.
  In logarithmic time t = log x, with R(t) = e^(−t/2)(ψ(e^t)−e^t), the assertion asks that
  |R(t)| = O(e^(εt)) for every ε > 0. This change of variables makes the needed bound on
  accumulated, normalized fluctuations explicit; it does not establish it.
- **Provenance.** Pedro's Claude messages in session `44bdd6bc-1a2e-403b-8b40-a78bcbeca2a9`,
  2026-11-06 at 15:01:25 UTC (cost/price, bets, internal revenues), 15:07:17 UTC (birth/death), and
  15:12:18 UTC (conservation contradiction), and 15:14:23 UTC (energy and higher levels). The economic proposals above are Pedro's. The
  explicit calculations and the named missing implications distinguish the proposals from
  what the existing mathematics establishes.
- **Status.** Pedro's idea, recorded; the mathematics of the step is still open.

## Where it sits

- **The fundamental theorem of mathematics:** N1, everything from births and the tick
  ([N/src/docs/N-kernel.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md)).
- **The theory of everything:** the movie, physics as frames and ticks.
- **The fundamental theorem of economics:** this, the ticks economized.
- **Near's Hypothesis glues them together:** one bottleneck, the next birth
  ([GRH/src/NEAR-HYPOTHESIS.md](https://github.com/near-research-org/GRH/blob/main/src/NEAR-HYPOTHESIS.md)).

## Status

## Intellectual inspiration: Thomas Sowell and Milton Friedman

Pedro's economic ideas draw mainly on Thomas Sowell and Milton Friedman (also recorded in
[CONTEXT.md](CONTEXT.md): "Theory first, keep in mind Thomas Sowell and Milton Friedman"). This
records them as inspiration; it does not claim either endorses the thesis here.

- **Thomas Sowell.** Economics as the study of scarce resources that have alternative uses
  (*Basic Economics*); knowledge is dispersed, and prices carry it to the people who need it
  (*Knowledge and Decisions*, 1980); "there are no solutions, there are only trade-offs" (*A Conflict
  of Visions*, 1987).
- **Milton Friedman.** Prices transmit information, provide incentives and distribute income
  (*Free to Choose*, 1980, with Rose Friedman); economic freedom as a condition of political freedom
  (*Capitalism and Freedom*, 1962); *There's No Such Thing as a Free Lunch* (1975).
- **Where they appear in the RH work.** "No free lunch" is the no-arbitrage reading of Weil
  positivity (GRH/src/iterations/124-step, `Band.lean`): every configuration paired with its mirror has
  non-negative energy, and a positive price on every rhythm certifies it (`Certificate.lean`), prices
  as carriers of knowledge.

A vibe statement; nothing is proved by it. The cited results are other people's theorems, each under
its own conditions. Jordan's uniqueness holds under stated conditions, and Mount–Reiter's global
result has a published critique. The formal theorem remains to be stated over a precise model of
energy, knowledge and wealth, as [CONTEXT.md](CONTEXT.md) §5 asks.
