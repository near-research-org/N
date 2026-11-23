> Moved here from the N repository (`src/math/GRH/iterations/097-market`) on 2026-11-08: the AI work is N1's.
> Paths below that name N files refer to that repository.

# 097 — The market rounds: measured economics of the mint

**Context.** Pedro, 2026-11-06, night. After 093 (the FTM draft) and 094/096 (the
search conjecture and the learner's foundations), the loop harness was used as a
laboratory: rounds 020–023 measured the economics of proof search directly, every
number settled by `kernel.check_theorem` and nothing else. This README records the
measurements, the laws they support, and their honest status. Round 024 (endogenous
prices) is running as this is written; its results amend this file when settled.

## The measurements (all kernel-minted)

- **020 — cartography.** The search frontier is **goal-shape-limited, not
  depth-limited**: bare tick chains prove to depth 8, addition to 5+5, but qreel
  stalls at clock 2 though clock 3 needs only a 4-step proof. Banking the tick
  lemmas moved the qreel frontier from q2 to q6 in one pass.
- **021 — learning curve.** Compounding is real and **constant-rate**: ~2 rungs
  per chained family per generation, set by how far one search reaches past the
  deepest banked lemma. Families the normalizer clears do not compound;
  compounding lives exactly where search is the bottleneck.
- **022 — oracle ablation.** **Pricing × banking is multiplicative.** Pricing
  without banking ties random; banking without pricing barely beats random;
  together they cleared all 41 targets in ~19 s with zero failed attempts, vs 9/41
  for random at 3× the budget. Prediction is only worth anything as the *ordering
  of purchases*, and purchases only compound when ordered.
- **024 — the market round** (settled after this file was first written).
  - **Learned, bank-conditioned prices fix the planner's mispricing everywhere:**
    every condition using them captured 19/19 qreel targets (the length-priced
    monolith got 6). Learned monolith: mean 75.7 vs 70.
  - **The market removes the birth-order lottery.** Planned birth order (023):
    SD 9.6, range 18. Lowest-bidder market: SD 2.3, range 6. Market with pooled
    leftover budget: **73.3 mean, SD 1.15, range 2** — above both the monolith
    and the planned commune, in every seed. The market's edge is not a higher
    peak but the death of variance.
  - **Stranded budget is the market's one leak:** specialists finish their
    families holding 11–20 s they cannot spend; handing idle budget back to the
    commune (a capital market for ticks) is worth +7 wealth.
  - **Sequencing verdict: ancestor is necessary, not sufficient.** ANCESTOR org
    with learned pricing: 83 wealth, 38/44 deep targets — the round's best.
    LEAF org: 35–38, deep qreel ≈ 1, at equal budget. But ANCESTOR with
    length pricing wasted its own bank (68): early receipts must be ancestors
    of the crown, *and the pricer must see the bank* — the pricing × banking
    law again, at the org level.
  - **Exploration has a price:** the learned policies' failures are probes;
    the planned ancestor org (83) beat the learned monolith (78) because its
    order was bought in advance by 020–023's experiments. Research is capital.
- **023 — commune vs monolith, and the bureaucracy curve.**
  - A diverse commune of 8 mortal provers with a shared bank beat the best
    monolith in 2 of 3 seeds (72, 75 vs 70 of 92) at equal total budget; the trade
    dividend (shared minus isolated banks) was +13 to +41 targets.
  - **Birth order was the largest single effect** (same roster: 57–75). The
    commune wins exactly when the deep-family specialist is born after its
    ancestors are banked. Central planning of birth order is the fragility;
    round 024 tests whether a price market removes it.
  - The monolith lost to specialists because its price signal (statement length)
    **misprices** the deep family: qreel looks long but is cheap once ticks are
    banked. Traders capture a planner's mispricing.
  - **Splitting costs ~9%** even with perfect trade (deaths strand attempts).
    Mortality must buy more diversity than it wastes.
  - **The bureaucracy curve exists and has a threshold.** True-but-uncited junk
    lemmas: flat to J≈200 (cost hides in cheap transactions, +82% each, and in
    fixed timers — work that expands to a deadline makes bloat invisible in
    output); the curve bends at J ≥ 1000 (wealth at fixed budget 28 → 24,
    time-to-clear +54%). **Burn by citation count restores the J=0 baseline
    exactly, in every case.**

## The laws these support (in-model theorems-in-waiting)

1. **Carrying cost of wealth.** Every banked lemma is an asset (citable) and a
   liability (one more rule every search scans). A buy-only learner's wealth-rate
   falls as its ledger grows: the rich get slower unless they burn. Measured:
   the bureaucracy curve and its full burn recovery.
2. **The sequencing law.** The wealth-maximal policy buys the cheapest unbanked
   **ancestor** of the highest-citation reachable target. Early receipts that are
   leaf nodes (cited by nothing) are revenue that moves no frontier. Measured in
   miniature: tick lemmas (universally cited) vs qreel receipts (leaves); the
   birth-order effect in 023. Under test as 024's ancestor-vs-leaf org experiment.
3. **Value is citation.** A receipt's value is the number of future proofs that
   cite it, times what each clock bids. Receipts are **non-rival**: minted once,
   sold to every clock, audited near-free (the NSC asymmetry is the precondition
   of trade). The "consumer vs enterprise" trichotomy dissolves into a spectrum
   of clock sizes; the real variables are citation count × bid.
4. **The strip is the growth rate.** The frontier sits ~2 rungs past the deepest
   banked ancestor. Inside: cheap, already-priced (exploitation). Beyond:
   timeouts, pure waste (explosion). Maximum wealth-rate is the biggest
   affordable bet pinned to that boundary. Classical form: the exploration–
   exploitation boundary, Gittins-priced (096 F-list).
5. **The efficient mint hypothesis (NH's economics face).** In a market with
   public settlements and learned prices, every policy's excess return over the
   market price converges to zero; persistent alpha is exactly **private
   ancestors** (structure the market has not seen). This is Near's Hypothesis
   read on the market clock — "no observer beats the fair-coin residue; all
   profit is structure" — and in the toy market it is a *provable statement*,
   not a hypothesis: 024's settlement logs are the first test (alpha decay as a
   measured curve). The Clay/RH case in this language: the bounty was the posted
   price; a century of failed aggregate effort paid it in expectation; fair coins
   means the problem was correctly priced.

## Honest status

Everything in "Measurements" is kernel-checked and reproducible from
`loop/rounds/020…023` and the scratch banks (`bank020`, `bank_exp1`, `bank023_*`,
all marked `-- Scratch`). Everything in "Laws" is a statement **about the model**,
supported by those measurements, not yet stated or proved as N1/Lean theorems —
named tasks. The mapping to the real economy (firm = learner, law = lemma,
compliance = citation, bounty = price) is a modeling assumption, not a receipt.
NSC is open.
