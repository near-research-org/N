# 025 — Mertens' M(N) in N1

Historical notation snapshot; see [N/src/docs/N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md) for the current language.

The gap in the Lean RH chain is one object: the Mertens function
M(N) = μ(1) + … + μ(N). This folder moves its Lean theory into N1 records so
the gap can be read in N1's own terms.

## What moved

Source: [Notches.lean](../019-generating-notches/formal/Notches.lean) and
[NotchesRH.lean](../019-generating-notches/formal/NotchesRH.lean). Both are
proved, with no `sorry`s.

| Lean | N1 |
| --- | --- |
| `ring n k`: the n-ring spun k notches at a time | `→kW`, where W is n's prime word with carry composition (12 = `τ2τ2τ3`) |
| `Generates n k`: `ring n k ≅ ring n 1` | `→kW ≅ →W` |
| `generates_iff_coprime` | the record holds exactly when k and n share no prime |
| `notchSet N` | `notches/n{n}-k{k}.n`, one isomorphism per file (46 records for N = 12) |
| non-generators | `controls/`: false records, such as `→4τ2τ2τ3 ≅ →τ2τ2τ3` (32 records) |
| `pull_eq_moebius`: the generating notches of ring n, placed on the circle, add up to μ(n) | checked by reading the records back |
| `mertens_eq_sum_notchSet`: M(N) is the total over `notchSet N` | checked the same way |
| `EvenSpread` ⇒ `RiemannHypothesis` (`riemannHypothesis_of_evenSpread`) | the gap, stated below |

`python3 -B serialize.py write N` writes the records for rings up to N.
`python3 -B serialize.py check` reads only the `.n` files and recomputes
pull = μ and M(N). That check confirms the translation matches the Lean
definitions. It proves nothing new, and N1's own parser has not yet read these
files, because the N1 sources were being edited when this was written.

## The gap, in N1 terms

`EvenSpread`: list every generating notch of every ring up to N in order around
the circle. The total distance between the j-th notch and the j-th evenly
spaced mark must be at most C·N^(1/2+ε), for every ε > 0.

The notch positions k/n are exactly the Farey fractions of order N. EvenSpread
is Landau's 1924 form of the Franel–Landau theorem: it is equivalent to RH.
Lean proves only the direction EvenSpread ⇒ RH. Mathlib has no Farey sequences.

## Patterns

1. **Inside one ring there is no gap.** μ is fully native:
   - `τp`: the generating notches are every notch except home. All notches
     cancel (`all_notches_cancel`), so their pull is −1.
   - `τpτp…` (a repeated ring): the generating set is unchanged by a 1/p turn.
     The spin symmetry (`spin_sum_eq_zero`) cancels it to 0.
   - `τpτq ≅ τqτp`: carry composition makes μ multiplicative.

   Every cancellation within a ring comes from a spin symmetry of that ring.

2. **The whole gap sits between rings.** M(N) adds up the pulls of different
   rings, and no spin of ring n maps onto ring m. The only exact symmetry
   across rings is `←`: k ↦ n − k reflects every ring, which makes M(N) real.
   Nothing else cancels across rings for free.

3. **The notches have their own one-rule generation.** Neighboring notches
   a/b < c/d satisfy bc − ad = 1. Every generating notch of every ring is
   produced exactly once (Stern–Brocot) from the two notches of `τ1` (0 and 1
   turn) by one rule, the mediant: a/b, c/d ↦ (a+c)/(b+d). This mirrors the
   FTM: there, primes generate every natural by composition; here, `τ1`
   generates every notch by mediants.

4. **The two rules disagree, and that disagreement is the gap.** A notch is
   born in ring b + d, which is **additive** in ring sizes. Its weight in M(N)
   comes from the prime word of its ring through μ, which is **multiplicative**.
   M(N) is small exactly when the additive birth order and the multiplicative
   signs stay uncorrelated up to √N. Every Lean form of the gap has this shape.
   The table lists the six hypotheses that the seven "if X then RH" theorems
   assume:

   | Lean hypothesis | Same gap as |
   | --- | --- |
   | `MertensNative` | M(N) ≤ C·N^(1/2+ε) |
   | `LiouvilleNative` | the same bound, counting all numbers rather than only squarefree ones |
   | `energy` (`EnergyRH`) | energy(N) ≤ C·N^(1+ε), the square of M |
   | `wobble`, `primeWobble` (`EEquationRH`) | prime-count error ≤ C·N^(1/2+ε) |
   | `EvenSpread` (`NotchesRH`) | the notches above |
   | `zeroSide ≥ 0` (`WeilZeroSide`) | positivity on ζ's zeros, the dual side |

5. **Proven so far:** `Baseline.mertens_seven_eighths` gives exponent 7/8
   where 1/2 is needed. It is unconditional. It imports
   `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` from `openai/math`
   (preprint "The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8",
   2026-09-30). The local comparator run reports a statement match, only the
   allowed axioms, and a Lean kernel replay
   (`frontier-upstream/quasi-comparator.log`).

6. **7/8 is a proven ceiling for that method.**
   [BootstrapBudget.lean](../../foundations/BootstrapBudget.lean) shows the
   following:
   - `oai_resonant_active`: the method's budget at its resonant parameter is
     exactly 7/8.
   - `bootstrap_no_gain` and `free_lunch_ceiling`: positive dual weights prove
     that no bootstrap saving within that budget model improves on it.

   The method's engine is six-ring resonance (`product_turn_mean`: a ring spun
   e clicks cancels unless 6 divides e). That is cancellation inside one ring
   again. Its ceiling is the ceiling of within-ring cancellation.

## The mediant rule

`python3 -B serialize.py mediant` writes `mediant.json`:

- **Axiomata:** `→τ1 ≅ →τ1`, the 0-turn and 1-turn ends of τ1's notch.
- **Rule:** `→aW_b ≅ →W_b` and `→cW_d ≅ →W_d`, with bc − ad = 1, give
  `→(a+c)W_(b+d) ≅ →W_(b+d)`.
- **Verita:** all 46 notch records, each derived exactly once, in 45 steps.

N1's juxtaposition multiplies ring sizes, but the rule needs ring b + d. So the
rule cannot be written as one juxtaposition, and the add/multiply split shows up
in the syntax itself.

## The target isomorphism

EvenSpread compares the notches with m evenly spaced marks, where m is the
number of notches. Evenly spaced marks are one ring of size m, which cancels
exactly (`all_notches_cancel`). So the gap, in N1 terms, is:

> **The notches of all rings up to N are isomorphic to one single m-ring, with
> each notch moved a total of at most C·N^(1/2+ε).**

Sorted order is the cheapest listing, so the isomorphism is forced to be the
circle order. What remains is its cost.

`python3 -B serialize.py neighbors` writes the 46 gaps of that order as N1
records. Adjacent notches a/b < c/d have bc − ad = 1, so b and d share no
prime. The gap between them is exactly one turn over b·d. In N1 that gap is the
juxtaposed ring `W_bW_d ≅ W_dW_b` (for example `τ2τ2τ2τ7 ≅ τ7τ2τ2τ2`), which
carry composition makes cyclic. The script checks with exact fractions that the
46 gaps add to one turn.

The displacement of the j-th notch is therefore a running sum of
(1/|W_bW_d| − 1/m) along the circle:

- the **neighbors** come from the additive mediant (b + d > N);
- each **step** is the size of a multiplicative composite ring (b·d).

RH says this running sum stays within N^(1/2+ε).

## What N1 structure gives, and where it stops

- **Exact:** within-ring spins, full-ring cancellation, and its divisor fold
  Σ_{d ≤ x} M(x/d) = 1. That fold determines M completely but bounds nothing.
  Also exact: reflection `←`, and the tree's self-similarity, since the notches
  between neighbors a/b and c/d are the image of a smaller tree.
- **Where it stops:** that self-similarity does not preserve the cutoff. Inside
  the image, "ring ≤ N" becomes the skewed condition b·x + d·y ≤ N. Every exact
  N1 symmetry found so far either lives inside one ring or breaks the cutoff.
  The 7/8 ceiling is the within-ring case.

## Attempt 1: prove MertensNative through the notches

A generating notch is a coprime click. There are two ways to count the
generating notches in an arc. Both end at an equivalent form of RH.

- **A. Sieve: remove each smaller ring's notches.** The count of generating
  notches k/n ≤ α with n ≤ N is Σ_{d ≤ N} μ(d)·L(N/d, α), where L counts all
  clicks. L is the area plus a sawtooth error, so the error of the whole count
  is the sum over d ≤ N of μ(d) times a sawtooth sum. Bounding it needs
  cancellation of μ, which is what we set out to prove. The route is circular.
- **B. Tree: build the generating notches directly by mediants.** No μ appears.
  The count becomes a count of mediant-tree nodes, which are SL₂(ℤ) matrices,
  in a growing region. That is hyperbolic lattice-point counting. Its error is
  controlled by Eisenstein series, whose coefficients carry 1/ζ. This is
  Zagier's equivalence again, so this route is circular too.

**Result:** the notch structure gives no route that avoids an RH-equivalent
estimate. A needs μ's cancellation; B needs the zeros of ζ. Any notch proof
must supply one of those two from outside.

## The cutoff spin

Checked exactly for N = 12, 40 and 97, each at two finer orders: the notches
strictly between order-N neighbors a/b < c/d are exactly the images
(a·x + c·y)/(b·x + d·y), for coprime x, y ≥ 1 with b·x + d·y ≤ cutoff.

- **Exact spins of the cutoff.** The global cutoff is the triangle
  x, y ≥ 1, x + y ≤ N. The only integer change of coordinates that maps it to
  itself is (x, y) ↦ (y, x), which is `←`. Every mediant move skews it.
- **The space of skewed cutoffs.** Pairs (b, d) taken up to tree moves are
  lattice shapes up to SL₂(ℤ), which is the modular surface. A spin that moves
  the cutoff fairly is the horocycle flow there.
- **Known result.** Zagier (1981): RH is equivalent to long closed horocycles
  equidistributing at rate y^(3/4−ε). Eisenstein series control the rate, and
  their exceptions are the zeros of ζ. The cross-ring spin exists. Its
  cancellation rate is an equivalent form of RH, not a reduction of it.

**Conclusion for N1.** Every exact N1 construction here lives on finite rings.
The gap needs a continuous spin on the space of cutoffs: lattice shapes and the
horocycle flow. N1 has no such object yet. Serializing one, starting from the
mediant moves as generators of SL₂(ℤ), is the next N1 construction to build.

## Status

Historical N serialization, finite records and inherited conditional Lean reductions.
The notation and statements about what N1 lacks describe this iteration, not
the current language. The 7/8 barrier discussed here concerns its bootstrap
model. No RH-strength cancellation or equidistribution bound was proved.
