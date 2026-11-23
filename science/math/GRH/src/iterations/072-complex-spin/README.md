# 072 — Complex spins: home walks like almost every turning, except for one drift

Provisional notation, added to keep moving (Pedro, 2026-11-04: "if we need to increase N1 just
for now to attack it, that's fine; clean up later"). Everything marked **[provisional]** is
intermediate N1, to be cleaned up or replaced.

## Provisional notation

- **[provisional] Complex spin count.** `↺s X` is the place of flower X to the power −s, for any
  complex s.
  - **Where it comes from.** It extends 027 rule 4, where `↻pτN` is N^p, and 065's missing
    "half a spin".
  - **What the parts do.** The real part of s shrinks the flower (a weight); the imaginary part
    turns it, by (Im s) × log(place) of a full turn divided by 2π.
  - **Time.** Time τ adds iτ to the count.
- **[provisional] Turning.** `↻θ` puts turn θ on a prime center. Merging adds turns, as in 071.
- **[provisional] Walk to x.** `Σ≤x` is the running total over places up to x.
- **[provisional] Growth.** `≲ x^a` means at most x^(a+ε) for every ε > 0. `≈ε` means within ε.
- **[provisional] The line's count.** `𝓁` is the agreeing line's smooth count of new centers up to
  place x, li(x).
  - **Under a complex spin.** Its walk is Ei((1 − s) log x).
  - **Status.** Library, an analytic interpretation of the line's density.

**Laws inherited.**
- **Merge.** `↺s` of a merge is the product of the `↺s`, because places multiply (agreeing line).
- **Spin counts add.** Spin counts in a row add, as in 027 rule 4.

## N1 statements

1. **The home walk.** H_x(s) = Σ≤x over new centers p and their stacks p^k of `↺(ks) p` / k.
   It is the logarithm of the finite home train (071).
2. **Almost every turning.** With independent turns `↻θ` on the prime centers,
   Σ≤x `↻θ ↺s p` converges as x grows. Its spread after x is ≲ x^(½−σ).
   - **N proof.**
     - **Independence.** The turns are independent: 071 step 1, from placement and the agreeing
       line.
     - **The energy law (065 §1).** Over all turnings, cross terms between different centers
       average to zero. So the energy of the tail is Σ_{p>x} p^(−2σ), and the line's count
       makes that ≲ x^(1−2σ).
   - **Laws used.** Placement, the agreeing line, the energy law. The line's density is an
     analytic interpretation.
3. **Home, minus the line's count.** C_x(s) = H_x(s) − Ei((1−s) log x) − iπ. The iπ is the
   branch of log(1−s) against −log(s−1).
4. **The statement.** C_x(s) → log ζ(s), with error ≲ x^(½−σ), for every σ > ½. **This is RH.**
   - **Analytic interpretation.** The explicit formula. The error is Σ over zeros ρ of
     Ei((ρ − s) log x), which is of size x^(Re ρ − σ). It shrinks like x^(½−σ) exactly when every
     zero has Re ρ = ½.
   - **In words.** Once the agreeing line's own count is removed, home walks exactly as fast as
     almost every turning.

## Records (`drift.py`, `drift.txt`: primes to 10⁸, height t = 50)

| σ | error of home at x = 10⁴, 10⁶, 10⁸ | random spread at the same x | home / random |
| --- | --- | --- | --- |
| 0.60 | 0.138, 0.066, 0.034 | 0.249, 0.138, 0.083 | 0.35 to 0.55 |
| 0.75 | 0.027, 0.0066, 0.0015 | 0.043, 0.011, 0.0033 | 0.38 to 0.64 |
| 0.90 | 0.0054, 0.00068, 0.000066 | 0.0087, 0.0012, 0.00016 | 0.34 to 0.62 |

**Fitted decay exponents, 10⁴ to 10⁸.**

| σ | home | random | RH (½ − σ) |
| --- | --- | --- | --- |
| 0.60 | −0.158 | −0.120 | −0.100 |
| 0.75 | −0.318 | −0.278 | −0.250 |
| 0.90 | −0.477 | −0.431 | −0.400 |

The extra steepness is the log factors: 1/log x for home and 1/√(log x) for random, worth about
−0.07 and −0.04 in this range.

**What the records show.** Up to 10⁸, home is never worse than almost every turning, once the
line's count is removed. It is consistently about half the random spread.

## The same statement three times

- **065.** The energy of the class walk at the homecoming speed 0 is never more than the average
  energy N by more than N^ε.
- **071.** Home is not one of the exceptional turnings: finite turned trains reach it on every
  disc right of ½.
- **072.** Home's walk, minus the line's count, has the energy of almost every turning.

All three say **home's energy is the average energy.** The average side is an N proof every time
(the energy law). The home side is RH every time. Averaging cannot see a single turning.

## What singles out home: the mirror

A property averages cannot see has to be a property of home alone. Home has one that almost every
turning lacks: **the mirror** s ↔ 1 − s (ζ's functional equation, used for characters in 070
step 5). The two halves are known separately:
- **Turned trains have no mirror.** They have no zeros right of ½ for almost every turning, but
  have no mirror.
- **Mirror without placement fails.** Davenport–Heilbronn functions have a mirror but no Euler
  product (no placement), and they do have zeros right of ½.

So RH needs both at once: placement, which gives the energy law, and the mirror. In the language
of turns: **home is the one turning that is also its own mirror image.** That is the next
statement to write in N1 (073).

## Status

- **Provisional notation, marked.** To be cleaned up.
- **N proofs.** Statement 2 (the almost-every side), from placement, the agreeing line and the
  energy law.
- **Analytic interpretations, declared.** The line's density (li, Ei); the explicit formula
  (statement 4).
- **Records.** Finite, up to 10⁸.
- **No Lean.** None, and none before the N1 proof.
- It unifies 065, 071 and 072 into one statement, home's
  energy equals the average energy, and points at the mirror as the property only home has.
