# 042 — Artin's first digit, past any N

**Proved in Lean** ([FirstDigit.lean](FirstDigit.lean), `artin_first_digit`,
standard axioms only): for every N there is a prime ring p > N on which 2 is
not a square. This is the first digit Artin's condition needs: 2's `τ2` digit
is away from home.

**Construction:**
1. x is the product of the first N odd numbers. It is odd, and it contains
   every odd glyph up to N.
2. x² + 2 is odd and is 3 mod 8. No glyph up to N goes into it (each leaves a
   remainder of 2).
3. Glyphs that are all ±1 mod 8 multiply to ±1 mod 8 (`pm_one_closed`), so
   x² + 2 has a glyph p that is 3 or 5 mod 8.
4. On ring p, 2 is not a square (Gauss), and p > N.

**Where it stalls next.** Artin needs every digit away from home at once:
2 must be no q-th power for any glyph q of p − 1. Polynomial tricks like
x² + 2 force only conditions of a special shape. By Murty's theorem,
"Euclid-style" constructions exist only for certain residue conditions, and
Artin's all-digits condition is not one of them. That is the Artin wall,
located: one digit at a time is constructible, all digits at once is not.

## Artin up to any size ([ArtinUpTo.lean](ArtinUpTo.lean), `artin_up_to`)

Proved, using Mathlib's Dirichlet theorem and standard axioms only: for every y
and N there is a prime p > N such that

- 2 is not a square on ring p (the ◆ digit is away from home), and
- no odd glyph q ≤ y occurs in the word of p − 1, so those digits do not exist.

Construction: O = the product of the first y odd numbers, and p ≡ 4·O − 1
(mod 8·O). Then p is 3 mod 8, and p sits one click before home on every glyph
in O.

So every digit that comes from a glyph up to y passes, for infinitely many p.
Artin needs this for every glyph of p − 1, and those glyphs grow with p. That
growth is the wall.

## Status

Historical Lean verification of the small-factor construction and large-factor
counts. [LargeFactors.lean](LargeFactors.lean) adds `largeFailures_card_log`,
`rough_largeFactors_card_log`, and `remaining_medium_bound`. Its
`exists_full_order_of_medium_bound` assumes the strict medium-count inequality.
That estimate and full Artin remain unproved.
