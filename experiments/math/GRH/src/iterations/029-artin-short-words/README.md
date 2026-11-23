# 029 — Artin's conjecture through short words

**Artin (open).** 2 generates ring p for infinitely many primes p.

## Step 1 (proved): two-gear words

If p − 1 has the word `τ2τq` (that is, p = 2q + 1) with q prime and q ≡ 1
mod 4, then 2 generates ring p. Only two gears need checking:

- **Gear `τ2`:** 2 is not a square on ring p, because p ≡ 3 mod 8 (Gauss's √2
  rule, 027).
- **Gear `τq`:** 2·2 does not land home, because 4 ≠ 1 on ring p.

[TwoGenerates.lean](TwoGenerates.lean), `two_generates`:
`orderOf (2 : ZMod (2q+1)) = 2q`, with only `propext`, `Classical.choice` and
`Quot.sound`.

The first cases are p = 11, 59, 83, 107, 179, 227, 347, 467, 563, 587. For
example, the order of 2 on ring 107 is 106.

## Step 2 (open): are there infinitely many?

| q below | short-word primes p = 2q + 1 |
| --- | --- |
| 10³ | 17 |
| 10⁴ | 89 |
| 10⁵ | 589 |
| 10⁶ | 3,833 |
| 10⁷ | 27,940 |

They keep appearing. Showing that they never stop would prove Artin for 2, and
it requires infinitely many Sophie Germain primes in the restricted class
q ≡ 1 mod 4, which is not proved here.

**The N reading of why it is hard.** Both q and q + q + 1 (`→q→q→1`) must be
single prime gears at once. Adding builds 2q + 1 from q, and the question is
whether it lands on a one-gear word. That is the add-versus-multiply split again,
in its smallest form.

## Status

Historical Lean verification of `two_generates` under the stated prime and
congruence hypotheses. Infinitely many primes satisfying those hypotheses
have not been proved here; Artin remains open.
