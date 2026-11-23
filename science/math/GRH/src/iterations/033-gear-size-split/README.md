# 033 — The walk split by each number's biggest gear

Each n ≤ N is sorted by its biggest gear: small (≤ N^(1/3)), medium (up to
√N), or huge (> √N). The walk's steps are then added within each class.

| N | √N | total | small | medium | huge |
| --- | --- | --- | --- | --- | --- |
| 10⁴ | 100 | −94 | 5 | −77 | −22 |
| 10⁵ | 316 | −288 | 72 | −851 | 491 |
| 10⁶ | 1000 | −530 | 643 | −7714 | 6541 |

- **Small gears** stay modest. Their pattern repeats many times inside N.
- **Medium and huge** are each far larger than √N (−7714 and +6541 at 10⁶), and
  they almost cancel each other.

At these cutoffs the medium-gear and huge-gear contributions cancel substantially.
A candidate approach is to pair opposite arrows across the two classes, with a
controlled remainder. Such a pairing and its uniform remainder bound have not
been constructed; the table does not establish a bijection.

A number with a huge gear is a big prime times a small number, and its arrow is
the opposite of the small number's. So the huge class is prime counting
weighted by the small numbers' arrows. The two classes cancel to leading order
because those weighted counts balance (at the strength of the prime number
theorem). The remainder below √N is the RH-strength part.

## Status

Numerical size split and candidate cross-class pairing. The proposed pairing
and a uniform square-root-scale remainder bound are unproved.
