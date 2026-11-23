# The product is built from the spin force

Written 2026-11-10. `FTN.lean` is unchanged. No RH proof is claimed.

Question tested: is the births' side of the law (the product of the lifts) the
same object as the spin force (the total of the spins)?

`ForceProduct.lean` (standard axioms only):

- `log_product_eq_force`: the power of the product at tick t is the sum, over
  every tick m ≤ t, of the power of m times the force at reach t / m.
- `product_eq_prod_force`: `product t = ∏ m ≤ t, m ^ walk (t / m)`.

`force_product.py` → `force-product-results.txt`: the same identity in exact
integers for N = 1..400 and every 100th N up to 3000, no mismatches. For
example product(4) = 12 = 3¹ · 4¹.

So the product is the spin force read at every shrunken reach at once. This is
the same shape as the staircase identity in `n/experiments/math/direct/staircase`
(sawtooth weights there, powers here). It is an exact link, not a bound: it
does not by itself narrow the open goal.
