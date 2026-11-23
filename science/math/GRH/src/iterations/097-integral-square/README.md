# 097 — The square with exact-spin (ℤ) coefficients, growing on its points

Read against [096](../096-signed-h1/README.md): H¹ needs exact subtraction on the coefficients
(N's exact spins, ℤ), and the Frobenius for every growth then acts on the space (step 1's `grow.n1`).
The test: can this square's intersection numbers be Weil's pairing?

## Result: not with whole-number dimensions

With ℤ coefficients and finitely generated cohomology, every χ(D) = h⁰ − h¹ + h² is a whole number.
Riemann–Roch on a surface makes χ(nD) a quadratic in n, χ(nD) = ½ n² D·D − ½ n D·K + χ(O), so its second
difference χ(D) − 2χ(0) + χ(−D) is D·D.

`self_intersection_integral` (`ForcedReal.lean`, Lean, standard axioms): if χ takes whole-number
values and is a quadratic a n² + b n + c, then 2a = D·D is a whole number.

Weil's pairing is not whole-number valued: for a curve D_f with W(f, f) ≠ 0, the curve D_{tf} has
self-intersection t² W(f, f), every value in an interval as t varies. The square's curves D_f are
continuous combinations of the graphs Ψ_λ, with real coefficients; the integer combinations of Ψ_λ
alone have divergent self-intersection (093). So a Riemann–Roch whose D·D is Weil's pairing needs
**real-valued dimensions**.

## What that leaves

Exact subtraction (096) and real dimensions (097) together: modules over a von Neumann algebra,
with von Neumann (type II) dimension, as in L²-cohomology, where Betti numbers are real and
subtraction is exact. Connes–Consani's Dim_R on C_p (a limit p^(−n) dim) is this kind of dimension,
and their Riemann–Roch strategy calls for a type II Riemann–Roch on the square (arXiv:1805.10501, §3).

So the H¹ that 5.1b needs is: **L²-type cohomology of the square, with von Neumann dimension,
growing acting on the points.** The next test is whether such an H¹ gives χ(D) − χ(D − C) = deg(D|_C)
on the square's curves with Weil's intersection numbers.

## Status

Lean-checked: whole-number dimensions force whole-number self-intersections. Consequence: the
square's H¹ must have real (type II) dimensions. 5.1b, step 5 and RH remain open.
