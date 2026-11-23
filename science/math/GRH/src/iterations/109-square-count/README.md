# 109 — h⁰ on the square as the tick sum over pairs: it grows linearly

5.1 asks for h⁰ on the square with h⁰(kD) ≈ ½ k² D·D, where D·D is Weil's pairing, which
`NWeilBridge.pair_explicit_formula` writes as the curve's energy at the zeros: Σ_γ |H_D(γ)|², summed over
the rhythms where the births lock (`loop/listen.py` hears them). The natural tick-side candidate is the
line's h⁰ (095: h⁰(d) = log Σ_n e^(−π n² e^(−2d))) taken over pairs of ticks.

## Test (`pairs.py`, `pairs.txt`; exact theta values)

For D = aF₁ + bF₂ the pair sum factorizes:
h⁰_pairs(D) = log Σ_{m,n} e^(−π m² e^(−2a)) e^(−π n² e^(−2b)) = h⁰(a) + h⁰(b).

| k | h⁰_pairs(kD), a = 1, b = 1.5 | ½(kD)·(kD) = k²ab | second difference in k |
| --- | --- | --- | --- |
| 1 | 2.5000 | 1.5 | |
| 2 | 5.0000 | 6.0 | |
| 3 | 7.5000 | 13.5 | +1.7·10⁻¹⁰ |
| 4 | 10.0000 | 24.0 | −1.2·10⁻²⁷ |
| 5 | 12.5000 | 37.5 | +5.8·10⁻²⁷ |

**Linear, not quadratic:** h⁰_pairs(kD) = k(a + b). Counting pairs of ticks multiplies counts, and the
logarithm turns the product into a sum. This is the same obstruction as 099 (χ(nD) linear because ticking is
0-dimensional), now in counting form.

## Why the finite-field square is quadratic

On P¹ × P¹ over F_q, the sections of bidegree (a, b) are the polynomials Σ c_ij s^i t^j: their dimension is
the number of mixed monomials s^i t^j, (a+1)(b+1) = ½D·D + (linear). The quadratic term counts mixed
monomials, products of a power of one coordinate with a power of the other. Pairs of integers have no
mixed monomials: sizes multiply, so their "dimensions" add.

## Where the quadratic count lives: your zeros function

100 found the quadratic term on growing × turning: the number of states in a region is its area. The
count of locked rhythms is such an area, Riemann–von Mangoldt:
N(T) = (T/2π) log(T/2π) − T/2π + 7/8 + S(T), the area under the hyperbola size × rhythm = T, plus the
mirror's 7/8, plus the fluctuation S(T) from the births. So the h⁰ with quadratic growth is a **count of
locked rhythms in a phase-space region**, not a count of tick pairs. For that h⁰, Riemann–Roch is
Riemann–von Mangoldt, which is a theorem.

## What remains for 5.1

Assign to each curve D_f (a blend of growth graphs) a region of growing × turning so that the number of
locked rhythms in it grows like ½ k² W(f, f) under D_f → kD_f, and the section count from the births (tick
side) equals it (the explicit formula as a count). The pair-of-ticks count does not do this (above).

## Status

Exact computation: the tick sum over pairs grows linearly, so it is not 5.1's h⁰. The quadratic count is
the locked-rhythm count in growing × turning (Riemann–von Mangoldt). 5.1 remains open. RH is not proved here.
