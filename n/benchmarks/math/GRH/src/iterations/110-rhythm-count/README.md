# 110 — h⁰ as a count of locked rhythms

109 showed the tick sum over pairs grows linearly; the quadratic count lives on the rhythm side.
Two ways to count locked rhythms (zeros) for a curve D_f (`counts.py`, `counts.txt`; first 200 zeros, mpmath).

## (1) Weighted count: 5.1 becomes automatic, 5.2 becomes Hodge index

The curve's energy at the locked rhythms is Σ_γ |F_D(γ)|² = W(f, f) (explicit formula,
`NWeilBridge.pair_explicit_formula`, Lean); it scales exactly as k² (checked on Gaussian bumps of width 0.05
and 0.1). On curves meeting neither fibre the square's self-intersection is D·D = −W(f, f) (Hodge sign, 108), so
h⁰_w(D) := ½ D·D = −½ (energy at the locked rhythms), and Riemann–Roch's quadratic law holds exactly.
(Correction: an earlier draft gave the sign as +.)

But it moves the whole difficulty: "D carries sections" now means h⁰_w(D) > 0, i.e. D·D > 0. Lean (`Chain.lean`):
- `WeilSquare'.riemannRoch_of_weighted`: with effectivity meaning positive self-intersection, 5.1 holds automatically;
- `WeilSquare'.effectivity_iff_hodge`: the first half of 5.2 is then exactly "positive square ⇒ positive
  H-degree", the contrapositive of Hodge index.

On the curves meeting neither fibre, 5.2 then says none of them has positive self-intersection, i.e. the energy at
the locked rhythms is never negative: every term is a square only if every locked rhythm is real (a rhythm off
the line contributes F(γ)·conj F(γ̄), which can be negative). **With this h⁰, 5.1 is a theorem and 5.2 is RH.** The difficulty moves
between 5.1 and 5.2 with the choice of h⁰; it does not disappear.

## (2) Genuine counts

| T | N(T) (locked rhythms ≤ T) | Riemann–von Mangoldt main term | pairs N(T)² |
| --- | --- | --- | --- |
| 100 | 29 | 29.00 | 841 |
| 200 | 79 | 79.19 | 6,241 |
| 300 | 138 | 137.71 | 19,044 |
| 396 | 199 | 199.00 | 39,601 |

- **N(T)** is a genuine count and matches Riemann–von Mangoldt, but it depends only on the region's size, not on
  the curve: no k²·D·D law.
- **Pairs of locked rhythms** are the finite-field mechanism: on C × C the part H¹ ⊗ H¹ of H² has a basis of pairs
  of Frobenius eigenvalues (the mixed monomials of 109). Curves made of growth graphs see only the diagonal pairs
  (γ, γ), and Hodge index on them is "every eigenvalue is real" (|α| = √q). The birth universe's version needs
  an H¹ whose basis is the locked rhythms with growth acting diagonally: Connes's spectral realization does this
  for the rhythms on the line (absorption spectrum); rhythms off the line would appear only as resonances.

## Status

Exact: the weighted count makes 5.1 automatic and turns 5.2 into Hodge index (Lean). Numerical: the genuine counts.
5.1 + 5.2 together remain open, whichever h⁰ is chosen. RH is not proved here.
