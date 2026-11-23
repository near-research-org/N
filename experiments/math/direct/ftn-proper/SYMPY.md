# Superseded SymPy experiment

The canonical working syntax is [NOTATION.md](../../../../inventions/n/NOTATION.md), selected
on 2026-11-16 and corrected to use a full-turn `τ`, explicit repetition,
`≅`, and no explicit zero-turn term. Ordinary math appears directly
underneath each native expression or statement.

`spin_sympy.py` is retained as an earlier real-exponential experiment, not
as a validator for that convention. It still accepts coefficient arithmetic
such as `(a+b)`, which Pedro explicitly rejected as native syntax. Its
default examples, `normalized` strings, and regression tests must not be
presented as accepted language examples.

The experiment models signed real growth amounts and `exp(amount)`.
Its historical `τ` support does not establish support for the canonical
syntax restrictions, the `≅` relation, or the circular-position reading
`exp(iθ)`. The latter can identify the endpoints of opposite full turns
without equating their real exponential values.

No runtime migration was made as part of recording the written changes.
