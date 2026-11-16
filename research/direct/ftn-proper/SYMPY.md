# Superseded SymPy experiment

The current written convention is recorded in the opening 2026-11-16 update
of [NOTATION.md](../../NOTATION.md): `≅`, radians, no explicit zero-turn term,
and ordinary math directly underneath each native expression or statement.

`spin_sympy.py` is retained as an earlier real-exponential experiment, not
as a validator for that convention. It still accepts coefficient arithmetic
such as `(a+b)`, which Pedro explicitly rejected as native syntax. Its
default examples, `normalized` strings, and regression tests must not be
presented as accepted language examples.

The experiment models signed real growth amounts and `exp(amount)`.
It does not implement the new radian spelling, the `≅` relation, or the
circular-position reading `exp(iθ)`. The latter can identify the endpoints
of opposite full turns without equating their real exponential values.

No runtime migration was made as part of recording the written changes.
