# N in one page

Start with the [canonical rules](NOTATION.md) and the
[worked examples from arithmetic to PDEs](EXAMPLES.md). The previous
time-based version is [archived](NOTATION-HISTORY.md).

## The notation

- `ε` is retained; a scoped symbol such as `A` can also name a base.
- `↑` and `↓` retain the forward and reverse directions.
- `≅` is the written isomorphism relation.
- `τ` names one full turn in N. In ordinary mathematics that turn measures
  `τ` radians, with `τ = 2π`.
- Write repeated spin terms explicitly. Numeric multipliers and repetition
  counts are not native shorthand; numbers can appear in the math underneath.
- Omit the explicit zero-turn term. This does not remove zero from ordinary
  mathematics or remove the neutral effect of cancellation.
- A group of statements shares its symbols. Relations may determine a
  symbol, constrain it, or leave it free. Subdivisions are defined through
  repetition relative to the reference whole.

## Define a half-turn

Compare accumulated amounts:

```text
ε↑τ ≅ ε↑π ε↑π
```

\[
\tau=\pi+\pi,\qquad \pi=\frac{\tau}{2}.
\]

## Leave the base variable

```text
A↑τ ≅ A↑h A↑h
```

\[
\tau=h+h,\qquad h=\frac{\tau}{2}.
\]

This common-base amount relation determines the subdivision, not the base.
Other statements can constrain `A`.

## One complete statement

In a separate scope comparing **final circular positions**:

```text
ε↑τ ≅ ε↓τ
```

\[
\tau=2\pi,\qquad e^{i\tau}=e^{-i\tau}=1.
\]

The forward and reverse full turns finish at the same circular position.
Their paths and signed angular distances remain different. Do not infer
equal accumulated amounts from equal endpoints.

## A parameterized expression

```text
ε↑(t·τ)
```

\[
z(t)=e^{i\tau t}.
\]

`t` is a mathematical parameter here. It does not require the previous
model's causal ticks or time-indexed runs.

## Repetition

```text
ε↑τ ε↑τ ε↑τ
```

\[
\text{Written angle: }\tau+\tau+\tau=3\tau=6\pi.
\]

## How to continue

The worked guide separately declares a positive-real exponential
interpretation. With amounts measured in reference wholes, `ε↑x` reads
`e^x`, reverse terms read reciprocals, and concatenation reads multiplication.
Taking logarithms reads the accumulated amount. Conventional base `A`
converts by `A^x = e^(x ln A)`; no prime or frequency is assigned automatically.

Put each statement first, with its ordinary-math translation directly
underneath. Derivatives, integrals, and differential equations belong in
that ordinary math; there are no native calculus operators. Do not insert
numeric multipliers, coefficient arithmetic such as `(a+b)`, or an
unconfirmed conversion.

The [canonical compiler](../src/canonical/README.md) reads this text syntax
through Bend and checks the worked ordinary mathematics through its symbolic
backend. N3D and the older proof code remain behind explicit legacy commands.
