# N trajectory library

Start with the two outputs of the [returning adder](../python/periodic.md).
One spin gives a low bit and a carry. The other triggers a pulse. Four
translated copies run together in the same eight-particle encounter.
Their initial sites are at least 8 apart across copies. In the ideal
closed orbit each particle stays within half a period of its site, so
inter-copy distances stay above $8-2\pi/E>2E$. The interaction law and
viewer are unchanged by this library.

## Run it

From the repository root with Python 3, Node, the renderer dependencies
and Bend 2 (tested with 2.0.41) installed, run

```sh
python3 -B python/orbits.py
bend bend/examples/check.bend
```

The first command samples two uninterrupted periods, checks one output
write and one pulse per pair per period, and compares both full returning
states with their launch state. It inserts the measured words into a
temporary copy of the Bend library, runs the kernel checks and compares
the module to [the recorded boundary](adder/observed.bend). A changed
word, missed event or lost return fails the run. The second command uses
the recorded module and prints `[48n, 527n]` for $31+17$ and $31\times17$.

For a carry that depends on successive observations, run

```sh
PYTHONPATH=python python3 -B -c 'from orbits import streaming_add; print(streaming_add(31,17))'
```

This uses one turn per binary column. The host routes bits between the
four current detector outputs. Each pair keeps its own launch phase.
Bend reuses those four readings for larger calculations, so a proof
does not need another simulation for each bit. The numerical return
tolerance is $10^{-7}$. The [ideal closure argument](../python/periodic.md)
uses an exact root, and is separate from the numeric checks.

## Symbols and proof boundaries

Use [standard.bend](standard.bend) from another Bend file as in
[the examples](examples/check.bend). For instance, `(x + y : S.N)`
dispatches to the ripple of measured half-adders.
The same module exports `divmod(x,y)`, `isqrt(x)` and `maximum(xs)`.
Use the actual divisor. The result of division is `Some{Divided{q,r}}`
when the divisor is positive and `None{}` at zero, including a zero
with spare high bits. The maximum of the empty list defaults to zero.

Use `pack_residues(base,xs)` and `unpack_digits(base,width,x)` for
[fixed-width residue labels](math/radix.bend), least significant first.
Packing reduces each entry modulo the given base. Decoding uses the supplied
width so high zero digits survive. Both operations return `None{}` for base
zero. Decoding also rejects a value that exceeds the requested width.

Use `S.move(displacement,frequency)` and `S.state(position,phase)`
with lists of binary naturals and a binary phase exponent.
`S.weyl(modulus,moves,state)` acts right to left.
`S.weyl_loop(modulus,a,b,laps,state)` runs the four-move loop
with displacement `a` and frequency `b`. Both return
`Some{At{position,exponent}}` in natural coordinates for positive
moduli, and `None{}` at zero. See the [ternary example](examples/check.bend).

| Symbol or operation | Path | Scope |
|---|---|---|
| ℕ, +, −, ×, ≤ | [binary](adder/binary.bend), [order](adder/order.bend) | Inductive proofs on bit strings, with saturating natural subtraction. |
| Exact comparison of arithmetic expressions | [Evaluator](adder/evaluate.bend) | A binary comparison proves the natural inequality or equality for arbitrary sums and products. [A 129-bit result](math/wide.bend) exercises the carry. |
| ℚ, ℂ, conjugation, squared norm | [rational](math/rational.bend), [complex](math/complex.bend) | Signed binary fractions, positive denominators, complex pairs. |
| ζ, η, rational powers | [real and integer samples](math/README.md) | Exact finite checks, with analytic error and identification arguments in prose. |
| Division, modular powers, primality, quadratic characters | [primes](primes/README.md) | General proof of [Euclidean division](primes/euclid.bend) and finite certificates for the actual auxiliary level. |
| Weyl operators and phase loops | [Product](math/weyl.bend), [return](math/weyl_loop.bend), [matrix](volume/weyl_matrix.bend) | Exact modular phase and position for finite split coordinates. |
| Exterior multiplication and contraction, Gram determinant | [volume](volume/README.md) | General path cancellation in Bend, linear expansion and Gram interpretation in prose. |
| Dot products, frames and rank gain | [square](volume/square.bend), [spread](../research/spread.md) and [filling](../research/filling.md) | A [coordinate bound](volume/compression.bend) feeds the [selection](volume/offers.bend). It carries the witnesses and proves the batch bound. The operator estimates and real tolerance argument are in prose. |
| Weighted Gram traces and projections | [Gram](volume/gram.bend), [projection](volume/projection.bend), [inverse images](volume/ramify.bend) | Derives the compression estimate from column norms, the signed trace identity, orthogonal splits and individual kernel bounds. [The geometric inputs](../research/projection.md) are explicit. |
| Selected columns to a signed prime bound | [Endgame](rh/endgame.bend) and [scale](rh/scale.bend) | Uses the selector's unrounded count, the same signed volume twice and a positive window width. [The real interpretation](../research/endgame.md) gives the conditional remainder bound $16L$. |
| Rational cuts and limits | [Tails](math/tails.bend) and [two spin readings](analytic/README.md) | A shared observation excludes opposite eventual inequalities, even with different onset times. The [analytic identification](../research/rays.md) is in prose. |
| Binary square root, maximum, logarithm | [Root and remainder](math/isqrt.bend), [peak](adder/peak.bend), [log](math/log_proof.bend) | General proofs of the floor root, attained maximum and integer logarithm recurrence. The real error bound is in [the transform](../research/transform.md). |
| Prime powers to spin amplitudes | [Sampler](analytic/transform.bend) | Checks offset cancellation, [every rounding step from gaps to amplitudes](analytic/rounding.bend), and exclusion of incompatible tails. |
| Weighted running totals | [flow](flow/README.md) | Universal jump identity and finite observations. The envelope reduction is in prose. |
| Finite Fourier sums and error bounds | [Fejér filter](flow/fejer.bend) and [sieve](rh/pivots.bend) | Overlap and boundary counts for arbitrary dimensions, certified transitions for any finite number of steps. |
| Nonnegative sums and products, cancellation | [inequality language](rh/README.md) | A checked derivation with explicit weak and strict premises. |

## Riemann benchmark

[Read the reduction](../research/riemann.md) for the argument, its
external inputs and the remaining gap. Its [central Bend deduction](rh/check.bend)
uses a single shared volume, rank and scale. All hypotheses refer to
that same family. Replacing one volume by an independent variable leaves
an uncanceled term. The arithmetic and the equality check run over the
measured alphabet. The full RH theorem is still open in this system.

### Where the earlier work went

Use `git show REV:PATH` with the historical sources below. This map keeps
the earlier definitions and their limitations together.

| Historical source | Connection |
|---|---|
| `004268b:ToN/kernel/Kernel/Dynamics.lean` and `34f6941:python/periodic.md` | Pair force, continuous return and detector bounds. The force alone does not select its third input. |
| `e0c548c^:stdlib/Natural.n`, `2dc149f:kernel/naturals.bend` | Addition as a chain and the earlier natural-number induction rules. |
| `a547be3:ToN/math/GRH.md` | Eight-step map to the pinned compact source, including its imported results. |
| `4f7cf9d:riemann/rh/ZetaSystem.lean` | Abstract system. Its canonical example sets the zero at ½, contradicted for ζ by [the center check](math/README.md). |
| `6305be4:math/rh/grh/Scales.lean` and `Endgame.lean` | Same-family volume comparison, remainder and window estimates, analytic implications. The uniform star estimate is a premise there. |
| `3bf9ddd:nc/nt/grh/translate_span.n` | [The rank argument](volume/README.md#choosing-blocks-of-columns) carries partial progress across blocks. A dyadic estimate bounds the number of calls to the local selection rule. |
| `3bf9ddd:nc/nt/grh/landau.n` and `prime_sums.n` | [Identifying the anchor](../research/anchor.md) and [the avoiding twist](../research/twist.md) give the conditional implication on paper. [Prime windows](../research/transform.md) remove the supplied anchor for the zeta benchmark. [The two-ray comparison](analytic/rays.bend) checks the order step for arbitrary tails. |
| `3bf9ddd:nc/nt/GRH_Native.n` and `nc/nt/grh/` at the same commit | Explicit open obligations. [Hasse](../research/series.md), [filling](../research/filling.md) and [the analytic step](../research/analytic.md) now have written arguments. The [volume bound](volume/README.md) applies to every rational sample. |

To run the regression suites use `python3 -B -m unittest discover -s python`
and `node --test tools/*.test.mjs`. The Python suite skips the Bend integration
test when Bend is absent. The direct flight verification above requires Bend.
