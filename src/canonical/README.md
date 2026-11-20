# Canonical N compiler and mathematics

The language is specified in [NOTATION.md](../../research/NOTATION.md).
The acceptance corpus is [EXAMPLES.md](../../research/EXAMPLES.md).

The default `src/bend/main.bend` frontend parses UTF-8 N text in Bend 2 and
emits a structured JSON representation. The Python driver invokes that
frontend and translates its output into ordinary mathematics using SymPy.
It has no replacement Python parser for N source.

## Install and run

Install Bend 2 in `~/.bend/bin/bend`, put `bend` on PATH, or set `FTN_BEND`.
The Python mathematics dependency is pinned in
[requirements-canonical.txt](../../requirements-canonical.txt):

```sh
python3 -m pip install -r requirements-canonical.txt
python3 n.py --help
```

Alternatively, without installing into the current Python environment:

```sh
uv run --with sympy==1.14.0 python n.py examples
```

For a file `example.n` containing:

```text
ε↑x ≅ f↑τ
```

\[
f(x)=e^x.
\]

```sh
python3 n.py compile example.n
python3 n.py explain example.n --input x
python3 n.py solve example.n --input x
```

`--input x` leaves `x` as an independent mathematical input. `--bind B=2`
supplies a conventional numerical base. Domain flags such as `--positive x`
are ordinary-mathematics metadata, not new N source operators. Input values
are parsed with a restricted numeric grammar, never evaluated as Python.

Direct Bend commands are also available:

```sh
bend src/bend/main.bend check example.n
bend src/bend/main.bend transpile example.n example.json
```

`check` reports **syntax validity**. It does not assert that the equations
are true or consistent. Use `solve` for mathematical analysis. The Bend
runner can print its own typechecking diagnostics on standard output;
the explicit output file contains clean JSON.

## File grammar and scope

- A symbol is one Unicode letter. `ε` and `τ` are the reserved reference
  symbols. Other letters, including `π`, acquire meanings through the scope.
- A term contains a base, `↑` or `↓`, and an amount. The documented amount
  form `(x·τ)` is also accepted. Numeric literals, coefficient expressions,
  arbitrary parentheses, native calculus operators, and repetition counts
  are rejected.
- Adjacent terms compose. A comparison has exactly one `≅` with nonempty
  sides. A standalone expression is allowed for the documented observations.
- Consecutive nonblank lines share their symbols. A blank or whitespace-only
  line ends the scope. Separate scopes have independent assignments.
- Horizontal spaces and tabs are accepted, as are LF and CRLF line endings.
  Comments and chained comparisons are not introduced by this implementation.
- Malformed UTF-8 and trailing nonlanguage text are rejected. There is no
  automatic fallback to the historical binary format.

The JSON IR has `version: 1`, a list of `scopes`, and `statements` with source
line numbers, `lhs`, and `rhs`. A standalone expression has `rhs: null`.
Each term retains its base, direction, amount, and optional explicit `unit`.

## Mathematical interpretations

Select the interpretation explicitly; the default is the positive-real
exponential reading used for the worked arithmetic and calculus examples.

- **Real:** `τ` has normalized amount 1, `ε` represents ordinary `e`, and a
  term has value `A^x` or its reciprocal. The emitted logarithmic equation
  retains base conversions through `log(A)`. Conventional bases must be
  positive. Base 1 does not determine its exponent.
- **Amount:** compares accumulated amounts at a common base. A forward
  full turn differs from a reverse full turn. An unknown cross-base rate
  cannot be invented merely to make a comparison succeed.
- **Circle:** epsilon amounts are projected to `exp(2π i x)`. Full turns
  can have equal endpoints despite different signed amounts. General
  angular conversions for other bases are unsupported, and endpoint
  equality is not used to select a unique unwrapped amount.

These are explicit mathematical interpretations of the source, not a new
motion law. A numerical equality between circular endpoints never silently
replaces a constraint on accumulated amounts.

The solver reports unresolved constraints, conditional answers, multiple
branches, underdetermined systems, and contradictions rather than treating
successful parsing as proof. Domain conditions and original equations must
be checked against each returned assignment. Symbolic computation here is
not a Lean kernel proof or a complete decision procedure for mathematics.

## Arithmetic through PDE acceptance

```sh
python3 n.py examples
python3 -m unittest discover -s tests -p 'test_canonical_*.py'
```

The acceptance command extracts all 32 native examples from the documentation,
compiles them through Bend, and solves the generated equations with their
stated independent variables and domains. It checks the resulting expressions
against the documented mathematics. Derivatives, integrals, initial values,
and PDE residuals are then calculated from those derived outputs.

Expected formulas are assertions, not substitutions fed into the solver.
Mutation tests change the N source and verify that an incorrect heat solution
or incorrectly placed integration constant fails the corresponding check.
No native derivative, integral, or PDE syntax has been added. Checking these
particular solutions does not claim to solve arbitrary PDEs.

## Transpile to Lean

```sh
bend src/bend/main.bend lean example.n Example.lean
bend src/bend/main.bend -- lean example.n Amount.lean --interpretation amount
```

Bend 2 reads N and emits Lean 4 with Mathlib directly from the parsed scopes.
Use `--` to pass interpretation and metadata flags through the Bend runner.
For example, `--input x --positive x` keeps `x` free and states its positivity.
The Python CLI can also launch the Bend emitter and check its output with Lean.

```sh
python3 n.py lean example.n --input x --positive x --check
```

Each scope with something to state becomes a `structure ScopeK … : Prop`
whose fields are its statements under the selected interpretation, the
positivity of its bases, and any stated domains or bindings. A scope of
standalone expressions with nothing to state gets only its value definitions. The native statements are kept in the
comment directly above their Lean form. `ScopeK.Consistent` is the
proposition that the scope has an assignment: symbols named with `--input`
stay free and the remaining symbols are existential. A standalone expression
becomes a value definition.

In the real reading the file also states and proves `ScopeK.amounts`: every
assignment of the scope satisfies the logarithmic equations
`Σ ±amount · ln base` that the SymPy backend solves. Only that direction is
emitted; the converse, from those equations back to the scope, is not.

`--natural n` and `--prime p` state two further ordinary-mathematics domains,
a whole number and a prime number, as fields. Like `--positive`, they are
metadata and add nothing to N source. The Python launcher's `--check` compiles the emitted file
with the pinned Lean and the built Mathlib (`.lake/packages/mathlib`, or
`FTN_MATHLIB` and `FTN_LEAN`) without writing into the checkout.

The emitted structures are statements. Emitting them proves neither that a
scope is consistent nor anything about the retained N3D targets. In the real
reading `τ` in a base position has no Lean form and is rejected. The amount
reading rejects mixed bases but never reads the common base, so a common `τ`
base is accepted there. The circle reading rejects every base other than `ε`.
A namespace given with `--namespace` is always nested under `NCanonical`. `tests/test_canonical_lean.py`
transpiles all 32 documented examples and requires Lean to accept them.

## Build a native executable

```sh
printf '%s\n' 'ε↑τ ≅ ε↑π ε↑π' 'ε↑π' > half.n
python3 n.py native half.n --interpretation amount -o half
./half π=1/2
```

The compiler written in N parses the confirmed notation and lowers expressions
to C. Use `--compiler /path/to/n-compiler` to use the built compiler directly.
The default invokes the same N implementation through the seed. Set
`CC` or pass `--cc` to choose the host C compiler. The resulting executable
runs without Bend, Lean, Python or the N source. On Apple Silicon the default
compiler produces an ARM64 Mach-O. A failed build leaves any existing output
at the requested path intact.

Provide a finite value for each required symbol as `symbol=value`. A fraction
such as `1/2`, a decimal, `e`, or `pi` is accepted. Use `2:x=3` for a binding
specific to scope 2. `--help` on the executable lists its inputs. At build time
`--bind` fixes a binding, `--scope` selects one scope, and domain flags such as
`--positive` constrain the inputs. Amount-mode bases used only as labels need no
value. Integer-domain checks use the exact binary64 safe-integer range.

The program prints JSON observations and comparison residuals. Real comparisons
use the difference of logarithms, amount comparisons use normalized turns,
and circular comparisons use the difference modulo a turn. Observations return
the real value, amount, or complex endpoint for the chosen interpretation.
Exit 0 means all comparisons match within an absolute residual tolerance of
`1e-12`, exit 1 means at least one fails that test, and exit 2 means invalid
input or a numerical range error. These are numerical checks of supplied
assignments. Use `solve` to look for assignments and `lean` to state exact
mathematical obligations.

The native compiler can also supply the ordinary IR to the Lean adapter.
For example, `python3 n.py lean half.n --compiler /tmp/n-compiler -o Half.lean`.
The bootstrap tests compare the N compiler's IR with the Bend path over the
published examples. See the [bootstrap guide](../program/README.md).

## Historical implementation

The original binary N3D kernel and generated Lean files remain historical
artifacts. Their byte-preserving commands are explicit:

```sh
bend src/bend/main.bend legacy-check FTN.n
bend src/bend/main.bend legacy-transpile FTN.n FTN.lean
src/bend/check.sh
```

`check.py` still checks that retained scientific proof model through the
legacy command. Its open scientific targets are not checks of the new syntax.
Older generated Lean headers may show the former `transpile` invocation;
use `legacy-transpile` when reproducing those historical outputs.
