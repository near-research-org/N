# Canonical N compiler and mathematics

The language is specified in [NOTATION.md](../NOTATION.md).
The acceptance corpus is [EXAMPLES.md](../EXAMPLES.md).

The default `inventions/n/bend/main.bend` frontend parses UTF-8 N text in Bend 2 and
emits a structured JSON representation. The Python driver invokes that
frontend and translates its output into ordinary mathematics using SymPy.
It has no replacement Python parser for N source.

## Install and run

The [root flake](../../../flake.nix) provides Bend and the Python mathematics dependencies. Run from the repository root:

```sh
nix develop
python3 inventions/n/bin/n.py --help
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
python3 inventions/n/bin/n.py compile example.n
python3 inventions/n/bin/n.py explain example.n --input x
python3 inventions/n/bin/n.py solve example.n --input x
```

`--input x` leaves `x` as an independent mathematical input. `--bind B=2`
supplies a conventional numerical base. Domain flags such as `--positive x`
are ordinary-mathematics metadata, not new N source operators. Input values
are parsed with a restricted numeric grammar, never evaluated as Python.

For package imports use the N driver. Bend parses the header and the
mathematical scope. The driver resolves package files, checks their pins,
and passes the resolved library to Bend. See
[package imports](../NOTATION.md#package-imports).

Direct Bend commands are also available for a scope body:

```sh
bend inventions/n/bend/main.bend check example.n
bend inventions/n/bend/main.bend transpile example.n example.json
```

`check` reports **syntax validity**. It does not assert that the equations
are true or consistent. Use `solve` for mathematical analysis. The Bend
runner can print its own typechecking diagnostics on standard output;
the explicit output file contains clean JSON.

## File grammar and scope

- Symbols can be single Unicode letters or word names in either the base
  or amount position. `ε` and `τ` are the reserved reference symbols.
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

## Word names and automatic imports

A word name starts with an ASCII letter and can continue with ASCII letters,
digits, or underscores. A word first introduced on the right is local to that
scope. A word first used on the left asks the compiler to find its definition.
Single-letter symbols use their ordinary scope rules. Separate scopes can
therefore use the same word with different meanings.

A comparison can supply a library definition when it introduces one word at
`ε` through one or more forward spins on the right. Its left may use `τ`
and other named amounts with forward or reverse spins. This can be one line
in a larger N file. Ordinary scopes can use the resulting amount in
comparisons, functions, calculus views, and proofs.

In [Quarters.n](../../../experiments/math/canonical/automatic-imports/Quarters.n), Bend
resolves `half` from [Halves.n](../../../experiments/math/canonical/automatic-imports/Halves.n).
Bend searches sibling `.n` files and follows dependencies. Missing names,
ambiguous names, and cycles give errors. The compiler includes each imported
comparison in the scope that uses it and records its source in the JSON IR.
`n.py lean` checks the imported equalities before writing the output.

```sh
python3 inventions/n/bin/n.py solve experiments/math/canonical/automatic-imports/Quarters.n
python3 inventions/n/bin/n.py lean experiments/math/canonical/automatic-imports/Quarters.n -o Quarters.lean
```

Keep `ε↑τ` compact and add spaces around the arrow for a word, as in
`ε ↑ half`. Separate adjacent terms with a space in a comparison that uses
word names.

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
python3 inventions/n/bin/n.py examples
python3 -m unittest discover -s tests -p 'test_canonical_*.py'
```

The acceptance command extracts all 35 native examples from the documentation,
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
bend inventions/n/bend/main.bend lean example.n Example.lean
bend inventions/n/bend/main.bend -- lean example.n Amount.lean --interpretation amount
```

Bend 2 reads N and emits Lean 4 with Mathlib directly from the parsed scopes.
Use `--` to pass interpretation and metadata flags through the Bend runner.
For example, `--input x --positive x` keeps `x` free and states its positivity.
The Python CLI can also launch the Bend emitter and check its output with Lean.

```sh
python3 inventions/n/bin/n.py lean example.n --input x --positive x --check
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
A namespace given with `--namespace` is always nested under `NCanonical`. `inventions/n/tests/test_canonical_lean.py`
transpiles all 35 documented examples and requires Lean to accept them.

### Prove a conjecture in N

Write the given comparisons first and the conjecture as the final comparison
in each scope whose final comparison is marked `≅?` in an ordinary `.n` file.
Legacy `*.conjecture.n` files select every scope. Use the real or amount
reading. The standard `lean` command transpiles through Bend and writes the
certificate after Lean checks it. Existing `*.proof.n` files are also accepted.

```sh
python3 inventions/n/bin/n.py lean experiments/math/canonical/certificates/Rectangle.conjecture.n -o Rectangle.lean
```

A conjecture introduces every named turn size as strictly positive. Forward
and reverse spins supply the sign. If a scope calls the unit turn `I`, introduce
it with `ε↑τ ≅ ε↑I`. A reverse unit turn is then `ε↓I`.

The generated `ScopeK.proves_lineN` theorem takes the previous comparisons
and any domain metadata as premises. Its conclusion is the final comparison,
with the source line number in the theorem name. A failed check preserves
an existing output file. Direct Bend emission is also available.

```sh
bend inventions/n/bend/main.bend lean Rectangle.conjecture.n Rectangle.lean
```

Bend searches backward from the final comparison. It can use a lemma from a
marked sibling `.n` scope when its conclusion matches the goal and its premises
match the scope's givens under the same variable substitution. Equality may be
used in either direction. The library currently uses self-contained scopes of
`ε` comparisons that Bend can prove by local rewrites and signed cancellation.
Lean checks the generated lemma and its application.

For native comparisons, `python3 inventions/n/bin/n.py search` also tries sharing labels in
the real reading. It uses rational linear combinations of the earlier
comparisons in a scope to witness equality of log bases or equality of
amounts. If substituting the witnessed representatives closes the goal,
Lean checks those equalities and the resulting rewrite. The original labels
remain in the theorem statement. The search report lists the applied
aliases, their supporting source lines, and the distinct signed turn counts
before and after substitution in each affected scope.

The [rectangle example](../../../experiments/math/canonical/proof-reuse) proves a path
identity in one file and uses it in one theorem application in a second file
with renamed variables and reordered givens. Removing one of the edge
comparisons leaves the claim unproved.

The [certificate sources](../../../experiments/math/canonical/certificates) use the
same N syntax as ordinary scopes. They carry the exact boundary algebra
for the rectangular integral, affine pullback, and Green circulation
examples, determinant multiplication for two general two-by-two matrices,
and the finite cancellation in the annular Möbius weight.
The calculus examples also run separate symbolic integral checks in the
acceptance suite. The certificate conclusions are the displayed N
comparisons.

### Bring a Lean statement into N

The importer reads elaborated Lean declaration types. Bend renders their
givens and conclusion as an N conjecture. It handles real equalities and
equality premises involving signed sums and products of exponential factors.
Sums and differences in an exponent become repeated forward and reverse spins.
For a variable base or turn size, an exact import requires the Lean
statement to already include its positivity premise. The command reports
the N reading. For the amount reading, the exporter has already erased the
common base, so the importer uses ε as the common base.

```sh
python3 inventions/n/bin/n.py from-lean MyNamespace.rectangle --source Rectangle.lean --goal -o Rectangle.n
```

### Import a Lean declaration body

`from-lean --source` checks the input module under its own imports before
inspecting its declarations. A file written against Lean core can use this
path. The following translations produce ordinary N source with no scope
companion.

- Closed positive real definitions that normalize to a rational become a named
  subdivision. For `def threeQuarters : ℝ := 3 / 4`, three reference turns on
  the left equal four copies of the new named amount on the right.
- Real functions built from arguments, natural numerals, addition, subtraction
  and negation become signed observations at the reference base.
  `Scope1.amountValue1` evaluates the accumulated amount on arbitrary real
  inputs. A canceled pair retains a function argument that its body ignores.
- Natural zero, successor, addition and definitions composed from them use
  the documented positive count for each index. `Scope1.countValue1` decodes
  the result when the minimum count is positive. For addition the two input
  counts include two reference units, so the source removes one to encode the
  sum. Importing Lean's generic `Nat.rec` yields the native successor comparison.
  Its `Scope1.recurse` view accepts an arbitrary indexed family, an initial value
  and a successor step. `Scope1.recurse_zero` and `Scope1.recurse_succ` state
  its computation rules.
- Explicit scalar applications of `Nat.rec` with a closed initial value and an
  additive step on the previous state and index import as a seed observation
  followed by the two step comparisons. The projections are `Scope1.recAmount`
  for real states and `Scope1.recCount` for positive-count states. Each view
  has base, step and invariant-induction theorems. Importing a concrete
  application requires native readings for its particular seed and step.
- A natural recurrence whose step multiplies two of the index, its successor,
  and the previous state uses the existing base-and-turn multiplication scope.
  The importer accepts explicit `Nat.rec` and definitions with checked zero
  and successor equations, including Mathlib's `Nat.factorial`. The factorial
  scope, as emitted by `from-lean Nat.factorial`, is

  ```n
  ε↑τ ε↑τ
  ε↑a ε↑τ ≅ ε↑b
  ε↑b ≅ B↑τ
  B↑r ε↓b ε↓r ε↑τ ε↑τ ≅ ε↑s
  ```

  The seed's two units encode the natural value one. The third line sets
  `log B = b`, so the first term of the last line has accumulated amount
  `r * b`. The complete line gives `s = (r - 1) * (b - 1) + 1`. Thus the
  decoded next state is the product of the decoded previous state and
  successor index. In the real-exponential reading, Lean checks
  `Scope1.recCountStep_of_scope`, which derives this decoded step from the
  actual scope equations. Reusing the previous state as both factors gives
  repeated squaring through the same construction.

- For equality between variables in one universally quantified carrier, the
  importer can read a proof built from its local equality hypotheses, reflexivity,
  symmetry and transitivity. Each intermediate application becomes a scope.
  The last scope retains the original givens. Bend follows equality paths in
  each scope and emits `ScopeK.proves_equality` for an arbitrary carrier.
  An unproved proposition also has a source-only statement in this fragment.
  A `.conjecture.n` must still pass the proof check.

These native paths use local single-letter function arguments and spell out
reference turns in source. The bounds on individual expansions prevent
unbounded output from a single Lean numeral. Other supported statements can
use the typed import described below.

When an equality has other types or terms, the importer can keep the typed
scope directly.

```sh
python3 inventions/n/bin/n.py from-lean List.reverse_reverse -o Reverse.n
python3 inventions/n/bin/n.py lean Reverse.n -o Reverse.lean
```

This writes `ε ↑ reverse_lhs ≅ ε ↑ rhs`. The two names refer to the typed
expressions in `Reverse.n.scope`. The companion records the binders, universe
parameters, named definitions, and arguments. For this example, the left
side applies `List.reverse` twice and the right side is the bound list.
Keep the source and companion together. Bend reconstructs the type through
the Lean backend. If the original declaration is available, Lean checks
the type against it and also emits `Scope1.proves_equality` using that
declaration. For locally defined statements whose names are absent, it emits
`Scope1.statement` and checks the named references used in the type.

To emit Lean from an existing pair directly with Bend, use
`bend inventions/n/bend/TypedMain.bend -- lean Reverse.n Reverse.lean`.

Typed scopes carry the source theorem's exact domains. Logical equivalence
uses two directions. Conjunctions and disjunctions whose leaves have an
existing comparison reading keep the order and grouping of those comparisons
in the scope companion. An existential conclusion opens a local typed
witness scope. The reader preserves its domain and translates the condition
under that binder, including nested given and witness scopes. For example,
`Function.Bijective f` unfolds to injectivity and surjectivity, which uses
one preimage witness per target. When the original proof is available, the
reconstructed existential has a kernel-checked `Scope1.proves_exists`.
The typed importer handles predicates that yield supported comparisons.
A Lean definition such
as `def Goal : Prop := ∀ xs : List Nat, (17 :: xs).reverse.reverse = 17 :: xs`
imports its statement. A regular `.n` file exports the statement. On a
`.conjecture.n` file the compiler also requires a checked proof. Bend searches
backward over the N library and sibling scopes, matches both sides using the
same substitution, and considers either orientation. Lean checks the selected
applications against the original types and hypotheses.

An imported strict comparison introduces a fresh positive turn on the right.
For example, Lean's `a < b` appears as `ε↑b ε↓a ≅ ε ↑ step1`. A weak comparison
projects to an equality scope and a forward-turn scope. The Lean output
proves the witness form and checks its translation back to the original
order relation.

For unequal real values, either the forward or the reverse gap is positive.
Negating a strict comparison gives the reversed weak comparison. Negating a
weak comparison gives the reversed strict comparison.

When `P` and `Q` are supported comparisons, `P ↔ Q` produces two N scopes.
Each keeps the shared givens. One adds `P` and concludes `Q`, and the other
adds `Q` and concludes `P`. Bend can select either direction from the catalog.
The Lean output combines their proofs into `Scope1.proves_iff`. For `P ∧ Q`,
both scopes start from the same givens, and `Scope1.proves_and` combines their
conclusions. Either conjunct can also serve as a catalog lemma. A disjunction
whose alternatives are a strict comparison and equality of the same endpoints
uses the existing weak-order scopes. Other disjunctions of supported
comparisons retain their alternatives, and using a disjunctive given requires
proving the goal in each case.

A product introduces a base at the first factor's value and turns that base
by the other factor. The result is a positive magnitude, so signed expressions
can compose or reverse product turns. Lean checks that this construction
realizes multiplication.

Positive numerals compose the unit turn, and doubling keeps even large
numerals concise. Lean's literal zero in the amount reading projects to
`ε↑τ ε↓τ` when it occupies a side of a comparison. A fixed natural power
of a positive size composes products
by repeated squaring. Division uses the existing reciprocal construction
when the denominator has a known sign and a strictly positive magnitude.
A denominator that could cancel requires a separate case.
The current Bend size decoder accepts numeral and exponent literals through
281474976710655, the largest immediate natural number in this runtime.

With `-o`, the importer writes a `.scope` companion for order, paired
conclusions and compound amounts. It preserves the roles of the scopes, witnesses,
and intermediate names. Keep the pair together when recompiling.

Build a reusable Mathlib catalog beside the N conjectures that should use it.

```sh
python3 inventions/n/bin/n.py lean-library -o .n-lean-catalog
python3 inventions/n/bin/n.py lean Cancel.conjecture.n --interpretation amount -o Cancel.lean
```

The library stores the serialized typed N scopes in a compressed SQLite
companion beside the arithmetic catalog. The build reports the number of
distinct Mathlib declarations stored with their original domains.
`from-lean` materializes an existing scope from this library when the output
directory contains it. Proof search reads these same stored scopes. For
arithmetic reuse the compiler
can specialize polymorphic lemmas to the reals and
instantiate real parameters with positive N sizes. For a conjecture with givens such as
`ε↑d ε↑i ≅ ε↑d ε↑j` and goal `ε↑i ≅ ε↑j`, Bend matches the imported
conclusion and finds its premise among the givens. Lean checks the emitted
application of the original Mathlib theorem. The catalog carries statements
and declaration names.

Bend matches equivalent unit products, including `1 / b` and `b⁻¹`. When
a direct match cannot discharge the premises, Bend works backward through
the catalog. It grounds additional names from the givens and searches for
comparisons among the sides in scope and their subexpressions. For example,
it can derive `a < c` from `a < b` and `b < c`, then use that intermediate
comparison to prove `c⁻¹ < a⁻¹` for positive amounts. Lean checks each
application in the generated proof.

### Resume backward search on an imported conjecture

`python3 inventions/n/bin/n.py search Goal.conjecture.n --seconds 60 -o Proof.lean` starts a
search from the final comparison of a typed N scope. Run the same command
again to resume its frontier. Use `--checkpoint PATH` to choose where it
lives. The search reads sibling N scopes and the directory's indexed
`.n-lean-catalog.typed.sqlite3`. If the typed scopes refer to a project outside
Mathlib, use `--project PATH`, supply the compiled modules with `--module NAME`,
and include their directory on `LEAN_PATH`.

Bend matches a scope's conclusion to the current goal and adds its missing
premises to the branch. It also uses local comparisons in either direction
and can rewrite an individual occurrence. Search alternates between extending
branches and reading additional pages of the catalog. Returning to the same
open comparisons and givens along a branch prunes that cycle.

An `unresolved` report gives the checkpoint and the number of pending branches.
Complete candidate derivations go to the Lean kernel for replay and an axiom
audit. Only an accepted derivation writes the output file. This is a search
over the imported typed fragment. Its syntactic matching makes no completeness
guarantee for Lean or for arbitrary N derivations. The ordinary `n.py lean`
command also tries this search when direct typed theorem reuse fails.

### Shorten a checked typed N proof

Use a marked typed N scope produced by `from-lean`. Give `search --shortest`
a JSON array of replay instructions or the JSON report from an earlier typed
search. Its script must replay in the selected rule set. Without an incumbent,
use `--max-steps N` to search lengths zero through N.

For example, save the following as `Chain.lean` and compile it with
`lake env lean -o Chain.olean Chain.lean`.

```lean
theorem Chain.target (a b c : Nat) (first : a = b) (second : b = c) : a = c :=
  first.trans second
```

```sh
python3 inventions/n/bin/n.py from-lean Chain.target --source Chain.lean --goal -o Chain.n
printf '%s\n' '["localRewrite:3","localRewrite:4","refl:"]' > Chain.steps.json
LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}" python3 inventions/n/bin/n.py search Chain.n \
  --module Chain --shortest --incumbent Chain.steps.json -o ChainProof.lean
```

The three-step script rewrites both equalities and finishes by reflexivity.
The shortest script rewrites with `first` and applies `second` in two steps.
The JSON report gives `optimality: "minimal"`, `step_count: 2`, and
`exhausted_through: 1`. The generated Lean file checks the exact script and
prints its axiom dependencies.

**Rules and cost.** Each instruction acts on the first open goal and costs one
step. The instructions are `refl:`, `apply:DECL`, `local:I`, `rewrite:DECL`,
`reverse:DECL`, `localRewrite:I`, and `localReverse:I`. Local indices start
at zero in Lean's local context, including data arguments. A rewrite without
an occurrence prefix uses Lean's all-occurrences rewrite. Set
`--occurrences N` to also try prefixes `1:` through `N:`. The default is zero
numbered selectors. Introductions, definitional equality, inferred
arguments and instance synthesis inside a step follow the same Lean replay
semantics as typed search and add no instructions to the count.

The fixed globals are `Iff.intro`, `And.intro`, `Exists.intro`, `Or.inl`,
and `Or.inr`, plus one declaration per `--rule NAME`. Supply required
compiled imports with `--module NAME` and `LEAN_PATH`. The N import header
also stays fixed. Sibling files and catalog discovery do not supply actions.
The target's recorded Lean declaration and any `--exclude NAME` are forbidden.
The checker rejects explicitly enabled rules and final proofs whose Lean
constant dependencies lead to a forbidden name, including through imported
proof bodies. If the N scope was imported from a separate statement
definition, name the original proof separately with `--exclude`. An
independently proved equivalent lemma can still be an enabled rule.

**Why the reported length is minimal.** At every reachable proof prefix, the
current Lean context is finite, and the fixed globals and occurrence
indices are finite. The checker tries every instruction available in that
state. Each successful replay step determines the next ordered collection
of goals, including unsolved arguments and premises. Each failed step
rejects only extensions of that exact prefix. A closed state has no next
instruction. Every sibling starts from the same saved Lean state, so
catalog matching, goal deduplication, and cycle pruning play no role in
the enumeration. At each length the checker visits every executable
prefix until it finds an accepted proof or exhausts the level. Leaves
must close all goals, pass the dependency and kernel checks, and use
only `propext`, `Classical.choice`, and `Quot.sound` as axioms. A found
script is replayed again before it is reported. If every length below a checked incumbent is
exhausted, the incumbent itself is minimal. Otherwise an interrupted run
reports an available checked proof as `best-known` and records the last
fully exhausted length. A run can report `unresolved` with no proof.

The guarantee concerns the specified typed replay instructions under the
fixed imports, globals, and occurrence limit. It does not extend to general
Lean tactics, the native algebra solver, arbitrary proof terms, or the
heuristic catalog search. Time starts when Lean replay launches. Resource
failures and timeouts do not certify an unfinished length. Search can grow
exponentially with length and starts fresh on each invocation.

### Choose a view in Lean

Save this comparison as `Addition.n`.

```text
ε↑a ε↑b ≅ ε↑c
```

```sh
bend inventions/n/bend/main.bend lean Addition.n Addition.lean
lake build NCanonical.ScopeViews
```

Each emitted scope structure has an `Assignment` tuple and a `Holds`
predicate on that tuple. The generated comment gives the coordinate order.
Use `ScopeK.view` to group given values, results, and any internal witnesses
into an assignment. Put `import NCanonical.ScopeViews` at the top of the
generated file to use the shared proof library. For example, append this
view of the addition relation.

```lean
open NCanonical

def sumView : (ℝ × ℝ) → ℝ → Prop :=
  Addition.Scope1.view (fun given result (_ : Unit) =>
    (given.1, given.2, result))

def firstAddendView : (ℝ × ℝ) → ℝ → Prop :=
  Addition.Scope1.view (fun given result (_ : Unit) =>
    (result, given.1, given.2))
```

`sumView` takes `(a, b)` and returns `c`. `firstAddendView` takes
`(b, c)` and returns `a`. Both use the same compiled scope. Use `Unit`
for a view with no internal witnesses. Run `lake env lean Addition.lean`
to check the file.

In `NCanonical.ScopeViews`, use `Determines` to prove the view has a
unique result and `output` to obtain it. `Limit`, `HasDerivative`,
`HasSecondDerivative`, `Integral`, and the ODE predicates take the view
directly. The library connects views with the chain rule
(`hasDerivative_comp`) and connects a slope view to accumulation
(`integral_of_hasSlope`) once their hypotheses have been proved.
The flags below still provide shortcuts for generating named statements.

### Choose a view in Lean

Save this comparison as `Addition.n`.

```text
ε↑a ε↑b ≅ ε↑c
```

```sh
bend inventions/n/bend/main.bend lean Addition.n Addition.lean
lake build NCanonical.ScopeViews
```

Each emitted scope structure has an `Assignment` tuple and a `Holds`
predicate on that tuple. The generated comment gives the coordinate order.
Use `ScopeK.view` to group given values, results, and any internal witnesses
into an assignment. Put `import NCanonical.ScopeViews` at the top of the
generated file to use the shared proof library. For example, append this
view of the addition relation.

```lean
open NCanonical

def sumView : (ℝ × ℝ) → ℝ → Prop :=
  Addition.Scope1.view (fun given result (_ : Unit) =>
    (given.1, given.2, result))

def firstAddendView : (ℝ × ℝ) → ℝ → Prop :=
  Addition.Scope1.view (fun given result (_ : Unit) =>
    (result, given.1, given.2))
```

`sumView` takes `(a, b)` and returns `c`. `firstAddendView` takes
`(b, c)` and returns `a`. Both use the same compiled scope. Use `Unit`
for a view with no internal witnesses. Run `lake env lean Addition.lean`
to check the file.

In `NCanonical.ScopeViews`, use `Determines` to prove the view has a
unique result and `output` to obtain it. `Limit`, `HasDerivative`,
`HasSecondDerivative`, `Integral`, and the ODE predicates take the view
directly. The library connects views with the chain rule
(`hasDerivative_comp`) and connects a slope view to accumulation
(`integral_of_hasSlope`) once their hypotheses have been proved.
The flags below still provide shortcuts for generating named statements.

### Give a scope a function output

Use `--input` for given symbols and `--then` for the returned symbols. For
division, save the following two comparisons as `Division.n`:

```text
ε↑b ≅ B↑τ
ε↑c ≅ B↑q
```

```sh
bend inventions/n/bend/main.bend -- lean Division.n Division.lean \
  --input b --input c --nonzero b --then q
```

In each scope containing a selected result, Bend emits:

- `ScopeK.Graph`, relating the given arguments to the selected result. Other
  symbols, such as `B` in the division scope, are existential witnesses.
- `ScopeK.Determines`, saying there is exactly one result with that graph.
- `ScopeK.output` and `ScopeK.output_spec`, obtaining the value and its graph
  proof after the caller proves `Determines` for the given inputs.

Repeat `--then` to select a tuple. The order of the flags is the order of the
tuple, and the uniqueness proof applies to the tuple as a whole. Each scope
uses the selected names it contains. Use `--scope` to select one scope in a
multi-scope file. An input and a result must be distinct, and a scope with a
result must contain a comparison.

The result is a named real scope symbol in each reading. In the circle
reading, for example, the result may be a real turn amount constrained by
complex endpoint equalities. Standalone expressions continue to have their
own value definitions.

The generated `output` uses Lean's choice operator. It represents a
mathematical function after the existence and uniqueness proof is supplied.
A theorem for division can supply that proof for every pair of inputs with
`b ≠ 0`.

### Shrink a given input

Given an amount `a` and a positive step `h`, save this scope as `Step.n`.
The right side introduces the amount `b`.

```text
ε↑a ε↑h ≅ ε↑b
```

```sh
bend inventions/n/bend/main.bend -- lean Step.n Step.lean \
  --interpretation amount --input a --input h --positive h --then b --shrink h
```

`--shrink h` selects the given input that varies, with other inputs fixed.
Bend emits `Scope1.Limit a target`, using Lean's right-hand neighborhood
filter `𝓝[>] (0 : ℝ)` for shrinking positive steps. To prove the
statement, exhibit a family that agrees with the uniquely determined
scope result for all sufficiently small positive steps, then prove that
the family tends to `target`. In this example the family is `h ↦ a + h`
and the target is `a`. Lean's zero marks the boundary of the filter.
No value of the scope at that boundary is needed.

The same option works with a tuple of results. Use at most one `--shrink`
input per invocation. Bend emits the limit statement and `limit_unique`
in each selected scope containing both the shrinking input and a
`--then` result. The theorem shows that two proved limits must agree.

### Differentiate with respect to a given input

Given `x`, save this scope as `Square.n`. The first line introduces
`A = exp x` in the real reading, and the second gives `s = x²`.

```text
ε↑x ≅ A↑τ
A↑x ≅ ε↑s
```

```sh
bend inventions/n/bend/main.bend -- lean Square.n Square.lean \
  --input x --then s --differentiate x
```

Bend emits `Scope1.HasDerivative x slope` and `Scope1.derivative_unique`.
To prove the statement, give a family that agrees with the uniquely
determined output throughout a neighborhood of `x` and prove
`HasDerivAt family slope x`. This is the two-sided limit of the
difference quotient. In this example the family is `fun y => y * y`
and the slope is `2 * x`.

The scope must determine its output at the evaluation point as well as
on both sides nearby. The other given inputs stay fixed. Repeated
`--then` flags produce a tuple of outputs and a slope tuple in the same
order.

### Differentiate several inputs together

Given `a` and `b`, the real reading of this scope gives `c = a * b`.
Save it as `Product.n`.

```text
ε↑a ≅ A↑τ
A↑b ≅ ε↑c
```

```sh
bend inventions/n/bend/main.bend -- lean Product.n Product.lean \
  --input a --input b --then c --differentiate a --differentiate b
```

The two flags select a joint derivative with input point `(a, b)`.
`Scope1.HasDerivative` takes a continuous linear map from the input
tuple to the output type and uses Lean's `HasFDerivAt`. The product's
map sends a displacement `(h, k)` to `b * h + a * k`.

Read the input tuple in `--differentiate` order and any output tuple
in `--then` order. Any remaining given inputs stay fixed and are
passed before the input point. The scope must determine a unique
output throughout a neighborhood of the input tuple.

The same command emits `Scope1.HasSecondDerivative`. Give it the
Jacobian as a function of the input point. The Jacobian must satisfy
`Scope1.HasDerivative` throughout a neighborhood of that point.
Lean then checks the Jacobian's own derivative as a continuous
bilinear map. For multiplication it sends displacements `(h, k)`
and `(u, v)` to `k * u + h * v`.

### Integrate a scope's output

Given a real input `x`, this scope gives the rate `s = 2 * x`. Save it
as `Rate.n`.

```text
ε↑x ε↑x ≅ ε↑s
```

```sh
bend inventions/n/bend/main.bend -- lean Rate.n Rate.lean \
  --interpretation amount --input x --then s --integrate x
```

Bend emits `Scope1.Integral start finish total` and
`Scope1.integral_unique`. To prove the statement, give a family that
agrees with the uniquely determined output at almost every point
between the endpoints. Prove that the family is interval-integrable
and that its signed integral equals `total`. The rate above gives
`finish^2 - start^2`, the change in the square.

An isolated missing value can be filled in without affecting the
integral. A nonintegrable rate cannot supply an integral witness.
When the endpoints coincide, the total is zero. Reversing them
negates the total.

Use one `--integrate` input per invocation. The other given inputs
stay fixed and are passed before the endpoints. For tuple outputs,
the total is a tuple in `--then` order.

### State a first-order ODE

Given a real state `y`, this scope makes the slope `s` equal to the
current state. Save it as `Growth.n`.

```text
ε↑y ≅ ε↑s
```

```sh
bend inventions/n/bend/main.bend -- lean Growth.n Growth.lean \
  --interpretation amount --input y --then s --ode-state y
```

Bend emits `Scope1.SolvesODE times trajectory` and
`Scope1.SolvesIVP times initialTime initialState trajectory`. At each
time in `times`, the scope must determine a unique slope at the
current state, and Lean's `HasDerivAt` must give that slope for
`trajectory`. The initial-value statement also checks that
`initialTime` is in `times` and `trajectory initialTime = initialState`.
For the example, the tests prove that `Real.exp` is the unique solution
on the real line with initial value `1` at time `0`.

Repeat `--ode-state` and `--then` for a system. Their flag orders pair
the state and slope coordinates. For example, position `y` and velocity
`v` satisfy the oscillator `y'' = -y` when the slope tuple is
`(v, -y)`.

```text
ε↑v ≅ ε↑p
ε↓y ≅ ε↑q
```

```sh
bend inventions/n/bend/main.bend -- lean Oscillator.n Oscillator.lean \
  --interpretation amount --input y --input v \
  --ode-state y --ode-state v --then p --then q
```

The trajectory and the initial state use the state tuple order. For a
time-dependent slope, mark a separate given input with `--ode-time`.
Other given inputs stay fixed and are passed before `times`. Existence
and uniqueness of trajectories are separate Lean proofs about the
equation and domain.

### Check an implicit ODE

In the real reading, the first comparison gives `R = exp s` and the
second then gives `s² = 1`.

```text
ε↑s ≅ R↑τ
R↑s ≅ ε↑τ
```

```sh
bend inventions/n/bend/main.bend -- lean UnitSlope.n UnitSlope.lean \
  --input s --ode-slope s
```

`--ode-slope` makes the trajectory supply the actual slope. For each
time, Lean checks `HasDerivAt` and the scope's consistency with that
slope. Here either slope `1` or `-1` satisfies the scope.
The implicit mode uses `--ode-slope` in place of `--then`.

Repeat `--ode-slope` to supply a derivative tuple. If the constraints
also use the state, give a matching ordered list of `--ode-state`
inputs. With just the slope inputs, the scope is independent of the
current state. The optional time input and other parameters work as
in the explicit form.

## Build a native executable

```sh
printf '%s\n' 'ε↑τ ≅ ε↑π ε↑π' 'ε↑π' > half.n
python3 inventions/n/bin/n.py native half.n --interpretation amount -o half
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
For example, `python3 inventions/n/bin/n.py lean half.n --compiler /tmp/n-compiler -o Half.lean`.
The bootstrap tests compare the N compiler's IR with the Bend path over the
published examples. See the [bootstrap guide](../../program/README.md).

### Give a scope a function output

Use `--input` for given symbols and `--then` for the returned symbols. For
division, save the following two comparisons as `Division.n`:

```text
ε↑b ≅ B↑τ
ε↑c ≅ B↑q
```

```sh
bend inventions/n/bend/main.bend -- lean Division.n Division.lean \
  --input b --input c --nonzero b --then q
```

In each scope containing a selected result, Bend emits:

- `ScopeK.Graph`, relating the given arguments to the selected result. Other
  symbols, such as `B` in the division scope, are existential witnesses.
- `ScopeK.Determines`, saying there is exactly one result with that graph.
- `ScopeK.output` and `ScopeK.output_spec`, obtaining the value and its graph
  proof after the caller proves `Determines` for the given inputs.

Repeat `--then` to select a tuple. The order of the flags is the order of the
tuple, and the uniqueness proof applies to the tuple as a whole. Each scope
uses the selected names it contains. Use `--scope` to select one scope in a
multi-scope file. An input and a result must be distinct, and a scope with a
result must contain a comparison.

The result is a named real scope symbol in each reading. In the circle
reading, for example, the result may be a real turn amount constrained by
complex endpoint equalities. Standalone expressions continue to have their
own value definitions.

The generated `output` uses Lean's choice operator. It represents a
mathematical function after the existence and uniqueness proof is supplied.
A theorem for division can supply that proof for every pair of inputs with
`b ≠ 0`.

### Integrate a scope's output

Given a real input `x`, this scope gives the rate `s = 2 * x`. Save it
as `Rate.n`.

```text
ε↑x ε↑x ≅ ε↑s
```

```sh
bend inventions/n/bend/main.bend -- lean Rate.n Rate.lean \
  --interpretation amount --input x --then s --integrate x
```

Bend emits `Scope1.Integral start finish total` and
`Scope1.integral_unique`. To prove the statement, give a family that
agrees with the uniquely determined output at almost every point
between the endpoints. Prove that the family is interval-integrable
and that its signed integral equals `total`. The rate above gives
`finish^2 - start^2`, the change in the square.

An isolated missing value can be filled in without affecting the
integral. A nonintegrable rate cannot supply an integral witness.
When the endpoints coincide, the total is zero. Reversing them
negates the total.

Use one `--integrate` input per invocation. The other given inputs
stay fixed and are passed before the endpoints. For tuple outputs,
the total is a tuple in `--then` order.

### State a first-order ODE

Given a real state `y`, this scope makes the slope `s` equal to the
current state. Save it as `Growth.n`.

```text
ε↑y ≅ ε↑s
```

```sh
bend inventions/n/bend/main.bend -- lean Growth.n Growth.lean \
  --interpretation amount --input y --then s --ode-state y
```

Bend emits `Scope1.SolvesODE times trajectory` and
`Scope1.SolvesIVP times initialTime initialState trajectory`. At each
time in `times`, the scope must determine a unique slope at the
current state, and Lean's `HasDerivAt` must give that slope for
`trajectory`. The initial-value statement also checks that
`initialTime` is in `times` and `trajectory initialTime = initialState`.
For the example, the tests prove that `Real.exp` is the unique solution
on the real line with initial value `1` at time `0`.

Repeat `--ode-state` and `--then` for a system. Their flag orders pair
the state and slope coordinates. For example, position `y` and velocity
`v` satisfy the oscillator `y'' = -y` when the slope tuple is
`(v, -y)`.

```text
ε↑v ≅ ε↑p
ε↓y ≅ ε↑q
```

```sh
bend inventions/n/bend/main.bend -- lean Oscillator.n Oscillator.lean \
  --interpretation amount --input y --input v \
  --ode-state y --ode-state v --then p --then q
```

The trajectory and the initial state use the state tuple order. For a
time-dependent slope, mark a separate given input with `--ode-time`.
Other given inputs stay fixed and are passed before `times`. Existence
and uniqueness of trajectories are separate Lean proofs about the
equation and domain.

### Check an implicit ODE

In the real reading, the first comparison gives `R = exp s` and the
second then gives `s² = 1`.

```text
ε↑s ≅ R↑τ
R↑s ≅ ε↑τ
```

```sh
bend inventions/n/bend/main.bend -- lean UnitSlope.n UnitSlope.lean \
  --input s --ode-slope s
```

`--ode-slope` makes the trajectory supply the actual slope. For each
time, Lean checks `HasDerivAt` and the scope's consistency with that
slope. Here either slope `1` or `-1` satisfies the scope.
The implicit mode uses `--ode-slope` in place of `--then`.

Repeat `--ode-slope` to supply a derivative tuple. If the constraints
also use the state, give a matching ordered list of `--ode-state`
inputs. With just the slope inputs, the scope is independent of the
current state. The optional time input and other parameters work as
in the explicit form.

## Build a native executable

```sh
printf '%s\n' 'ε↑τ ≅ ε↑π ε↑π' 'ε↑π' > half.n
python3 inventions/n/bin/n.py native half.n --interpretation amount -o half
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
For example, `python3 inventions/n/bin/n.py lean half.n --compiler /tmp/n-compiler -o Half.lean`.
The bootstrap tests compare the N compiler's IR with the Bend path over the
published examples. See the [bootstrap guide](../../program/README.md).

## Historical implementation

The original binary N3D kernel and generated Lean files remain historical
artifacts. Their byte-preserving commands are explicit:

```sh
bend inventions/n/bend/main.bend legacy-check FTN.n
bend inventions/n/bend/main.bend legacy-transpile FTN.n FTN.lean
inventions/n/bend/check.sh
```

`check.py` still checks that retained scientific proof model through the
legacy command. Its open scientific targets are not checks of the new syntax.
Older generated Lean headers may show the former `transpile` invocation;
use `legacy-transpile` when reproducing those historical outputs.

### Minimize a shared native equality proof

```sh
python3 inventions/n/bin/n.py compress inventions/n/tests/fixtures/shared-equality.n -o Shared.lean
lean Shared.lean
```

Write one marked comparison (`≅?`) at the end of each scope, with the same
givens in every scope. This fragment supports equalities between single
forward ε turns with named amounts. All scopes use one package import context.
Imported typed statements and linked amount definitions are outside the
fragment.

The finite rule language has one vertex for each named amount in the input.
A given equality, reflexivity and reversing an equality are free. A
transitivity step joins two known equalities on a common vertex and costs
one. A derived equality remains available to every target. The search tries
sets of auxiliary equalities by increasing cardinality, closing each set
together with the requested targets. Every proof can use one derivation per
distinct equality, so failure of all smaller sets proves the cost lower
bound. The first success is replayed by Lean as a single axiom-free theorem
over an arbitrary carrier.

The example costs five transitivity steps. Each target separately costs two,
and the union of any combination of their shortest proofs costs six. The CLI
returns `optimal` after replay, `unreachable` when the finite closure excludes
a target, or `unresolved` when the time budget expires. Only `optimal` can
write a certificate. The auxiliary-set search is exponential in general.

### Overlapping installed vocabularies

The Bend package linker discovers closed named amount definitions and typed
value exports from the standard library and `N_PATH`. Installed declarations
are organized as `Module/Submodule/label.n`. In a scope, a named amount first
used on the left requests an installed or sibling definition. A label
introduced on the right remains local. Typed value comparisons read the
stored type and expression from the two matching exports.

Use `Module.Submodule.label` to address an installed declaration directly,
or use the existing `from Module.Submodule import label` header to select its
unqualified spelling. The linker selects a unique export automatically.
If installed copies have the same source and companion metadata, it chooses
one in qualified-name order. Conflicting definitions require a selection.

The Lean certificate records the selected dependencies and their SHA-256
revisions. Saving imports records those revisions for subsequent replay.
Statement candidates still require checked proof or replay. Merely placing a
conjecture in an installed module gives it no authority as a premise.

### Import a Lean record

```sh
inventions/n/bin/n from-lean WeierstrassCurve -o Curve.n
inventions/n/bin/n compile Curve.n
inventions/n/bin/n lean Curve.n --check -o Curve.lean
```

The N source groups the record, its parameters, constructor, field types,
and recovery comparisons in one scope. The companion `Curve.n.scope` stores
the full Lean declaration names, universes, binder kinds, and types.
`n compile` includes this signature under `structure`. Mathlib’s fields
`a₁`, `a₂`, `a₃`, `a₄`, and `a₆` appear as `a1`, `a2`, `a3`, `a4`, and
`a6` in N.

The generated Lean scope provides `Carrier`, `construct`, `ParameterTypes`,
`FieldTypes`, and the original projections under `Fields`. Lean checks a
`recovers` theorem for each field and a `rebuilds` theorem for reconstruction
from the projections. The default Lean namespace uses the record label,
such as `NCanonical.WeierstrassCurve.Scope1`. Use `--namespace` when joining
records with the same final name. Importing a recognized constructor or
projection name opens the same record scope.

Supported structures have one constructor, direct fields, and a data type
as their carrier. Field types may reference record parameters. Inherited
fields, fields that depend on other fields, and proposition-valued
structures are outside the supported fragment. For a caller-defined record,
make the compiled defining module available on `LEAN_PATH` when replaying
the generated file.

### Typed comparisons

The typed Lean importer preserves equality, inequality, and the standard
`<`, `≤`, `>`, and `≥` relations on their original carriers. Order scopes keep
the universe, selected relation instance, and operand order in the companion
`.scope` file. The N source uses comparison labels such as
`Greater_lhs_rhs` and the existing `≅` notation. Lean emits the checking theorem
as `Scope1.proves_order`.

A negated comparison opens a hypothetical comparison and ends at `False`.
For instance, `Nat.succ_ne_zero` imports as
`∀ n : Nat, n.succ = 0 → False`. The generated
`Scope1.proves_contradiction` has that full type. Lean checks the proof at the
reconstructed type, using the original hypotheses and relation instances.
