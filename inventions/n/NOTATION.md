# N: canonical kernel and working syntax

**Canonical singular specification (merged with the former `KERNEL.md`).**
Pedro selected the newer notation on 2026-11-16 and stated the kernel
orientation on 2026-11-17. This single document specifies both the N kernel
and its canonical working syntax; there is no separate `KERNEL.md`.

**Latest update:** scopes can constrain both amounts and bases. Start with
`τ` as a reference whole and introduce subdivisions through repeated terms.
For example, `π` can be defined by two equal amounts composing to `τ`.
Write repetitions explicitly; do not insert numeric multipliers. Open proof
goals live directly inside ordinary `.n` files using `≅?`; companion
`.scope` files, `.conjecture.n` files, and Lean-bytecode SQLite sidecars
are forbidden. These changes do not restore the historical time-based model.

See [the worked examples](EXAMPLES.md) for arithmetic, base conversion,
derivatives, integrals, multivariable calculus, and differential equations.

## The N kernel

### What the kernel is

The kernel is the content of N itself, prior to any written form: the idea,
not an inscription of it. Every artifact in this repository is a
serialization of the kernel, never the kernel: the canonical glyph notation
in a `.n` file, the JSON representation the frontend emits, an abstract
syntax tree in memory, a page of worked examples. The distinction is the
ordinary one between a thing and its encodings: the encodings can be opened,
diffed, and checked; the kernel is what all faithful encodings share.

The kernel has to be written to be worked with, and no writing of it is
privileged. There is no paradox in that pair. The kernel is defined by what
is invariant across its serializations: it is exactly what every faithful
translation between them preserves. A physical system executing a compiled
scope is one more serialization (matter instead of symbols) with no greater
claim to being the thing itself.

### Orientation

The conventional compiler picture puts source text at the top and a machine
at the bottom, with "lowering" in between. That orientation is rejected here.

- **N sits at the bottom.** It is the fundamental layer.
- **A core representation is a step up from N**: the kernel's statements
  carried as data, with names and scopes explicit. The JSON representation
  documented in the [compiler guide](canonical/README.md) is the
  current one.
- **Surfaces and realizations sit above that.** The written notation in this
  specification is a surface, a presentation for people. An instruction set
  such as ARM64 is a realization: an implementation of the kernel's semantics
  inside a particular, contingent machine. Compiling N for a chip does not
  translate N down to the real thing; it exhibits one more thing the kernel
  can be faithfully written in.

### Faithfulness and sidecar prohibition

A serialization or realization is admitted by executable agreement with the
existing ones, never by decree:

- **Round trips.** Printing a parsed scope and re-parsing it yields the same
  structure. Translations between serializations commute. Lossy Lean ↔ N
  translation drops Lean-specific details (names, formatting, original proof)
  while preserving the genuine mathematical claim inside `.n` alone.
- **No hidden sidecars.** `.scope` files, `.conjecture.n` files,
  `.typed.sqlite3` Lean `Expr` bytecode blobs, and placeholder `.n` stubs
  (such as `ε ↑ lhs ≅ ε ↑ rhs` paired with serialized Lean internals) are
  forbidden. If a Lean statement cannot be genuinely expressed in canonical
  `.n`, the importer must reject and report it honestly.
- **Independent agreement.** Two implementations of the same reading, built
  separately, produce the same structures and the same verdicts on a shared
  corpus. Disagreement is a finding about the specification and is reported,
  not patched around.
- **Semantic agreement.** A realization is graded against the explicitly
  declared mathematical interpretations in this specification: its verdicts
  must match the declared ordinary-math reading, not resemble any particular
  translation scheme.

### The machine-free rule

No machine concept appears in the kernel or in any core representation: no
register, word width, endianness, or instruction. Realizations consume the
core; the core never references a realization. A target detail that leaks
upward into a core representation is a defect, whatever convenience it buys.

### What remains open in the kernel

Two constructions the kernel does not yet have, recorded as gaps:

- **A general repetition former.** The canonical syntax writes repeated
  terms out and admits no counts; stating a fact about an arbitrary number
  of repetitions is therefore not yet expressible.
- **Quotation.** A way for kernel statements to occur as values, so that N
  can state facts about N. A core representation is the natural home of
  quotation, and no particular encoding is required: whatever encoding is
  chosen, results must not depend on the choice.

These two gate any self-description of N in N. The kernel does not need the
canonical encoding of itself, only a faithful one.

## Scope and precedence

- Start new language examples and syntax work from this document. Earlier
  code, assistant explanations, and historical checkpoints do not override it.
- The time-based N3D / 3D + Time version is set aside. Mandatory causal ticks,
  time-indexed runs, and the old evolution rules are not part of this working
  specification. A parameter in a mathematical example does not introduce
  an intrinsic time or motion law into the language.
- Preserve earlier work as history. The complete previous notation document
  and one-page guide are in [NOTATION-HISTORY.md](NOTATION-HISTORY.md).
  Their instructions to continue older research tasks are historical too.
- Extend this specification with the statements and meanings Pedro and his
  collaborator confirm. Do not fill an unresolved syntax or interpretation
  gap with a new operator or an assumed model.

## Symbols and presentation

- Use **`≅`** for the written isomorphism relation. Pedro explicitly rejected
  the assistant's substitution of script `𝒩` for this sign. Ordinary math
  underneath a statement can use its usual `=`.
- In chat, typeset forward turns as superscripts and reverse turns as subscripts.
  For an open conjecture, place the question mark directly after the relation:
  **`≅?`**. Mark the goal only. Its givens and a proved conclusion display **`≅`**.
  Write `≅?` on the goal in an ordinary `.n` source file.
  Generate the copyable chat text from the file with `python3 n.py chat FILE.n`.
  The renderer preserves import order and scope breaks. If an amount has no
  exact Unicode script spelling, it keeps the whole amount in `^{…}` or `_{…}`.
- Retain **`ε`**, **`↑`** (forward), and **`↓`** (reverse). A scoped symbol
  such as `A` may occupy the base position; bases are not restricted to `ε`
  or to a predeclared list of primes.
- Use **`τ` for the reference whole**. In angular examples it is one full
  turn, measuring `2π` radians. The radian conversion belongs in ordinary
  mathematics. Arithmetic can express amounts in units of this whole, so
  its normalized coordinate is `1`; that does not mean one radian.
  `τ` introduces no causal tick or evolution rule.
- **Omit the explicit zero-turn term** from the new native statements.
  Do not reinstate `ε↑(0·τ)` or an explicit zero-radian replacement as a
  required identity token. This removes a written term, not the neutral
  effect of cancellation or the number zero from ordinary mathematics.
- **No numeric repetition shorthand.** Do not write a numeric multiplier
  such as `2·τ`, `3·τ`, `2t`, or `3·t` inside an N expression, or compress
  repeated terms with a count or ellipsis. Write every repeated spin term
  explicitly. Numerals remain available in the ordinary-math translation.
- **Do not insert coefficient arithmetic into the language.** In
  particular, `(a+b)` and products of variable coefficients remain excluded.
  The parameterized spelling `ε↑(t·τ)` retains the existing single amount
  parameter; it does not license numeric or algebraic shorthand in that slot.
- **There is no native derivative, partial-derivative, integral, or ODE
  operator.** Do not add `∂`, `d/dt`, `∫`, or a new wrapper to the user's
  statement. Calculus notation belongs in its ordinary-math translation.
- Present **the user's statement or expression first, with the corresponding
  ordinary math directly underneath**. Use actual examples. SymPy code,
  a table, or a prose description is not a substitute for this presentation.

## Scoped symbols and relational definitions

A displayed group of statements shares one scope. Every occurrence of a
symbol within that group has the same assignment. A separate example starts
a separate scope unless it explicitly continues an earlier one. In a source
file, consecutive nonblank lines share a scope; blank lines separate scopes.
No bracket or additional scope token is required. The
[compiler guide](canonical/README.md) specifies whitespace and symbol
encoding. The current source grammar keeps one `≅` per comparison and also
accepts standalone expressions for observations.

Symbols may name amounts or bases. A symbol can remain a free parameter,
become determined by the statements, or have several possible assignments.
A new relation does not automatically select a unique value. Renaming a
bound symbol consistently changes no mathematical content.

When a comparison introduces an amount, write the reference amount or the
composition of known amounts on the left, and introduce the new symbol on
the right. Introduce a half-turn in an **amount-comparison scope**:

```text
ε↑τ ≅ ε↑π ε↑π
```

\[
\tau=\pi+\pi,\qquad \pi=\frac{\tau}{2}.
\]

The native symbol acquires its half-turn meaning through that relation.
When `τ` is assigned the usual full-turn radian measure, this half-turn has
the usual radian measure `π`. Further subdivisions work in the same way:

```text
ε↑π ≅ ε↑q ε↑q
```

\[
\pi=q+q,\qquad q=\frac{\tau}{4}.
\]

The same construction can be stated at an unspecified base, comparing
amounts at that common base:

```text
A↑τ ≅ A↑h A↑h
```

\[
\tau=h+h,\qquad h=\frac{\tau}{2}.
\]

This fixes `h` relative to `τ`; it does not determine `A`. Statements relating
different bases must supply the relevant conversion. Merely naming `A`
does not select a prime, a frequency, or an old implementation normalization.

## Named amounts across files

Word names can appear as bases or amounts. A word first introduced on the
right is local to the scope. When a word first appears on the left, Bend
looks for its definition in sibling `.n` files. Single-letter symbols keep
their ordinary scope rules.

To define an amount for other files, start with a comparison at `ε`. The
left side gives the amount to subdivide and the right side introduces one
word through equal forward spins. The left can combine `τ` and other
defined words, including reverse spins.

**Halves.n**

```n
ε↑τ ≅ ε ↑ half ε ↑ half
```

**Quarters.n**

```n
ε ↑ half ≅ ε ↑ quarter ε ↑ quarter
```

\[
\tau=\mathrm{half}+\mathrm{half},\qquad
\mathrm{half}=\mathrm{quarter}+\mathrm{quarter}.
\]

The occurrence of `half` on the left in `Quarters.n` resolves to the
definition in `Halves.n`. Bend follows the dependencies of that definition
and adds them to the scope that uses `half`. Library definitions can appear
inside larger scopes. If several files define the requested word, the
reference is ambiguous.

## Composing proofs of scopes

At the proof level, the left side supplies the given names and facts. The
right side is the claim to establish. Once a scope has a witness, later
steps can use both the witness and the facts proved about it. Lean's
[scope-composition theorem](../../experiments/math/canonical/ScopeComposition.lean) keeps those
facts when the next witness depends on the first.

A closed division scope shows the order of construction.

```text
ε↑τ ε↑τ ε↑τ ≅ ε↑b
ε↑b ε↑b ≅ ε↑c
ε↑b ≅ B↑τ
ε↑c ≅ B↑q
```

The first two comparisons give `b = 3` and `c = 6`. In the division step,
`b ≠ 0` is a premise proved from the first comparison. The last two
comparisons can then be satisfied together by choosing `B = exp b` and
`q = c/b`. The Lean test uses the generated N comparisons and proves that
the whole scope has a witness and that every such witness has `q = 2`.

A proof step can establish several comparisons together. In the
[square-root example](EXAMPLES.md#12-taking-a-square-root), choose the base
and the nonnegative root together, then carry both proved comparisons
forward. The left-to-right introduction order identifies the names
available to a step. The proof may need a joint choice to satisfy all of
the comparisons involving newly introduced names.

Bend emits each scope as simultaneous constraints. Lean proofs use the
composition theorem to distinguish premises from conclusions and to
carry the established facts forward.

### Selecting a function's output

A scope determines a function when every allowed choice of the given inputs
has exactly one value for the selected output. Several internal witnesses
can give that same output. For example, given a positive `x`, this scope
splits it and recombines the pieces:

```text
ε↑x ≅ ε↑u ε↑v
ε↑u ε↑v ≅ ε↑y
```

The positive pieces `u` and `v` can vary while the returned amount `y` is
always `x`. Use `--input x --then y --positive u --positive v` in the
[Lean transpiler](canonical/README.md#give-a-scope-a-function-output)
to state its graph and the exact uniqueness obligation. For each allowed
input, a proof of that obligation gives the Lean function value.

A compiled scope also exposes its assignment relation before any input
or output role is selected. In Lean, `ScopeK.view` groups an assignment
into givens, results, and internal witnesses. The same scope can support
several such views. The
[scope view library](canonical/README.md#choose-a-view-in-lean)
works with each view once the chosen result is proved unique as required
by the operation.

### Shrinking a given input

Given an amount `a` and a positive step `h`, introduce `b` on the right:

```text
ε↑a ε↑h ≅ ε↑b
```

The accumulated amounts satisfy \(b=a+h\). Hold \(a\) fixed and let the
positive step shrink. The output tends to \(a\). The
[Lean transpiler](canonical/README.md#shrink-a-given-input)
selects this approach with `--shrink h`. The scope must determine exactly
one output for every sufficiently small positive step. The same
filter expresses both that requirement and the convergence of the output.

### Differentiating a scope function

Given `x`, introduce the base `A` and the amount `s`:

```text
ε↑x ≅ A↑τ
A↑x ≅ ε↑s
```

In the real reading, \(\log A=x\) and \(s=x\log A=x^2\). The two-sided
difference quotient tends to \(2x\). Select the given input with
`--differentiate x` in the
[Lean transpiler](canonical/README.md#differentiate-with-respect-to-a-given-input).
The derivative fixes all other given inputs and requires a unique output
at the chosen point and throughout a neighborhood of it.

### Accumulating a scope's output

Given `x`, introduce a rate `s`:

```text
ε↑x ε↑x ≅ ε↑s
```

Read the accumulated amount as \(s=2x\). When \(x\) varies from \(a\)
to \(b\), the signed accumulation is \(b^2-a^2\). This is the
change in the square, whose derivative is the rate above.
Select the varying input with `--integrate x` in the
[Lean transpiler](canonical/README.md#integrate-a-scopes-output).
The output must be uniquely determined almost everywhere between the
endpoints and integrable there.

### Relating a state to its slope

Given a real state `y`, introduce a slope `s`:

```text
ε↑y ≅ ε↑s
```

This scope gives \(s=y\). For an ODE, use the current value of a
trajectory \(y(t)\) as the given state and require its derivative
at \(t\) to equal the scope's output. Here that gives \(y'=y\).
With initial value \(y(0)=1\), the unique real-line solution is
\(y(t)=e^t\). The
[Lean transpiler](canonical/README.md#state-a-first-order-ode)
selects the state with `--ode-state y`.

Systems pair ordered state and slope tuples. A scope can also check
the derivative itself. Given a slope `s`, the comparisons

```text
ε↑s ≅ R↑τ
R↑s ≅ ε↑τ
```

give \(R=\exp s\) and \(R^s=\exp 1\) in the real reading. With
`--ode-slope s`, the transpiler checks that the trajectory's actual
derivative satisfies \(s^2=1\) at each time in the domain. The
introduced base `R` remains an existential witness.

## Contradictions and the meaning of comparison

A scope is inconsistent when no assignment in its stated domain satisfies
all its statements. For example, at a common base with accumulated amounts
and a nonzero reference whole:

```text
A↑τ ≅ A↑h A↑h
A↑τ ≅ A↑h A↑h A↑h
```

\[
\tau=h+h=h+h+h
\quad\Longrightarrow\quad h=0,\ \tau=0.
\]

That contradicts the nonzero reference whole. It is an explicit example of
inconsistency, not a claim that detecting every inconsistency is automatic.

**Keep the compared quantity consistent within a scope.** Equality of
accumulated amounts retains whole turns; equality of final circular
positions forgets whole turns. Subdivision definitions use the former.
The full-turn example below uses the latter. Do not combine their meanings
silently or infer equal amounts from equal endpoints.

## Full-turn isomorphism

The corrected example compares one forward full turn with one reverse full
turn. Pedro rejected replacing it with two reordered cancelling pairs.

```text
ε↑τ ≅ ε↓τ
```

\[
\tau=2\pi,\qquad e^{i\tau}=e^{-i\tau}=1.
\]

Here the comparison is of **final circular position**. It retains the
opposite arrows and needs no explicit zero-turn expression. Equal final
positions do not assert identical paths, signed angular distances, or
growth values. In particular, do not generalize this to opposite arrows
at every real turn amount: at one quarter-turn their positions are `i`
and `-i`. Predicates named `Isomorphism` in the retained proof model do
not by themselves define the meaning of the new written relation.

## Parameterized expressions

Here `t` is an ordinary mathematical parameter. These expressions do not
require causal ticks, a time-indexed run, or an evolution equation.

```text
ε↑(t·τ)
```

\[
z(t)=e^{i\tau t}.
\]

```text
ε↓(t·τ)
```

\[
w(t)=e^{-i\tau t}.
\]

## Repetition without numeric shorthand

```text
ε↑τ ε↑τ ε↑τ
```

\[
\text{Written angle: }\tau+\tau+\tau=3\tau=6\pi.
\]

```text
ε↑(t·τ) ε↑(t·τ)
```

\[
e^{i\tau t}e^{i\tau t}=e^{2i\tau t}.
\]

The numeric compression appears only in the ordinary mathematics. Native
examples retain both copies of the parameterized term. The same rule applies
to reverse terms and to both sides of a statement. These examples do not
identify the retained written angle with the final circular position.

## Keep the mathematical reading explicit

The circular examples above use **`e^(iθ)`**, not the earlier real growth
reading **`e^t`**. Their ODEs are different. Replacing the unit label alone
does not turn a real exponential into a complex circular position; the
example must say which quantity its ordinary math describes.

The [worked examples](EXAMPLES.md) also state a **positive-real exponential
interpretation**: with amounts normalized by the reference whole, `ε`
represents the ordinary base `e`, `A↑x` represents `A^x` for `A > 0`, a
reverse term represents the reciprocal, and juxtaposition represents a
product. Its logarithm gives the corresponding normalized accumulated
amount. This is the declared ordinary-math interpretation for those
examples, not an identification of a real exponential with a circular
endpoint or a derivation from the historical kernel.

In that interpretation, changing a conventional numerical base to `ε`
introduces its logarithm. Ordinary base `2` gives `2^x = e^(x ln 2)`, not
`e^(2x)`. Base `1` is degenerate: equality of its powers cannot determine
their exponents. Do not cancel exponents at such a base.

No general angular conversion for arbitrary bases is supplied merely by
allowing base variables. The earlier growth and base-conversion discussions
remain in the archive; their old normalizations are not implicitly restored.

For calculus examples, the ordinary mathematics specifies which symbols
vary, which are held constant, and the differentiability/domain conditions.
A base constrained by a varying amount can vary too. Each input value has
one consistent assignment of the whole scope; a constant of integration is
constant with respect to the stated integration variable. None of these
examples adds a native differentiation or integration operator, or asserts
that every mathematical function or PDE has already been encoded.

## Prime starting bases and derived bases

In the real reading, primes are the starting numerical bases, and `ε` is
the reference. The same expression `ε↑τ` has accumulated amount 1 and grown
value `e`. For a prime starting base `P`, its whole turn has the prime
as its grown value and the logarithm of that prime as its amount in
`ε` units.

A scope may introduce a derived positive base and reuse it in base position.
It may also take an already constructed base as a given input. Products and
reciprocals of prime values give every positive rational by prime
factorization. A convergent family of these constructions can supply a new
positive base. For instance, given the prime `P` with grown value 2, the
comparison

```text
P↑τ ≅ R↑τ R↑τ
```

requires a positive derived base `R` with `R² = 2`. The [Lean example](../../experiments/math/canonical/PrimeRoot.lean)
checks the scope using a limit of positive rational approximations built
from integer square roots. The exact comparison holds at the limit.
Check the example with `lake env lean experiments/math/canonical/PrimeRoot.lean`.

### Primitive symbols and induction

The proposal is that the primitive numerical symbols of N are primes and the
unit. The unit has two roles in the notation. `ε` is the reference base and `τ`
is one reference turn. Thus `ε↑τ` has normalized amount 1 and real grown value
`e`. A name introduced by an isomorphism can stand for a compound construction,
as `R` does in the square-root scope above.

Isomorphism is the proposed single induction rule of N. The Lean bridge should
express each induction principle through that rule. The translation has to
preserve the starting cases, the facts available by induction at each
constructor step, and the computation rules when Lean uses the recursor to
compute a value. [Lean's inductive types](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/)

Natural-number induction is a first test. Represent Lean's index `n` by the
positive count \(n+1\), so the starting case uses the unit `τ`. Given the
count `a`, one more unit introduces the next count `b`.

```text
ε↑a ε↑τ ≅ ε↑b
```

\[
b=a+1.
\]

This comparison supplies the successor step. The remaining proof is to show
that every count in the represented domain comes from the unit by finitely
many such steps, and to derive the induction rule from that construction in
N. That is the first test of the proposed translation of `Nat.rec`.

### Reusing the successor scope

On the natural-count reading, the successor comparison supplies a reusable
step. Its generated recursor takes the initial result and a function that
carries a result at one index to a result at the next. The result type may
depend on the index. Lean checks the base and successor equations against
its natural-number type. This uses the finite natural-count reading described
above.

A concrete scalar step can share a scope with its initial observation. This
file starts the amount at one and doubles it on each successor.

```n
ε↑τ
ε↑a ε↑τ ≅ ε↑b
ε↑r ε↑r ≅ ε↑s
```

At Lean indices zero, one, and two the amounts are one, two, and four.
The first line supplies the initial result directly. In the two comparisons,
`a` and `r` are the givens of the step, and `b` and `s` are its freshly
introduced results.

In a plain construction, minting a disposable local amount from one
reference turn and using it in place of `τ` is a compiler error. The same
check catches identical closed constructions that mint a second disposable
name. A comparison constraining an existing given, selecting an output, or
exporting a named definition has its own mathematical role.

## Building rational turn amounts

Equal subdivision and finite composition of the whole turn construct rational
fractions of `τ`. Forward and reverse composition give the corresponding
signed amounts. In this scope the first comparison introduces one third of a
turn, the second introduces two thirds, and the third uses that amount at the
given prime base `P`.

```text
ε↑τ ≅ ε↑a ε↑a ε↑a
ε↑a ε↑a ≅ ε↑b
P↑b ≅ R↑τ
```

In normalized amounts, `a = 1/3` and `b = 2/3`, so the real reading gives
`R = P^(2/3)`. Measured in radians, `b` is `4π/3`. The rational coordinate
uses whole turns as the unit.

These finite constructions furnish the rational starting amounts. The real
reading still allows a scope to specify a real amount through an exact
comparison. For example, given prime values `P = 2` and `Q = 3`,
`P↑x ≅ Q↑τ` specifies the amount `log₂ 3`, which [has no rational witness
in Lean](../../experiments/math/canonical/RationalLog.lean). Existing scopes can use Lean's real
number library to prove such a witness exists. Use a limit when the
construction itself calls for a passage from rational approximations, as in
the [prime-ratio example](../../experiments/math/canonical/PrimeRoot.lean).

## Implementation status

`inventions/n/bend/main.bend` now defaults to parsing the canonical UTF-8 syntax and
emitting JSON IR. `n.py` invokes that frontend and the ordinary-mathematics
backend in `inventions/n/canonical/`. The worked-example acceptance command derives
expressions from that IR and checks their arithmetic and calculus. See the
[compiler guide](canonical/README.md) for commands, domains, and limits.

`FTN.n`, the historical Bend kernel, generated `FTN.lean`, and the 3D + Time
viewer retain the earlier model. Its explicit `legacy-check` and
`legacy-transpile` commands preserve those artifacts; the canonical frontend
does not automatically reinterpret the historical scientific proofs.

The earlier [SymPy experiment](../../experiments/math/direct/ftn-proper/SYMPY.md) is also superseded
as a syntax reference. Its permissive parser and passing tests do not
validate this specification. The canonical backend and its tests are separate
from that historical experiment. Symbolic verification is not a claim of
general PDE solving or a replacement for kernel-checked mathematical proofs.

## Package imports

An N module can begin with one import per line. Its mathematical scope follows
the header. For example, the standard library defines a quarter using a half.

```text
from Arithmetic.Turns import half
ε ↑ half ≅ ε ↑ quarter ε ↑ quarter
```

Ordinary reading: two quarters make one half. Both declarations are in
[Arithmetic.Turns](stdlib/Arithmetic/Turns). The public compiler
(`n.py compile`, `lean`, and `search`) resolves the same import syntax in
`inventions/n/stdlib/` and in the installed package roots listed in `N_PATH`. A directory
is a module. For example, `Geometry/Paths/rectangle.n` exposes
`rectangle` in `Geometry.Paths`. A named amount in `half.n` must actually
define `half`. Dependencies of imported declarations are resolved recursively.

Proof search can discover installed comparison lemmas and typed theorem
scopes. With `--save-imports`, a successful kernel check writes the selected
package imports into the source and pins their transitive content in the
directory's shared `n.lock`. The hash covers the declaration and any scope
metadata. An explicit import selects its module when multiple modules use
the same declaration name. A changed pin is reported on the next build.
The existing Lean catalog supplies its own declarations and revision.

Write `≅?` on the last comparison of a scope to request proof search in
any `.n` file. Earlier comparisons and established scopes use `≅`. Older
`.conjecture.n` and `.proof.n` files still request proof search in every scope.
