# Working on N

[Theory of N](foundation/TheoryOfN.lean) contains the definitions, constructions
and proofs in a single Lean file. Start with the current definitions when
interpreting an older result. The [Fundamental Theorem of N](foundation/TheoryOfN.lean#L10263)
proves the mathematical part. The [combined theorem](foundation/TheoryOfN.lean#L15789)
adds branch and motion results. The [observation theorem](foundation/TheoryOfN.lean#L20888)
states the assumptions on clocks and execution.

## Verify changes

Run this command from the repository root with Lean 4.34.1.

```sh
lean -DwarningAsError=true foundation/TheoryOfN.lean
```

Inspect the `#print axioms` results for new dependencies. State the intended
property and the inputs it covers. Test against an independent expectation
and try an input that separates plausible alternatives.
[Execution can hide differences](foundation/TheoryOfN.lean#L19571).
Distinguish equality of stored trees, agreement on inputs and agreement
after evolution. Keep examples and proofs in Lean. Update the
[working checklist](#working-checklist) with the scope and evidence.
Separate necessity, sufficiency and minimality. State any assumptions
that remain, especially when proposing a physical interpretation.

The N examples below illustrate the notation of the earlier language.
Lean defines the constructions directly. Historical links may use older
names for the same operations.

## The seven symbols

The first four operations describe structure and the next two describe
dynamics. `𝒩` marks inference in a declaration. An expression unfolds
into a [category](foundation/TheoryOfN.lean#L42), which can act on another category.

| Symbol | Working name | What it does |
|---|---|---|
| `⊥` | Negative leaf | Acting on a tree exchanges its signs and reverses its sequences. |
| `↑ A` | Lift | Wraps A in one layer. Acting with the result keeps that layer around the output. |
| `∥ A B` | Parallel | Keeps two branches. Both receive the same input when the pair acts. |
| `∘ A B` | Sequence | Stores two branches. When run, B acts first and A acts on its result. |
| `τ A` | Evolution | Adds one tick to every leaf of A while retaining stored sequences. |
| `⊙ A X` | Interaction | Runs A on X. This is the operation called superposition. |
| `𝒩 name …` | Open mint | Names a reusable relationship. The body determines which roles its parameters can play. |

A closed mint starts with its name. Binding either kind takes no time
step. The [Compass of Time](foundation/TheoryOfN.lean#L12194) requires an advance to keep
settled questions settled. See [minting categories](#minting-categories)
and [selecting a root](#selecting-a-root) for binding and lookup.

## Working checklist

**Which properties determine N, and which follow once N is determined?**
The [finite case](foundation/TheoryOfN.lean#L6611) now has a complete answer within a
specified family of seven requirements. Three govern what an observer
can assert. Four govern how finite systems can change size. Together they
recover lossless decoding, even though none mentions a decoder.

An *observer* says what it can guarantee at each state. *Transport* is a
rule for moving from one state to another. We allow every predicate on
states as an observation. Two observers agree if they give the same
guarantees at every state.

**When is the checklist exhaustive?** Fix what counts as agreement and
exhibit one candidate that passes. Proving that all passing candidates
agree is [equivalent](foundation/TheoryOfN.lean#L4106) to proving that every property of
the example that respects that agreement carries over to every passing
candidate. For observers, the [exact test](foundation/TheoryOfN.lean#L4856) is whether all
allowed rules give the same reachable pairs of states.

**When is it minimal?** An *irredundant* selection fails if we remove
anything. A *shortest* selection uses the fewest entries among all
successful selections. A *least* selection is contained in every
successful selection. All three comparisons depend on what we count
as one entry.

| Property | Status | What it follows from or what remains to show |
| --- | --- | --- |
| [Soundness](foundation/TheoryOfN.lean#L4423) | Requirement | Every guarantee holds where it is given. |
| [Persistence](foundation/TheoryOfN.lean#L4424) | Requirement | Every guarantee survives each allowed move. |
| [Saturation](foundation/TheoryOfN.lean#L4792) | Requirement | Include every guarantee that any sound, persistent observer can give. |
| [Maximality](foundation/TheoryOfN.lean#L4795) | Equivalent | The three requirements together say that no sound, persistent observer can add a guarantee without giving one up. |
| [Existence and uniqueness](foundation/TheoryOfN.lean#L4453) | Derived | Fix transport. The three requirements guarantee a property exactly when it holds here and in every reachable state. This constructs one observer and determines all its answers. |
| [Observer minimality](foundation/TheoryOfN.lean#L4903) | Exact | Soundness and saturation are needed whenever a state exists. Persistence is needed exactly when some move changes state, even if reversible. |
| [Exhaustiveness](foundation/TheoryOfN.lean#L4856) | Equivalent | Given at least one allowed rule, all passing observers agree exactly when the rules agree on reachability. |
| [Uniqueness with unrestricted transport](foundation/TheoryOfN.lean#L4874) | Refuted | With two distinct states, allowing no moves and allowing every move give different guarantees. Both observers meet all three requirements. |
| [Expansion](foundation/TheoryOfN.lean#L6446) | Finite requirement | From size `n` it is possible to reach size `n+1`. The route may take several moves. |
| [Scaling](foundation/TheoryOfN.lean#L6447) | Finite requirement | Adjoining the same independent system of positive size to both sides preserves reachability. |
| [Cancellation](foundation/TheoryOfN.lean#L6448) | Finite requirement | If the enlarged comparison holds, it also holds after removing the common factor. |
| [Nontriviality](foundation/TheoryOfN.lean#L6449) | Finite requirement | At least one comparison between positive sizes must fail. |
| [Finite lossless representation](foundation/TheoryOfN.lean#L6480) | Equivalent | Together the four size rules are equivalent to allowing exactly those changes from A to B for which a partial decoder on B can recover every value of A. [Each rule is necessary](foundation/TheoryOfN.lean#L6527). |
| [Combined finite checklist](foundation/TheoryOfN.lean#L6638) | Minimal | [A solution exists](foundation/TheoryOfN.lean#L6604). Of 128 selections from the three observer and four size rules, only all seven force the correct guarantees for every finite size. [Their reachability is unique](foundation/TheoryOfN.lean#L6513). |
| [Infinite carriers](foundation/TheoryOfN.lean#L4537) | Open | A decoder [preserves all representable data](foundation/TheoryOfN.lean#L4555). What forces this comparison once states can be infinite? |
| [Strict growth](foundation/TheoryOfN.lean#L4665) | Derived | Under lossless representation, preserving every guarantee and gaining one is equivalent to B carrying A while A cannot carry B. |
| [Infinite extensibility](foundation/TheoryOfN.lean#L4678) | Derived | Add all predicates on A alongside A itself. [Diagonalization](foundation/TheoryOfN.lean#L4572) proves strict growth within the same universe. |
| [Universe lift](foundation/TheoryOfN.lean#L4702) | Derived | Pairing evidence with a type lets each inhabited side carry every type of the old universe. [No old type can do this](foundation/TheoryOfN.lean#L4602). An empty side stays empty. |
| [Erasure](foundation/TheoryOfN.lean#L6029) | Equivalent | A reading can be identified exactly when it agrees on all inputs merged into one output. [Constructing a total decoder](foundation/TheoryOfN.lean#L6049) also has to handle unused outputs. [Dropping a tag](foundation/TheoryOfN.lean#L5893) preserves the witness and loses the tag. |
| [Distinguishing states](foundation/TheoryOfN.lean#L6069) | Equivalent | Tests suffice for every projection exactly when they separate every pair. [Single-state tests](foundation/TheoryOfN.lean#L6096) may leave at most one state untested. |
| [Binary capacity](foundation/TheoryOfN.lean#L6202) | Exact | With unrestricted yes/no tests, `k` bits suffice for `n` states exactly when `n ≤ 2^k`. For six states the minimum falls from five single-state tests to three bits. |
| [Block size and bit rate](foundation/TheoryOfN.lean#L6300) | Derived | For blocks of length `q > 0`, `p` bits suffice exactly when `n^q ≤ 2^p`. These comparisons determine the worst-case rate log₂ n. [One block length and budget](foundation/TheoryOfN.lean#L6417) can test a given finite target against all source sizes. |
| [Reconstruction error](foundation/TheoryOfN.lean#L5956) | Derived | Under squared error, two merged readings `p, q` cost at least `(p − q)² / 2` in total. Their midpoint achieves the bound when it exists. |
| [Recovery of proportions](foundation/TheoryOfN.lean#L6001) | Derived | Merge two cells with positive masses `(p₁, p₂)` and `(q₁, q₂)` in two distributions. One split restores both exactly when `p₁q₂ = p₂q₁`. |
| [Relative entropy](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L418-L523) | Conditional | Given the [logarithm laws](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L238-L256), the archived proof derives the exact loss and a strict drop when the same cross products differ. |
| [Entropy of a merge](foundation/TheoryOfN.lean#L15570) | Exact for positive counts | For two pairs of counts `(m,n)` and `(a,b)`, merging the cells loses relative entropy exactly when `m b ≠ n a`. Comparing integer powers gives the strictness test without a logarithm. [Recovery](foundation/TheoryOfN.lean#L15593) is equivalent to a common split under the finite checklist. |
| [Gibbs inequality](foundation/TheoryOfN.lean#L15709) | Exact for finite positive counts | For histograms of equal total size, the likelihood under the observed proportions is maximal. Equality forces agreement in every cell. This recovers the [archived equality argument](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L397-L417). Deriving the choice of an entropy measure from the Compass alone remains open. |
| [Order of stages](foundation/TheoryOfN.lean#L4736) | Derived | Along a sequence that keeps every guarantee and gains one per step, permanent departure from stage `s` holds at `t` exactly when `s < t`. |
| [Elementary moves](foundation/TheoryOfN.lean#L5000) | Equivalent | With decidable equality an edge is forced exactly when its endpoints are distinct, reachable and have no third state between them. A [least set of moves](foundation/TheoryOfN.lean#L5017) exists precisely when these edges generate all reachability. |
| [One tick in N](foundation/TheoryOfN.lean#L5144) | Conditional | Allow all definable unary operations that preserve parallel and sequence. The moves `x → τ x` suffice to give the same guarantees, and every equivalent set of moves must include them. Under [broader growth rules](foundation/TheoryOfN.lean#L5158), advancing the root and advancing the leaves can both be irreducible. |
| [Settled questions](foundation/TheoryOfN.lean#L12194) | Equivalent | Let every leaf accept a common continuation, with its dual at negative leaves. A yes/no question is settled when all completions agree. Keeping every settled question settled is equivalent to narrowing the set of completions. |
| [Compass of Time](foundation/TheoryOfN.lean#L12232) | Exact in N | Among unary N expressions on arbitrary trees, the ones satisfying that law are exactly the powers of `τ`. The [only indivisible step](foundation/TheoryOfN.lean#L12248) is `τ`. This derives the [branch laws](foundation/TheoryOfN.lean#L12239) from an observation law. |
| [Strict advancement](foundation/TheoryOfN.lean#L14035) | Equivalent | On any orbit of `τ`, an FTN edge from `s` to `t` exists exactly when some bit open at `s` has settled by `t`. [Reflection](foundation/TheoryOfN.lean#L14045) still uses the original stage checks. |
| [Same futures](foundation/TheoryOfN.lean#L14101) | Exact | Two trees allow exactly the same completions iff they agree up to a simultaneous flip of the leaf signs. A [blank reference branch](foundation/TheoryOfN.lean#L14329) recovers the actual continuation, including its sign. |
| [Transport and advance](foundation/TheoryOfN.lean#L14115) | Exact | A map preserving the order of futures and advancing every input can only preserve the tree or flip all its signs. Every [fixed left action](foundation/TheoryOfN.lean#L14070) preserves and reflects the order. Only the [identity action](foundation/TheoryOfN.lean#L14131) also advances every input in the weak sense. |
| [Clock ambiguity](foundation/TheoryOfN.lean#L14614) | Two choices | A uniform right substitution producing one positive wire and an immediate successor at birth can insert a tick or a lift. [Exchanging them](foundation/TheoryOfN.lean#L14557) preserves the Compass. Only the tick is uniformly expressible on unknown N inputs. |
| [Recovering interaction](foundation/TheoryOfN.lean#L14392) | Conditional | A [shared continuation](foundation/TheoryOfN.lean#L14360) on sequence-free operators, an ordered law for composition and substitution of equal actions under lift, tick and parallel suffice. [Reversing sequences](foundation/TheoryOfN.lean#L14748) preserves the Compass and changes execution. |
| [One step in finite capacity](foundation/TheoryOfN.lean#L6499) | Derived | The least presentation of the four size rules has only `n → n+1`. The same [successor rule](foundation/TheoryOfN.lean#L5063) holds on the indices of any strict chain. |
| [Stable arithmetic](foundation/TheoryOfN.lean#L4804) | Derived | A state-independent truth is guaranteed everywhere. The fixed interpretation of arithmetic has this form. |
| [Staged judgments](foundation/TheoryOfN.lean#L4043) | Equivalent | For the earlier claim language, the [six requirements](foundation/TheoryOfN.lean#L3899) hold exactly when every judgment agrees with the reference. [Maximality with no self-certification](foundation/TheoryOfN.lean#L4073) gives the same answers. |
| [Staged minimality](foundation/TheoryOfN.lean#L4366) | Exact | Of [512 subsets of nine properties](foundation/TheoryOfN.lean#L4390), 36 suffice. The two irredundant selections are the old six and the [unique shortest four](foundation/TheoryOfN.lean#L4380). The four use soundness, persistence, no self-certification and [saturation over admissible rivals](foundation/TheoryOfN.lean#L4252). |
| [Consistency](foundation/TheoryOfN.lean#L3907) | Derived | In that language soundness excludes absurdity and `true = false` at every stage. |
| [Eventual completeness](foundation/TheoryOfN.lean#L4073) | Derived | In the same fragment, maximality under soundness, persistence and no self-certification gives eventual admission of each true claim. |
| [Self-certification](foundation/TheoryOfN.lean#L4000) | Conditional | Given persistence, no self-certification, growth at every step and stable arithmetic, a stage can certify exactly the earlier stages. [Matching this timing](foundation/TheoryOfN.lean#L4770) leaves the meaning of safety to be derived beyond the fragment. |
| [Non-explosion](foundation/TheoryOfN.lean#L3934) | Open | The fragment excludes at least one claim at every stage. How should derivations behave under contradictory premises? |
| [Structural forms and functors](foundation/TheoryOfN.lean#L693) | Conditional | Among the nine symbols, unique decomposition singles out the six forms. [Distribution over parallel branches](foundation/TheoryOfN.lean#L766) singles out the three operations. |
| [Alphabet minimality](foundation/TheoryOfN.lean#L1514) | Exact | Of 512 subsets of the nine symbols, 23 express all closed trees and 10 express every operation on unknown inputs. The latter have [two irredundant bases](foundation/TheoryOfN.lean#L1526). Only `⊥ ↑ ∥ ∘ τ ⊙` works in six symbols. |
| [Minimum under new mints](foundation/TheoryOfN.lean#L2045) | Exact | Even if each symbol names any composite N expression, generating every closed tree requires at least six distinct symbols. Three separate sources must introduce pile, parallel and tick. [Three more](foundation/TheoryOfN.lean#L2021) are needed to generate both signs and nested sequences without those features. [Both original bases attain six](foundation/TheoryOfN.lean#L2116). |
| [Minting categories](#minting-categories) | Supported | A closed declaration has zero open inputs. Use `𝒩` to leave categories or rules open. [Substitution](foundation/TheoryOfN.lean#L15830) preserves the chosen alphabet. Declaring a name takes no time step. |
| [Open mints and fixed actions](foundation/TheoryOfN.lean#L16676) | Separation proved | [`S ∥ g`](foundation/TheoryOfN.lean#L19602) is a fixed left action exactly when `g` is. For any unary rule `g`, two sequences distinguish `S ⊙ g` from every fixed left action. [One input cannot do this uniformly](foundation/TheoryOfN.lean#L16705). |
| [Scope of evolution](foundation/TheoryOfN.lean#L16763) | Exact for two groupings | Reassociating a sequence preserves its action through every global tick. [One local tick](foundation/TheoryOfN.lean#L16774) on the inner block distinguishes the groupings on every input. |
| [Root selection](#selecting-a-root) | Proved after binding | Each set of roots has a [least dependency closure](foundation/TheoryOfN.lean#L17345). [Combining requests](foundation/TheoryOfN.lean#L17356) takes the union of their slices. [Replay](foundation/TheoryOfN.lean#L17371) preserves every reachable result for fixed, acyclic recipes. |
| [Stable binding](#selecting-a-root) | Open | A new global name can change the parameter count of an existing rule. How can a reader expose that change or prevent it without requiring imports? |
| [Dependency order](foundation/TheoryOfN.lean#L17429) | Exact | A dependency graph admits a strict Compass assignment exactly when natural numbers can rank its edges. [Replay](foundation/TheoryOfN.lean#L17442) then gives the same answers for fixed recipes. |
| [Reversing evolution](foundation/TheoryOfN.lean#L17506) | Derived | Every finite tree has a unique origin and count of pure `τ` steps. [An external decoder exists](foundation/TheoryOfN.lean#L17559). A fixed unary expression in the current language cannot undo every tick. |
| [When pasts meet](foundation/TheoryOfN.lean#L17734) | Exact | Two incomparable Compass predecessors exist exactly when the result is a graft of a self-dual continuation onto a prefix with at least two leaves. |
| [What crosses a boundary](foundation/TheoryOfN.lean#L17284) | Separation proved | Every definable unary context preserves equality of the final actions of the two sequence groupings. Yet the stored groupings have [no common Compass future](foundation/TheoryOfN.lean#L17307). Keep the tree available. |
| [Elapsed time](foundation/TheoryOfN.lean#L16846) | Exact for calibrated translations | Within `Travel`, a move from X to Y obeys the Compass exactly when Y is X advanced by `height Y − height X`. For an [atomic move](foundation/TheoryOfN.lean#L16858), this determines the result even when two readings agree. |
| [Time and ambiguity](foundation/TheoryOfN.lean#L17131) | Exact for globally causal unary readings | Two such readings agree at any one input exactly when they have the same duration. [Checking a single transition](foundation/TheoryOfN.lean#L17170) can leave incompatible outputs with equal height and tick count. |
| [Two observations](foundation/TheoryOfN.lean#L17046) | Exact on one orbit | Compare fixed N expressions at X and τ X. Equal unfolded outputs at both imply equality at every later point on that orbit. [Two calls on I](foundation/TheoryOfN.lean#L17063) suffice to compare the actions of globally evolving operators on all inputs. |
| [Any two times](foundation/TheoryOfN.lean#L19915) | Exact on one clock | For fixed expressions on affine input histories, agreement at any two distinct ticks implies agreement at every tick. [Actions](foundation/TheoryOfN.lean#L19932) can coincide [exactly once](foundation/TheoryOfN.lean#L19820). Equality of actions supplies no rule for physical contact. |
| [Size after one step](foundation/TheoryOfN.lean#L19781) | Sharp | If running `τ X` on `I` gives a tree with B edges, X has at most 2B − 2 edges. [Sequences of identities](foundation/TheoryOfN.lean#L19804) attain this for every B ≥ 1. This measures expanded trees. A natural-valued cost [additive under both parallel and interaction](foundation/TheoryOfN.lean#L19943) vanishes. A physical energy law remains open. |
| [Independent clocks](foundation/TheoryOfN.lean#L19350) | Exact for fixed expressions | Given `d` input trees, compare the full output at the starting point and after advancing each input once on its own. Those `d+1` comparisons determine agreement for all independent forward advances from that starting point. |
| [Comparing two rules](foundation/TheoryOfN.lean#L19430) | Sharp for two numeral inputs | On all pairs of numerals, the three comparisons at (0,0), (1,0) and (0,1) suffice. [Any two fixed pairs](foundation/TheoryOfN.lean#L19469) can miss a difference even when both rules use both inputs and always return numerals. |
| [Observing execution](foundation/TheoryOfN.lean#L19571) | Counterexample | Two different stored sequences [give the same result](#one-probe-with-two-readings) on every argument, even after any number of common forward steps. |
| Generic and dependent types | Open | Which generic rules follow from constraints on parameter roles? When can the permitted inputs or output type depend on the value of another input? Determine which dependencies require explicit evidence. |
| [A single addition test](foundation/TheoryOfN.lean#L19132) | Exact with both inputs active | For a fixed expression with a surviving path from each input, the full tree at (1,1) is the numeral two iff the expression adds every pair of naturals. [Ignoring an operand](foundation/TheoryOfN.lean#L19190) invalidates the test. |
| [Arithmetic on tick numerals](foundation/TheoryOfN.lean#L18887) | Exact | Fixed expressions on two categories realize exactly the functions `c + l·m + r·n` with natural coefficients. [Both paths active](foundation/TheoryOfN.lean#L19146) forces positive slopes. [Multiplying two unrestricted numeral inputs](foundation/TheoryOfN.lean#L18807) is impossible in this fragment. |
| [Unique readings](foundation/TheoryOfN.lean#L18205) | Exact after binding | Given a constant and a binary operation, all complete closed readings are unique iff any two distinct usable readings of one symbol eventually demand incompatible rule arities on the same token. [One declaration](foundation/TheoryOfN.lean#L17803) can still give distinct outputs. |
| [Parameter roles](foundation/TheoryOfN.lean#L15865) | Exact for two bodies | The body of `W` forces one binary rule and one category. [`exchange`](foundation/TheoryOfN.lean#L15879) admits exactly two assignments of arities. Infer roles from use and retain alternatives until the call supplies more information. |
| [Shared bindings](foundation/TheoryOfN.lean#L16350) | Derived | Within a use of a structural pattern, repeated occurrences of one parameter share a choice. Resolving copies independently adds outcomes whenever two distinct input trees are available and both positions are used. |
| [Output constraints](foundation/TheoryOfN.lean#L16329) | Exact for structural patterns | Given the pattern, a matching full output determines every input it uses. For `⊙`, [fixing the left side](foundation/TheoryOfN.lean#L12531) determines the right side from a matching output. [Recovering an unknown action](foundation/TheoryOfN.lean#L16237) has a different condition. |
| [Rule recovery](foundation/TheoryOfN.lean#L16612) | Exact within a fragment | Two chosen examples identify any structural assembly of [ten pieces](foundation/TheoryOfN.lean#L16496) and their duals. [One cannot suffice](foundation/TheoryOfN.lean#L16637). A [nested interaction](foundation/TheoryOfN.lean#L16661) agrees on both examples and disagrees elsewhere. |
| [Instruction boundaries](#instruction-boundary) | Exact for two readings | In the [sequence width model](foundation/TheoryOfN.lean#L17105), both old parses of `run word A B C D E` emit exactly when all five arguments are whole instruction blocks. |
| Input and output laws | Open | When can input roles, output shape and a temporal law determine a unique result while leaving the reading ambiguous? Identify where explicit premises are necessary, as in [addition on numeral chains](foundation/TheoryOfN.lean#L8464). |
| Rules as outputs | Open | Could `W +` itself yield the unary rule currently written as `𝒩 [2] x    W + x`? Specify how to distinguish a deliberately open result from a missing argument. |
| Comparing constructions | Planned | Show a distinguishing input when available. Report redundant constructions only with a stated equality and proof scope. [Equal immediate actions](foundation/TheoryOfN.lean#L14243) can diverge after evolution. |
| [The four shared forms](foundation/TheoryOfN.lean#L1711) | Exact | The two bases share `⊥ ↑ ∥ ∘`. Among the six source operations these are exactly the [constructors whose output has a fixed outer form](foundation/TheoryOfN.lean#L19685). The omitted forms `⊤ →` are precisely the possible outer forms of [trees that can be substituted at every leaf of an unknown input by a single N expression](foundation/TheoryOfN.lean#L1688). The only [shortest path](foundation/TheoryOfN.lean#L1736) keeping six of the nine symbols and all closed trees replaces `⊤` with `⊙` first, then `→` with `τ`. |
| [Connected constructions](foundation/TheoryOfN.lean#L19713) | After resolution | In a closed, acyclic graph of primitive applications with matching operands and a decreasing natural rank along dependencies, every vertex used by a selected output lies on a path from that output to an occurrence of `⊥`. Open parameters can provide additional endpoints. |
| [Four profiles](foundation/TheoryOfN.lean#L10774) | Conditional | A [yes/no test](foundation/TheoryOfN.lean#L10637) ignores evolution, takes OR under superposition and reads each fork from the two branch answers, with either positive answer visible. All such tests agree on two trees exactly when the trees agree on the presence of pile and parallel. [All four combinations occur](foundation/TheoryOfN.lean#L10708). |
| [Clock measurements](foundation/TheoryOfN.lean#L13973) | Exact | Run the tree on `⊤`. Compare ticking once at the root with ticking at every leaf. Does the order matter on any individual path? Are there more ticks overall at the leaves? These answers [detect pile and parallel](foundation/TheoryOfN.lean#L13932) and recover every presence test. |
| [Sequence test](foundation/TheoryOfN.lean#L14270) | Exact | Move a tick across execution on `⊤`. The count increases exactly when a sequence occurs somewhere. [All eight combinations](foundation/TheoryOfN.lean#L14277) of lift, parallel and sequence occur. The first two readings describe shell content. The third detects stored composition. |
| [The two leaves](foundation/TheoryOfN.lean#L14290) | Exact | The reversible actions that pass the sequence test without extra ticks come from exactly `⊤` and `⊥`. Only [the latter](foundation/TheoryOfN.lean#L14305) changes its argument for at least one input. |
| [Recovering the four profiles](foundation/TheoryOfN.lean#L15118) | Conditional | The [local observation laws](foundation/TheoryOfN.lean#L15017) recover the same four profiles without assuming an interaction operation in the tests. [A recoding](foundation/TheoryOfN.lean#L14995) preserves the Compass, both tick positions and every encoded history while changing the profile classification on other trees. |
| [Interaction on histories](foundation/TheoryOfN.lean#L15348) | Exact | On positive histories, preserving the starting history and both clock observations on each incoming shell forces concatenation. A [counterexample](foundation/TheoryOfN.lean#L15340) preserves the vacuum clock and all whole-history profiles while changing a new shell. |
| [Particle history](foundation/TheoryOfN.lean#L10815) | Construction | The [archived particle](https://github.com/near-research-org/N/blob/699e1401a7683791311d7cc591a3f38ab39a5ebc/stdlib/ToN.bend#L1-L14) nests four kinds of shell above Birth. One encoding retains each shell and the terminal sign. [Evolution](foundation/TheoryOfN.lean#L10834) appends an empty shell. [Superposition](foundation/TheoryOfN.lean#L10850) concatenates histories. [The four profiles](foundation/TheoryOfN.lean#L10874) forget order and sign. The old names label whole shells. A shell can contain several structural forms. |
| [Sign and polarity](foundation/TheoryOfN.lean#L10958) | Exact | Of the involutions that preserve both branch operations and commute with every left action, only flipping every leaf sign moves anything. [Polarity](foundation/TheoryOfN.lean#L11434) also reverses sequences, so it cannot play the central sign on all trees. |
| [Naming the shells](foundation/TheoryOfN.lean#L11480) | Conditional | A [reading](foundation/TheoryOfN.lean#L11301) detects a vector and a spinor, separates all four profiles and respects the sign. [Both assignments](foundation/TheoryOfN.lean#L11387) work until we require recovery of [signed motion](foundation/TheoryOfN.lean#L11477) on chains. Then pile detects the spinor and parallel detects the vector. [Such a reading exists](foundation/TheoryOfN.lean#L11509). |
| [Coupled shell](foundation/TheoryOfN.lean#L11409) | Derived | The product of the vector and spinor is nonzero exactly when both features occur. It is perpendicular to the spinor, so it contributes zero to the instantaneous change of squared length. |
| [Shell vocabulary](foundation/TheoryOfN.lean#L11643) | Minimal | With empty input available, a snapshot needs two features. Given `τ` and `⊙`, [three constants suffice](foundation/TheoryOfN.lean#L11797) for all signed histories and [three are necessary](foundation/TheoryOfN.lean#L11774). With only `⊙`, [four suffice](foundation/TheoryOfN.lean#L11846) and [four are necessary](foundation/TheoryOfN.lean#L11875). |
| [Finished steps](foundation/TheoryOfN.lean#L11768) | Exact | If every constant must already be a finished history, `τ` and `⊙` require the negative empty history and a one-step history of each nonempty profile. Combining two finished steps cannot recover a single coupled step. |
| [One shell rule](foundation/TheoryOfN.lean#L12285) | Least | On histories with fixed sign, the settled-question order is exactly [prefix extension](foundation/TheoryOfN.lean#L12043). Every set of moves giving this order must allow each of the [four one-shell extensions](foundation/TheoryOfN.lean#L12118) from every prefix. [Without fresh input](foundation/TheoryOfN.lean#L13796), a uniformly causal N step can append only vacuum. |
| [Remaining choices](foundation/TheoryOfN.lean#L13768) | Exact | At a fixed horizon and sign, an allowed extension is elementary iff the optimal remaining budget falls by two bits. [Unknown sign](foundation/TheoryOfN.lean#L12464) costs one additional bit overall. [Depth alone](foundation/TheoryOfN.lean#L12122) cannot certify an extension. |
| [Profile erasure](foundation/TheoryOfN.lean#L12671) | Exact | A known left action [retains its full input](foundation/TheoryOfN.lean#L12531). Looking only at the two features can hide zero, one or two bits. [Two tests](foundation/TheoryOfN.lean#L12584) determine recoverability. [No single totally ordered scale](foundation/TheoryOfN.lean#L12592) can. |
| [A single construction rule](foundation/TheoryOfN.lean#L1805) | Scope | One rule applies a chosen operation to already constructed arguments. The [six-symbol minimum](foundation/TheoryOfN.lean#L2045) counts choices of operation. [Any finite set of fixed inputs](foundation/TheoryOfN.lean#L10918) still misses some N trees if we allow all nine operations except forming a new sequence. |
| [Recovering arguments](foundation/TheoryOfN.lean#L2166) | Incompatible | Even with arbitrary N mints, if every operation lets us recover all its arguments, no expression can implement `X ↦ ⊙ X ⊤`. That operation identifies `⊤` with `∘ ⊤ ⊤` but distinguishes `⊤` from `⊥`. |
| [One test tree](foundation/TheoryOfN.lean#L1549) | Shortest | Producing `→ ↑ ∥ ⊤ ∘ ⊤ ⊥` suffices to establish closed expressiveness. [Withhold the primitive →](foundation/TheoryOfN.lean#L1552) and the same test establishes uniform expressiveness. Seven nodes are minimal for [closed](foundation/TheoryOfN.lean#L1628) and [uniform](foundation/TheoryOfN.lean#L1658) tests. |
| [Parallel as a uniform Chu tensor](foundation/TheoryOfN.lean#L2930) | Refuted | This interpretation fails if it also preserves truth and polarity. |
| [Quaternionic dimension](foundation/TheoryOfN.lean#L8260) | Conditional | In the Cayley–Dickson tower with `4 ≠ 0`, only two of 64 subsets of the six signed tests isolate quaternions. Noncommutativity and associativity suffice. For octonions the minimal pair is nonassociativity and norm composition. What forces the tower? |
| [Norm composition](foundation/TheoryOfN.lean#L8132) | Exact | Under the scalar laws, squared norm is multiplicative precisely at levels 0–3 or when `4 = 0`. [Arithmetic modulo four](foundation/TheoryOfN.lean#L8178) realizes the latter case at every level. |
| [Hurwitz integers](foundation/TheoryOfN.lean#L9315) | Exact | For rational quaternions, test whether squared lengths at `q, q+1, q+i, q+j, q+k` are integers. Any four suffice, no three do. Six of 32 selections work. |
| [Hurwitz units](foundation/TheoryOfN.lean#L11100) | Exact | The 24 units form [12 antipodal pairs](foundation/TheoryOfN.lean#L11080), four integral and eight half-integral. [Even and odd functions](foundation/TheoryOfN.lean#L11166) each have one free integer per pair. Both use all 12 pairs. |
| [Cycling the axes](foundation/TheoryOfN.lean#L9055) | Derived | The [earlier characterization](foundation/TheoryOfN.lean#L8885) assumed a unit cycling the axes. The largest family passing the squared-length tests contains such a unit automatically. |
| [Geometry and time](foundation/TheoryOfN.lean#L8754) | Conditional | Quaternion coordinates split uniquely into a scalar and three vector components. [Order of interaction](foundation/TheoryOfN.lean#L10407) gives a transverse displacement for faithful readings of signed chains. Their physical interpretation remains open. |
| [Two ends of a tick](foundation/TheoryOfN.lean#L11597) | Derived | The difference `Lq − qR` transforms consistently for all 24 Hurwitz units when a change of frame acts on the corresponding end. [Locking the axes together](foundation/TheoryOfN.lean#L11613) fails for a one-sided change by `i`. |
| [Archived Compass](foundation/TheoryOfN.lean#L11197) | Partial | The [geometric split](https://github.com/near-research-org/N/blob/b869902dd743bae57791d39a88183ceb8dfa7001/ToN/Kernel/Time.lean#L117-L119) follows from multiplication. The [archived inference rule](https://github.com/near-research-org/N/blob/2a693e0c80fbcd11593fd602998ec4fb11578f52/kernel/hurwitz_omega.bend#L2954-L2967) generalizes over instances. The [monotone potential](https://github.com/near-research-org/N/blob/2a693e0c80fbcd11593fd602998ec4fb11578f52/kernel/equidynamics.bend#L31-L45) was supplied separately. A [tick](foundation/TheoryOfN.lean#L11273) multiplies squared length by five in the current faithful example. |
| [Two clock positions](foundation/TheoryOfN.lean#L13003) | Conditional | Take composites of one-sided substitutions that preserve empty positive content at birth and have a positive tick count doubling on the second application. The only irreducible motions are root and leaf ticks. [Only the leaf tick](foundation/TheoryOfN.lean#L13734) preserves every settled question. |
| [Interaction law](foundation/TheoryOfN.lean#L13279) | Conditional | Integer bilinearity and covariance under all 24 Hurwitz units force `F(v,q) = (vq)c`. [A nonzero coefficient](foundation/TheoryOfN.lean#L13995) gives a response exactly when both clock tests fire. [Zero radial work](foundation/TheoryOfN.lean#L13310) is equivalent to compatibility with independent right multiplication. |
| [Energy direction](foundation/TheoryOfN.lean#L13412) | Underdetermined | Adding a drift compatible with both actions gives `−γq + c·vq` for scalar coefficients under right independence. [Every integer pair](foundation/TheoryOfN.lean#L13423) is possible. Symmetry leaves the sign of damping free. |
| [Losing the order](foundation/TheoryOfN.lean#L13535) | Exact | If the two tick results are averaged, their common squared length splits into squared length of the mean and squared half-difference. This loss is [positive exactly on paths with pile](foundation/TheoryOfN.lean#L13591). The discarded term is the [unique optimal drive](foundation/TheoryOfN.lean#L13671) for alignment gain minus squared effort. |
| [Reversal of signed chains](foundation/TheoryOfN.lean#L10476) | Derived | [Substitute the same single tick on opposite sides](foundation/TheoryOfN.lean#L1681) to get `→` and `τ`. Reversing the unary nodes while keeping the sign exchanges them and [reverses the order of superposition](foundation/TheoryOfN.lean#L10469). |
| [Mirror plane](foundation/TheoryOfN.lean#L10560) | Derived | For any faithful integer quaternion reading with letters A and B, reversal reflects across the plane normal to AB − BA in the vector part. [Palindromes lie exactly on the plane](foundation/TheoryOfN.lean#L10592). In the [current coordinates](foundation/TheoryOfN.lean#L10452) only the k component changes sign. |
| [Mirror on all trees](foundation/TheoryOfN.lean#L1744) | Refuted | Exchanging the ends cannot preserve parallel branching. Even without that condition, no bijection reverses [superposition](foundation/TheoryOfN.lean#L1756) or [structural substitution](foundation/TheoryOfN.lean#L1777) on all trees. |
| [Verifier agreement](foundation/TheoryOfN.lean#L9765) | Conditional | All [checked verifiers](foundation/TheoryOfN.lean#L9714) agree on the specified observations. The checks already require six codes, strict stage comparison and the quaternion operations. |
| [Closure under interaction](foundation/TheoryOfN.lean#L4544) | Partial | Decoders compose. Which other interactions must preserve the guarantees? |
| [Constructivity](foundation/TheoryOfN.lean#L3915) | Partial | The fragment converts evidence of truth into derivations. Effective proof search remains open. |
| [Axiom dependencies](foundation/TheoryOfN.lean#L18619) | Checked | Lean reports no axiom dependencies for the audited results. Their explicit hypotheses still matter. |
| Universality | Open | Which other theories must N represent, and what must the representation preserve? |
| Self-description | Open | Can N express its own judgments and checking rules faithfully? |
| Computational universality | Open | Exhibit a faithful simulation of a universal computation model. |
| [Theory of N](foundation/TheoryOfN.lean#L15735) | Open | [The current theorem](foundation/TheoryOfN.lean#L15789) assembles results about the chosen model. Can one set of requirements force the observational, mathematical and geometric results together? |

## Numerals and operations

| Group | Operations | Meaning |
| --- | --- | --- |
| Algebra | `I`, `¬`, `·`, `B`, `W`, `M`, `S` | Left identity, polarity, unary application and composition, diagonal rules |
| Natural | `0`…`10`, `+`, `s`, `[1]`…`[3]` | Tick numerals, binary addition, successor and fixed scales |
| Sequence | `≫`, `≫₃`…`≫₈` | Store actions in execution order |
| Bits | `0₂`, `1₂`, `⊕`, `0₁₆`…`F₁₆`, `00₁₆`…`FF₁₆` | Binary digits, XOR on two bit leaves, nibbles and bytes |

The positive leaf `I` acts as a left identity. `⊙ I x` gives `x`.
Reversing the operands executes any sequences stored in `x`.
The [theory witnesses](foundation/TheoryOfN.lean#L8534) include `storedIdentity`,
which acts like `I` but has a different tree.

For example, [the theory](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L246) builds two new scales and applies
their composition to one. The result has 42 ticks.

```n
𝒩 [6] near       B [2] [3] near
𝒩 [7] near       + near [6] near
scaleProbe      B [7] [6] 1
```

A closed `6` is a numeral. The open `[6]` is a rule that scales a numeral.
The [product law](foundation/TheoryOfN.lean#L18935) takes two such rules and an input.
The same expression `⊙ l m` gives addition on natural chains and XOR
on bit leaves. The Lean proofs
[for naturals](foundation/TheoryOfN.lean#L19182) and [for bits](foundation/TheoryOfN.lean#L18633) establish
the two interpretations independently.

The mathematical discussion uses `⊤` for the positive leaf and `→` for a
root tick.

## Language and research notes

<a id="minting-categories"></a>
**Minting categories.** A closed mint such as `copy` takes no parameters,
yet the category it names can act on another category. Start an open
mint with `𝒩`, then give its name, parameters and prefix expression.

```n
I                     ⊙ ⊥ ⊥
copy                  ∥ I I

𝒩 pair near           ∥ near near
𝒩 + l m               ⊙ l m
𝒩 W f x               f x x
𝒩 exchange kira l m   ∥ kira l m kira m l

𝒩 join near           ↑ near
𝒩 join l m            ∘ m l

copies                W ∥ I
lifted                join I
stored                W join I
branches              exchange ∘ I ⊥
nested                exchange ↑ I τ
```

The first known symbol or repeated parameter starts the body. Parameter
names such as `l`, `near`, `m` and `kira` must be fresh and each must occur
in the body. Their spelling carries no type. The reader infers each
parameter's rank from all its uses. Rank zero takes a category. Rank
`k > 0` takes a primitive or a resolved rule with `k` category arguments.

The two definitions of `join` share a name. In `lifted` there is only
one argument. In `stored`, `W` requires a binary rule for `f`, so it
selects the second definition. A single body can also admit two readings.
In `branches`, `m` is a category. In `nested`, `m` is a unary rule.

Closed names are unique. Earlier native emitters permitted rebinding
a closed name. Give each step its own name when migrating such files.
Only open mints can share a name, and each closed mint must have exactly
one complete reading. The reader rejects ambiguity even if two readings
unfold identically. Neither declaration order nor expected output breaks
a tie. For example,
the two branches of `pair near` must agree. A future diagnostic could
explain why an expected `∥ I ⊥` has no solution.

<a id="selecting-a-root"></a>
**Selecting a root.** A closed expression can depend on declarations
from several files. Consider the following example.

```n
# values.n
𝒩 + l m             ⊙ l m
six                 W + three
three               τ τ τ zero
zero                ⊙ ⊥ ⊥
```

```n
# rules.n
𝒩 W f x             f x x
seven               + six τ zero
```

```n
# demo.n
answer              ∥ six seven
```

`values.n` needs `W` from `rules.n`, which in turn needs `six`.
The definitions have a finite order even though the files refer to
each other. The result pairs six ticks with seven.

**Can another file change an existing rule?** Yes. In a fresh directory,
start with this file.

```n
𝒩 f x y   y x
result    ∥ f ⊥ τ ⊥
```

Add a second file containing just `𝒩 y v   ↑ v`. Before the addition,
`f` takes two parameters and the left branch is `τ ⊥`. Afterwards
the first `y` starts the body, `f` takes one parameter, and the left
branch is `↑ ↑ ⊥`. Both readings pass. File order makes no difference.
Before the change the signature reads `f x/0 y/1 = y x`. Afterwards it reads `f x/0 = y y x`.

**What information does unfolding keep?** Compare `evolveLift` and
[`forkInside`](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L557). Their full trees are identical. Only the
second depends on `forkDeep`. A linear representation can store the entire
finite tree. Recovering the original web also requires the references
between mints.

**Is unfolding a rewind?** Looking up a definition follows a dependency
backwards. That edge need not be a tick. For example, an alias introduces
a dependency and leaves the entire tree unchanged. When each dependency
really is strictly earlier, edge count decreases along the search and
rules out a cycle. This alone says nothing about whether a computation
with no final state is contradictory.

Compare [two paths to the same result](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L564).

```n
pastCopy     ⊙ copy selfDual
pastLeaves   ⊙ leaves selfDual
```

`copy` repeats its input. `leaves` pairs the input with its dual.
Here `selfDual` is unchanged by polarity, so the result cannot tell
us which path was taken. [Lean proves](foundation/TheoryOfN.lean#L17734) the general
criterion using grafts. A graft replaces leaves while preserving the
stored tree. An interaction can also execute a stored sequence.

**What does an open mint buy us?** The right diagonal
passes the same input to both sides of a binary rule, transforming the
right input with a unary rule. The explicit application `·` fixes its arity.

```n
𝒩 S f g x     f x · g x

3₁₆            S ∥ ¬ 00₂
nextEdge       S ∥ s 1
fixedYes       S ⊙ ¬ yes
𝒩 [3] x         S + [2] x
```

The first two expressions pair an input with its [complement](foundation/TheoryOfN.lean#L19613)
or [successor](foundation/TheoryOfN.lean#L16676). Each pair can be produced by a
fixed left action. In `fixedYes` the input acts on its own opposite.
For any unary rule `g`, [two sequences](foundation/TheoryOfN.lean#L16689) distinguish
`S ⊙ g` from every fixed left action. In `[3]` a numeral is added to its double.

<a id="instruction-boundary"></a>
**Where does an instruction end?** The old expression
`run word A B C D E` could consume four bytes or a high half and two
bytes. Both readings could even emit [different programs](foundation/TheoryOfN.lean#L17105).

**Can a single definition still be ambiguous?** In
[these declarations](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L571), two middle parameters can exchange roles.

```n
𝒩 straight kira l m near   kira l m near
𝒩 crossed kira l m near    kira m l near
```

For `crossed ∥ ↑ ⊥ ↑ ⊥`, one reading passes `↑` as the first middle
argument and `⊥` as the second. The other passes `↑ ⊥` and `↑`.
[The results](foundation/TheoryOfN.lean#L17803) are `∥ ⊥ ↑ ↑ ⊥` and `∥ ↑ ↑ ⊥ ⊥`.
Using `straight` gives the same output on both readings. Either way,
a closed mint needs a single reading.

**What does a line capture about time?** A line gives an expression a
name. That lets us choose what evolves together. In the [N experiment](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L540),
choose either `≫ A ≫₃ B C D` or `≫₃ A ≫ B C D`. Use `I` for
all four operations and act on zero.

| What evolves | Inner block B C D | Inner block B C |
| --- | ---: | ---: |
| Nothing | 0 | 0 |
| Whole sequence once | 4 | 4 |
| Inner block once | 3 | 2 |

The two stored trees differ from the start. Their actions agree through
every global tick. With a local tick, D evolves in just one reading.
Naming the block fixes the scope. Applying `τ` advances it.

The two positions for evolution also matter on a single lift.

```n
𝒩 clockInside near  τ ⊙ I near
𝒩 clockOutside near ⊙ step near
```

Both give the successor on every natural. On `lift`, one tick appears
inside the lift and the other outside it. If the operation must be a
single Compass advance, only the inside result qualifies. This is a
[mathematical selection rule](foundation/TheoryOfN.lean#L16858).

For a fixed interpretation, [two observations](foundation/TheoryOfN.lean#L17038) have a
precise scope. With an input X evolving by `τ`, the full unfolded outputs
at X and τ X determine every later output on that orbit. The tick count
at each position has a starting value and a constant increment. This
also holds when some inputs stay fixed and others evolve together.
Observing the whole orbit of zero still cannot tell the two clocks apart.

**Can the Compass settle every reading?** Compare two explicit rules.

```n
𝒩 forkDeep near     τ ⊙ near lift
𝒩 forkShallow near  ⊙ τ near lift
```

At `I`, the first ticks inside the lift and the second ticks outside.
On every input free of stored sequences, both pass the Compass, both
increase height by one and both have equal tick counts. Their [possible
futures are disjoint](foundation/TheoryOfN.lean#L17183). Requiring the intermediate
state `τ X` [selects the second](foundation/TheoryOfN.lean#L17193). A new fork can still
occur [after any number of shared ticks](foundation/TheoryOfN.lean#L17204).

The stronger condition that a unary N expression advance or preserve
**every** input forces a [fixed number of leaf ticks](foundation/TheoryOfN.lean#L17121).
Every duration is possible. Specifying the duration then determines
the output, even if several expressions produce it.

**When are structure and dynamics the same?** For any tree A, compare
`τ A` with `⊙ A ○`, where `○` is one empty step. [They agree exactly
when A contains no sequence](foundation/TheoryOfN.lean#L14229). Both readings use the same
continuation. Interaction executes the stored sequences first.

**Identity is a behavior.** In the [archived category laws](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Category.lean#L50-L63)
identity leaves its input unchanged. Both `⊤` and `∘ ⊤ ⊤` do this. Evolve
each and run on `⊤`. The first gives one tick, the second gives two.
[Only the bare positive leaf](foundation/TheoryOfN.lean#L14243) agrees with the identity
both now and after advancing both operators once.

**Where the two sixes meet.** Starting with `⊥ ↑ ∥ ∘ τ ⊙`, recover
`⊤` as `⊙ ⊥ ⊥`. Then `τ ⊤` gives one tick, and applying that tree to
`X` gives `→ X`. On `↑ ⊤`, the [two orders](foundation/TheoryOfN.lean#L9664) give
`(1, 2, 2, −4)` and `(1, 2, 2, 4)`. The reflection exchanges these
two results. It leaves the sign at the end of the chain intact.

**What picks the names?** The [archived action](https://github.com/near-research-org/N/blob/d4e78893189ce382d2a8e71368f5d689bd219638/world_model/lib/discrete_quantum_numbers.n#L159-L165)
sends a vector `v` to `u v ū` and a spinor `q` to `u q`. Replacing `u`
by `−u` [leaves the first unchanged and negates the second](foundation/TheoryOfN.lean#L11231).
For `↑ ⊤` and `↑ ⊥` the [differences between the two tick orders](foundation/TheoryOfN.lean#L11556)
are `−8k` and `+8k`. Any reading that recovers that difference has to
distinguish the two inputs. Only its spinor component can do so.

**What carries the history?** The same two flags, `unit` and `half`,
appeared under [Hurwitz](https://github.com/near-research-org/N/blob/b962964e8d02fe1550724e931cd0c04f08187d88/stdlib/ToN.bend#L3-L5),
[Spacetime](https://github.com/near-research-org/N/blob/8b2adfcdaedb5aba71903b37a015fff21a89d349/stdlib/ToN.bend#L3-L5)
and [Particle](https://github.com/near-research-org/N/blob/487ee2769c06789f0f28f1f1e4106430ad16541a/stdlib/ToN.bend#L1-L3).
After [four named shells](https://github.com/near-research-org/N/blob/b9f3245a32ed27672ee8a8bb2ad2106fe18bd547/stdlib/ToN.bend#L1-L6)
replaced the flags, a [signed leaf carried a whole history](https://github.com/near-research-org/N/blob/699e1401a7683791311d7cc591a3f38ab39a5ebc/stdlib/ToN.bend#L1-L14).
Today the [physical reading](foundation/TheoryOfN.lean#L13988) requires recovery of signed
motion. Identifying a particular particle would require explaining its
observable behavior over time.

**Where does the fourth quaternion direction appear?** On a signed
chain, take `lift` as i and `step` as j. Then `evolveLift` gives ij = k,
while `tickLift` gives ji = −k. The [archived photon calculation](https://github.com/near-research-org/N/blob/d4e78893189ce382d2a8e71368f5d689bd219638/world_model/lib/photon.n#L87-L95)
extracts k as (ij − ji)/2. In the [faithful chain reading](foundation/TheoryOfN.lean#L9664)
the same two orders differ by 8k.

Two bits can label either the four [shell profiles](foundation/TheoryOfN.lean#L10643)
or the four [quaternion axes up to sign](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L293). Their products
differ. [Presence combines by OR](foundation/TheoryOfN.lean#L10678), so combining a
profile with itself preserves it. Axis labels combine by XOR, so every
axis squared returns to the scalar axis. No relabeling preserves both
products. The four structural symbols are a third grouping with
different roles and numbers of arguments.

Read a **shell** as the contents of one step. The four names tell you
which features are present. The unfolded tree also records their order,
the signs and the branching inside the step.

| Mint | Read as | Tick placement matters along a path | More ticks at the leaves |
|---|---|---|---|
| `○` | Vacuum | No | No |
| `ψ` | Spinor | Yes | No |
| `V` | Vector | No | Yes |
| `coupled` | Spinor and vector in the same step | Yes | Yes |

**One step or two?** In the [N examples](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L501), `○` is one empty
step. Birth has no steps. `lift` and `copy` contribute features before
a step closes. Read the prefix expressions from the inside out.

```n
○              step
ψ              ⊙ lift ○
V              ⊙ copy ○
coupled        ⊙ lift V
otherOrder     ⊙ copy ψ
twoShells      ⊙ ψ V
```

All three final lines give both features. The first two use one boundary
and arrange the features differently. The third uses two boundaries.
[Lean distinguishes all three trees](foundation/TheoryOfN.lean#L13826). The choice to
put the pile outside the fork in `coupled` is a convention. The history
fragment permits [only identical branches](foundation/TheoryOfN.lean#L11947) and contains
no sequences, so the six-symbol minimum for all of N still applies.

**Why a direction emerges.** A root tick puts a new step before existing
work. A leaf tick extends the work already there. On `ψ` the distinction
is visible with [three small programs](foundation/TheoryOfN.lean#L13835).

```n
atRoot  ⊙ τ ⊙ ⊥ ⊥ ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
atLeaves  ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
nextVacuum  ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
```

Ask whether the completed tree is exactly `→ ↑ → ⊤`. For `ψ` the
answer is settled. Every completion starts with `↑`, so the answer is
no. A root tick reopens the question because the final leaf can now
be `⊤` or `⊥`. A leaf tick keeps it settled. On a
history, [right action by the vacuum](foundation/TheoryOfN.lean#L11815) already computes
this leaf tick. On general N trees, `⊙` executes sequences while `τ`
preserves them.

For a concrete information budget, leave three positions in a history
with a known sign. There are 64 possible completions. Committing one
shell leaves 16, reducing the optimal budget from six bits to four.
This counts alternatives at a fixed horizon. The stored history itself
[can still be recovered](foundation/TheoryOfN.lean#L12520). In the quaternion reading,
averaging the two orders for `↑ ⊤` instead gives [25 = 9 + 16](foundation/TheoryOfN.lean#L13598)
in squared length. These are different measurements. Neither calculation
assumes a distribution over inputs or a physical unit of energy.

**Why the three meanings of minimality matter.** On three states, a
directed triangle and a path with arrows both ways each let every state
reach every other state. Neither graph can lose an edge. The triangle
uses three edges and the path uses four.

In a separate enumeration of all 1,048,576 loop-free directed graphs on
five labeled states, grouping by reachability gave 6,942 classes. Of
these, 4,436 had one irredundant graph and 236 had irredundant graphs
of different sizes. The count tests each edge by deleting it and checking
whether its endpoints remain connected in the same direction.

The graph counts above are a separate calculation.

### One probe with two readings

The [same line](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L581) lets you test a binary rule or move a tick
across a unary rule. Each call below fixes the roles of its arguments.

```n
𝒩 observe kira l m   ∥ kira l m ∥ kira τ l m kira l τ m
```

| Call | First branch | Second branch | Third branch |
| --- | --- | --- | --- |
| `observe ⊙ 0 0` | `0` | `1` | `1` |
| `observe [1] s 0` | `1` | `2` | `2` |
| `observe [1] [2] 0` | `0` | `1` | `2` |
| `observe [1] storedScale 0` | `∘ 0 0` | `∘ 1 1` | `∘ 2 0` |
| `observe run storedScale 0` | `0` | `2` | `2` |

In the [binary reading](foundation/TheoryOfN.lean#L19516) we vary one input at a time.
Reversing `⊙` passes all three tests at `0 0`, so the two orders agree
on every numeral pair. Change the starting point to `lift I` and the
third test places the tick on opposite sides of the lift.

In the [unary reading](foundation/TheoryOfN.lean#L19534) the last two branches compare
evolving the output of `l` with evolving its input. For fixed N rules,
if the outer observer `kira` sees agreement at one step, it sees agreement
for every step from that start. The last two rows show why the choice
of observer matters. `[1]` preserves both children of the sequence.
`run` executes it on `I`, losing where the two ticks were stored.
The [stronger result](foundation/TheoryOfN.lean#L19571) holds for any positive numeral
`m`. The sequences `∘ m m` and `∘ [2] m 0` store their ticks differently,
yet they act identically on every argument after any equal number of
additional steps.

### Source and unfolded form

The following expansions use the six operations.

| Retired spelling | Expansion using the six symbols |
| --- | --- |
| `⊤` | `⊙ ⊥ ⊥` |
| `† X` | `⊙ ⊥ X` |
| `→ X` | `⊙ τ ⊙ ⊥ ⊥ X` |

Internally, unfolding leaves six structural forms, `⊤ ⊥ ↑ → ∥ ∘`.
In [foundation/ToN.n](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n), `⊙ step lift` ticks the root of the lift, while
`τ lift` reaches the leaf inside it.


`N.uniformBasis` proves
minimality among subsets of the nine symbols for expressions on arbitrary
inputs. `N.structuralBasis` proves unique decomposition, and
`N.exactlyFunctors` identifies the three operations that distribute
over parallel branches in their first argument.
