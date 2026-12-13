# N

Choose one `.n` file to run. The emitter finds definitions throughout
the current directory and its subdirectories. You can inspect a mint's
unfolded form or emit its little-endian ARM64 instructions. The compiler
runs on Apple Silicon with macOS 13 or later.

N uses `𝒩` for [open mints](#minting-categories).
The six prefix operations describe structure (`⊥ ↑ ∥ ∘`) and dynamics
(`τ ⊙`). Closed mints still use a bare name followed by its expression,
as in [ToN.n](ToN.n).

```n
flip    ⊥
keep    ⊙ flip flip
lift    ↑ keep
step    τ keep
copy    ∥ keep keep
```

From the repository root, [build the project reader](#rebuild) using
an [installed release](#install-a-release) as the seed.

```sh
make -C bootstrap check
N="$HOME/Library/Caches/near-n/bootstrap/emit"
"$N" --explain stdlib/Natural.n +       # + l/0 m/0 = ⊙ l m
"$N" --unfold stdlib/Core.n keep      # ⊙ ⊥ ⊥
"$N" --unfold ToN.n                   # the default proof tree
"$N" bootstrap/Instructions.n RET | xxd -p   # c0035fd6
```

The compiler and theory share a [standard library](stdlib). All its
operators are ordinary mints. Each name in this project has one definition.
The reader still accepts open overloads in other projects.

| File | Operations | Meaning |
| --- | --- | --- |
| [Core](stdlib/Core.n) | `¬`, `Δ`, `·`, `∘₁` | Dual, supply one input twice, apply a unary rule, compose unary rules |
| [Logic](stdlib/Logic.n) | `against`, `⊕` | Test a rule against its input, XOR on bit leaves |
| [Natural](stdlib/Natural.n) | `0`…`10`, `+`, `≻`, `edge`, `1×`…`3×` | Tick numerals, binary addition, successor, adjacent stages and fixed scales |
| [Sequence](stdlib/Sequence.n) | `»`, `»₃`…`»₈` | Store actions in execution order |
| [Bits](stdlib/Bits.n) | `0₂`, `1₂`, `0₁₆`…`F₁₆`, `00₁₆`…`FF₁₆` | Binary digits, nibbles and bytes |

For example, [the theory](ToN.n#L246) builds two new scales and applies
their composition to one. Run `"$N" --unfold ToN.n scaleProbe` to get 42 ticks.

```n
𝒩 6× near       ∘₁ 2× 3× near
𝒩 7× near       + near 6× near
scaleProbe      ∘₁ 7× 6× 1
```

A closed `6` is a numeral. The open `6×` is a rule that scales a numeral.
The [product law](ToN.lean#L18511) takes two such rules and an input.
The same expression `⊙ l m` gives addition on natural chains and XOR
on bit leaves. The reader checks the input roles. The Lean proofs
[for naturals](ToN.lean#L18758) and [for bits](ToN.lean#L18209) establish
the two interpretations independently.

The mathematical discussion uses `⊤` for the positive leaf and `→` for a
root tick. The [Unfolder](#the-unfolder) prints both in six-symbol syntax.

## Theory of N · Working checklist

**Which properties determine N, and which follow once N is determined?**
The [finite case](ToN.lean#L6187) now has a complete answer within a
specified family of seven requirements. Three govern what an observer
can assert. Four govern how finite systems can change size. Together they
recover lossless decoding, even though none mentions a decoder.

An *observer* says what it can guarantee at each state. *Transport* is a
rule for moving from one state to another. We allow every predicate on
states as an observation. Two observers agree if they give the same
guarantees at every state.

**When is the checklist exhaustive?** Fix what counts as agreement and
exhibit one candidate that passes. Proving that all passing candidates
agree is [equivalent](ToN.lean#L3682) to proving that every property of
the example that respects that agreement carries over to every passing
candidate. For observers, the [exact test](ToN.lean#L4432) is whether all
allowed rules give the same reachable pairs of states.

**When is it minimal?** An *irredundant* selection fails if we remove
anything. A *shortest* selection uses the fewest entries among all
successful selections. A *least* selection is contained in every
successful selection. All three comparisons depend on what we count
as one entry.

| Property | Status | What it follows from or what remains to show |
| --- | --- | --- |
| [Soundness](ToN.lean#L3999) | Requirement | Every guarantee holds where it is given. |
| [Persistence](ToN.lean#L4000) | Requirement | Every guarantee survives each allowed move. |
| [Saturation](ToN.lean#L4368) | Requirement | Include every guarantee that any sound, persistent observer can give. |
| [Maximality](ToN.lean#L4371) | Equivalent | The three requirements together say that no sound, persistent observer can add a guarantee without giving one up. |
| [Existence and uniqueness](ToN.lean#L4029) | Derived | Fix transport. The three requirements guarantee a property exactly when it holds here and in every reachable state. This constructs one observer and determines all its answers. |
| [Observer minimality](ToN.lean#L4479) | Exact | Soundness and saturation are needed whenever a state exists. Persistence is needed exactly when some move changes state, even if reversible. |
| [Exhaustiveness](ToN.lean#L4432) | Equivalent | Given at least one allowed rule, all passing observers agree exactly when the rules agree on reachability. |
| [Uniqueness with unrestricted transport](ToN.lean#L4450) | Refuted | With two distinct states, allowing no moves and allowing every move give different guarantees. Both observers meet all three requirements. |
| [Expansion](ToN.lean#L6022) | Finite requirement | From size `n` it is possible to reach size `n+1`. The route may take several moves. |
| [Scaling](ToN.lean#L6023) | Finite requirement | Adjoining the same independent system of positive size to both sides preserves reachability. |
| [Cancellation](ToN.lean#L6024) | Finite requirement | If the enlarged comparison holds, it also holds after removing the common factor. |
| [Nontriviality](ToN.lean#L6025) | Finite requirement | At least one comparison between positive sizes must fail. |
| [Finite lossless representation](ToN.lean#L6056) | Equivalent | Together the four size rules are equivalent to allowing exactly those changes from A to B for which a partial decoder on B can recover every value of A. [Each rule is necessary](ToN.lean#L6103). |
| [Combined finite checklist](ToN.lean#L6214) | Minimal | [A solution exists](ToN.lean#L6180). Of 128 selections from the three observer and four size rules, only all seven force the correct guarantees for every finite size. [Their reachability is unique](ToN.lean#L6089). |
| [Infinite carriers](ToN.lean#L4113) | Open | A decoder [preserves all representable data](ToN.lean#L4131). What forces this comparison once states can be infinite? |
| [Strict growth](ToN.lean#L4241) | Derived | Under lossless representation, preserving every guarantee and gaining one is equivalent to B carrying A while A cannot carry B. |
| [Infinite extensibility](ToN.lean#L4254) | Derived | Add all predicates on A alongside A itself. [Diagonalization](ToN.lean#L4148) proves strict growth within the same universe. |
| [Universe lift](ToN.lean#L4278) | Derived | Pairing evidence with a type lets each inhabited side carry every type of the old universe. [No old type can do this](ToN.lean#L4178). An empty side stays empty. |
| [Erasure](ToN.lean#L5605) | Equivalent | A reading can be identified exactly when it agrees on all inputs merged into one output. [Constructing a total decoder](ToN.lean#L5625) also has to handle unused outputs. [Dropping a tag](ToN.lean#L5469) preserves the witness and loses the tag. |
| [Distinguishing states](ToN.lean#L5645) | Equivalent | Tests suffice for every projection exactly when they separate every pair. [Single-state tests](ToN.lean#L5672) may leave at most one state untested. |
| [Binary capacity](ToN.lean#L5778) | Exact | With unrestricted yes/no tests, `k` bits suffice for `n` states exactly when `n ≤ 2^k`. For six states the minimum falls from five single-state tests to three bits. |
| [Block size and bit rate](ToN.lean#L5876) | Derived | For blocks of length `q > 0`, `p` bits suffice exactly when `n^q ≤ 2^p`. These comparisons determine the worst-case rate log₂ n. [One block length and budget](ToN.lean#L5993) can test a given finite target against all source sizes. |
| [Reconstruction error](ToN.lean#L5532) | Derived | Under squared error, two merged readings `p, q` cost at least `(p − q)² / 2` in total. Their midpoint achieves the bound when it exists. |
| [Recovery of proportions](ToN.lean#L5577) | Derived | Merge two cells with positive masses `(p₁, p₂)` and `(q₁, q₂)` in two distributions. One split restores both exactly when `p₁q₂ = p₂q₁`. |
| [Relative entropy](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L418-L523) | Conditional | Given the [logarithm laws](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L238-L256), the archived proof derives the exact loss and a strict drop when the same cross products differ. |
| [Entropy of a merge](ToN.lean#L15146) | Exact for positive counts | For two pairs of counts `(m,n)` and `(a,b)`, merging the cells loses relative entropy exactly when `m b ≠ n a`. Comparing integer powers gives the strictness test without a logarithm. [Recovery](ToN.lean#L15169) is equivalent to a common split under the finite checklist. |
| [Gibbs inequality](ToN.lean#L15285) | Exact for finite positive counts | For histograms of equal total size, the likelihood under the observed proportions is maximal. Equality forces agreement in every cell. This recovers the [archived equality argument](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L397-L417). Deriving the choice of an entropy measure from the Compass alone remains open. |
| [Order of stages](ToN.lean#L4312) | Derived | Along a sequence that keeps every guarantee and gains one per step, permanent departure from stage `s` holds at `t` exactly when `s < t`. |
| [Elementary moves](ToN.lean#L4576) | Equivalent | With decidable equality an edge is forced exactly when its endpoints are distinct, reachable and have no third state between them. A [least set of moves](ToN.lean#L4593) exists precisely when these edges generate all reachability. |
| [One tick in N](ToN.lean#L4720) | Conditional | Allow all definable unary operations that preserve parallel and sequence. The moves `x → τ x` suffice to give the same guarantees, and every equivalent set of moves must include them. Under [broader growth rules](ToN.lean#L4734), advancing the root and advancing the leaves can both be irreducible. |
| [Settled questions](ToN.lean#L11770) | Equivalent | Let every leaf accept a common continuation, with its dual at negative leaves. A yes/no question is settled when all completions agree. Keeping every settled question settled is equivalent to narrowing the set of completions. |
| [Compass of Time](ToN.lean#L11808) | Exact in N | Among unary N expressions on arbitrary trees, the ones satisfying that law are exactly the powers of `τ`. The [only indivisible step](ToN.lean#L11824) is `τ`. This derives the [branch laws](ToN.lean#L11815) from an observation law. |
| [Strict advancement](ToN.lean#L13611) | Equivalent | On any orbit of `τ`, an FTN edge from `s` to `t` exists exactly when some bit open at `s` has settled by `t`. [Reflection](ToN.lean#L13621) still uses the original stage checks. |
| [Same futures](ToN.lean#L13677) | Exact | Two trees allow exactly the same completions iff they agree up to a simultaneous flip of the leaf signs. A [blank reference branch](ToN.lean#L13905) recovers the actual continuation, including its sign. |
| [Transport and advance](ToN.lean#L13691) | Exact | A map preserving the order of futures and advancing every input can only preserve the tree or flip all its signs. Every [fixed left action](ToN.lean#L13646) preserves and reflects the order. Only the [identity action](ToN.lean#L13707) also advances every input in the weak sense. |
| [Clock ambiguity](ToN.lean#L14190) | Two choices | A uniform right substitution producing one positive wire and an immediate successor at birth can insert a tick or a lift. [Exchanging them](ToN.lean#L14133) preserves the Compass. Only the tick is uniformly expressible on unknown N inputs. |
| [Recovering interaction](ToN.lean#L13968) | Conditional | A [shared continuation](ToN.lean#L13936) on sequence-free operators, an ordered law for composition and substitution of equal actions under lift, tick and parallel suffice. [Reversing sequences](ToN.lean#L14324) preserves the Compass and changes execution. |
| [One step in finite capacity](ToN.lean#L6075) | Derived | The least presentation of the four size rules has only `n → n+1`. The same [successor rule](ToN.lean#L4639) holds on the indices of any strict chain. |
| [Stable arithmetic](ToN.lean#L4380) | Derived | A state-independent truth is guaranteed everywhere. The fixed interpretation of arithmetic has this form. |
| [Staged judgments](ToN.lean#L3619) | Equivalent | For the earlier claim language, the [six requirements](ToN.lean#L3475) hold exactly when every judgment agrees with the reference. [Maximality with no self-certification](ToN.lean#L3649) gives the same answers. |
| [Staged minimality](ToN.lean#L3942) | Exact | Of [512 subsets of nine properties](ToN.lean#L3966), 36 suffice. The two irredundant selections are the old six and the [unique shortest four](ToN.lean#L3956). The four use soundness, persistence, no self-certification and [saturation over admissible rivals](ToN.lean#L3828). |
| [Consistency](ToN.lean#L3483) | Derived | In that language soundness excludes absurdity and `true = false` at every stage. |
| [Eventual completeness](ToN.lean#L3649) | Derived | In the same fragment, maximality under soundness, persistence and no self-certification gives eventual admission of each true claim. |
| [Self-certification](ToN.lean#L3576) | Conditional | Given persistence, no self-certification, growth at every step and stable arithmetic, a stage can certify exactly the earlier stages. [Matching this timing](ToN.lean#L4346) leaves the meaning of safety to be derived beyond the fragment. |
| [Non-explosion](ToN.lean#L3510) | Open | The fragment excludes at least one claim at every stage. How should derivations behave under contradictory premises? |
| [Structural forms and functors](ToN.lean#L693) | Conditional | Among the nine symbols, unique decomposition singles out the six forms. [Distribution over parallel branches](ToN.lean#L766) singles out the three operations. |
| [Alphabet minimality](ToN.lean#L1514) | Exact | Of 512 subsets of the nine symbols, 23 express all closed trees and 10 express every operation on unknown inputs. The latter have [two irredundant bases](ToN.lean#L1526). Only `⊥ ↑ ∥ ∘ τ ⊙` works in six symbols. |
| [Minimum under new mints](ToN.lean#L2045) | Exact | Even if each symbol names any composite N expression, generating every closed tree requires at least six distinct symbols. Three separate sources must introduce pile, parallel and tick. [Three more](ToN.lean#L2021) are needed to generate both signs and nested sequences without those features. [Both original bases attain six](ToN.lean#L2116). |
| [Minting categories](#minting-categories) | Supported | A closed declaration has zero open inputs. Use `𝒩` to leave categories or rules open. [Substitution](ToN.lean#L15406) preserves the chosen alphabet. Declaring a name takes no time step. |
| [Open mints and fixed actions](ToN.lean#L16252) | Separation proved | `edge` is a fixed left action. For any unary rule `kira`, two sequences distinguish `against kira` from every fixed left action. [One input cannot do this uniformly](ToN.lean#L16281). |
| [Scope of evolution](ToN.lean#L16339) | Exact for two groupings | Reassociating a sequence preserves its action through every global tick. [One local tick](ToN.lean#L16350) on the inner block distinguishes the groupings on every input. |
| [Root selection](#selecting-a-root) | Proved after binding | Each set of roots has a [least dependency closure](ToN.lean#L16921). [Combining requests](ToN.lean#L16932) takes the union of their slices. [Replay](ToN.lean#L16947) preserves every reachable result for fixed, acyclic recipes. |
| [Project discovery](bootstrap/Project.n) | Implemented | Index visible source files once per invocation. Follow each referenced name across all its definitions. Check for cycles among the reached declarations. |
| [Stable binding](#selecting-a-root) | Open | A new global name can change the parameter count of an existing rule. How can a reader expose that change or prevent it without requiring imports? |
| [Dependency order](ToN.lean#L17005) | Exact | A dependency graph admits a strict Compass assignment exactly when natural numbers can rank its edges. [Replay](ToN.lean#L17018) then gives the same answers for fixed recipes. |
| [Reversing evolution](ToN.lean#L17082) | Derived | Every finite tree has a unique origin and count of pure `τ` steps. [An external decoder exists](ToN.lean#L17135). A fixed unary expression in the current language cannot undo every tick. |
| [When pasts meet](ToN.lean#L17310) | Exact | Two incomparable Compass predecessors exist exactly when the result is a graft of a self-dual continuation onto a prefix with at least two leaves. |
| [What crosses a boundary](ToN.lean#L16860) | Separation proved | Every definable unary context preserves equality of the final actions of the two sequence groupings. Yet the stored groupings have [no common Compass future](ToN.lean#L16883). Keep the tree available. |
| [Elapsed time](ToN.lean#L16422) | Exact for calibrated translations | Within `Travel`, a move from X to Y obeys the Compass exactly when Y is X advanced by `height Y − height X`. For an [atomic move](ToN.lean#L16434), this determines the result even when two readings agree. |
| [Time and ambiguity](ToN.lean#L16707) | Exact for globally causal unary readings | Two such readings agree at any one input exactly when they have the same duration. [Checking a single transition](ToN.lean#L16746) can leave incompatible outputs with equal height and tick count. |
| [Two observations](ToN.lean#L16622) | Exact on one orbit | Compare fixed N expressions at X and τ X. Equal unfolded outputs at both imply equality at every later point on that orbit. [Two calls on keep](ToN.lean#L16639) suffice to compare the actions of globally evolving operators on all inputs. |
| [Independent clocks](ToN.lean#L18926) | Exact for fixed expressions | Given `d` input trees, compare the full output at the starting point and after advancing each input once on its own. Those `d+1` comparisons determine agreement for all independent forward advances from that starting point. |
| [Comparing two rules](ToN.lean#L19006) | Sharp for two numeral inputs | On all pairs of numerals, the three comparisons at (0,0), (1,0) and (0,1) suffice. [Any two fixed pairs](ToN.lean#L19045) can miss a difference even when both rules use both inputs and always return numerals. |
| [Observing execution](ToN.lean#L19147) | Counterexample | Two different stored sequences [give the same result](#one-probe-with-two-readings) on every argument, even after any number of common forward steps. |
| Generic and dependent types | Open | Which generic rules follow from constraints on parameter roles? When can the permitted inputs or output type depend on the value of another input? Determine which dependencies require explicit evidence. |
| [A single addition test](ToN.lean#L18708) | Exact with both inputs active | For a fixed expression with a surviving path from each input, the full tree at (1,1) is the numeral two iff the expression adds every pair of naturals. [Ignoring an operand](ToN.lean#L18766) invalidates the test. |
| [Arithmetic on tick numerals](ToN.lean#L18463) | Exact | Fixed expressions on two categories realize exactly the functions `c + l·m + r·n` with natural coefficients. [Both paths active](ToN.lean#L18722) forces positive slopes. [Multiplying two unrestricted numeral inputs](ToN.lean#L18383) is impossible in this fragment. |
| [Unique readings](ToN.lean#L17781) | Exact after binding | Given a constant and a binary operation, all complete closed readings are unique iff any two distinct usable readings of one symbol eventually demand incompatible rule arities on the same token. [One declaration](ToN.lean#L17379) can still give distinct outputs. |
| [Parameter roles](ToN.lean#L15441) | Exact for two bodies | The body of `Δ` forces one binary rule and one category. [`exchange`](ToN.lean#L15455) admits exactly two assignments of arities. Infer roles from use and retain alternatives until the call supplies more information. |
| [Shared bindings](ToN.lean#L15926) | Derived | Within a use of a structural pattern, repeated occurrences of one parameter share a choice. Resolving copies independently adds outcomes whenever two distinct input trees are available and both positions are used. |
| [Output constraints](ToN.lean#L15905) | Exact for structural patterns | Given the pattern, a matching full output determines every input it uses. For `⊙`, [fixing the left side](ToN.lean#L12107) determines the right side from a matching output. [Recovering an unknown action](ToN.lean#L15813) has a different condition. |
| [Rule recovery](ToN.lean#L16188) | Exact within a fragment | Two chosen examples identify any structural assembly of [ten pieces](ToN.lean#L16072) and their duals. [One cannot suffice](ToN.lean#L16213). A [nested interaction](ToN.lean#L16237) agrees on both examples and disagrees elsewhere. |
| [Instruction boundaries](#instruction-boundary) | Exact for two readings | In the [sequence width model](ToN.lean#L16681), both old parses of `run word A B C D E` emit exactly when all five arguments are whole instruction blocks. |
| Input and output laws | Open | When can input roles, output shape and a temporal law determine a unique result while leaving the reading ambiguous? Identify where explicit premises are necessary, as in [addition on numeral chains](ToN.lean#L8040). |
| Rules as outputs | Open | Could `Δ +` itself yield the unary rule currently written as `𝒩 2× near    Δ + near`? Specify how to distinguish a deliberately open result from a missing argument. |
| [Inference diagnostics](#explaining-a-mint) | Implemented in part | Inspect each surviving signature and the rules passed in its body. Locate errors and show two witnesses for a closed ambiguity. Explaining rejected constraints and solving backwards from a desired output remain open. |
| Comparing constructions | Planned | Show a distinguishing input when available. Report redundant constructions only with a stated equality and proof scope. [Equal immediate actions](ToN.lean#L13819) can diverge after evolution. |
| Exploration in N | Goal | Write examples and inspect inferences directly in `.n`. Reproduce the [`Δ` and `exchange` experiments](#minting-categories) there, then check the general laws independently in Lean. |
| [The four shared forms](ToN.lean#L1711) | Exact | The two bases share `⊥ ↑ ∥ ∘`. The omitted forms `⊤ →` are precisely the possible outer forms of [trees that can be substituted at every leaf of an unknown input by a single N expression](ToN.lean#L1688). The only [shortest path](ToN.lean#L1736) keeping six of the nine symbols and all closed trees replaces `⊤` with `⊙` first, then `→` with `τ`. |
| [Four profiles](ToN.lean#L10350) | Conditional | A [yes/no test](ToN.lean#L10213) ignores evolution, takes OR under superposition and reads each fork from the two branch answers, with either positive answer visible. All such tests agree on two trees exactly when the trees agree on the presence of pile and parallel. [All four combinations occur](ToN.lean#L10284). |
| [Clock measurements](ToN.lean#L13549) | Exact | Run the tree on `⊤`. Compare ticking once at the root with ticking at every leaf. Does the order matter on any individual path? Are there more ticks overall at the leaves? These answers [detect pile and parallel](ToN.lean#L13508) and recover every presence test. |
| [Sequence test](ToN.lean#L13846) | Exact | Move a tick across execution on `⊤`. The count increases exactly when a sequence occurs somewhere. [All eight combinations](ToN.lean#L13853) of lift, parallel and sequence occur. The first two readings describe shell content. The third detects stored composition. |
| [The two leaves](ToN.lean#L13866) | Exact | The reversible actions that pass the sequence test without extra ticks come from exactly `⊤` and `⊥`. Only [the latter](ToN.lean#L13881) changes its argument for at least one input. |
| [Recovering the four profiles](ToN.lean#L14694) | Conditional | The [local observation laws](ToN.lean#L14593) recover the same four profiles without assuming an interaction operation in the tests. [A recoding](ToN.lean#L14571) preserves the Compass, both tick positions and every encoded history while changing the profile classification on other trees. |
| [Interaction on histories](ToN.lean#L14924) | Exact | On positive histories, preserving the starting history and both clock observations on each incoming shell forces concatenation. A [counterexample](ToN.lean#L14916) preserves the vacuum clock and all whole-history profiles while changing a new shell. |
| [Particle history](ToN.lean#L10391) | Construction | The [archived particle](https://github.com/near-research-org/N/blob/699e1401a7683791311d7cc591a3f38ab39a5ebc/stdlib/ToN.bend#L1-L14) nests four kinds of shell above Birth. One encoding retains each shell and the terminal sign. [Evolution](ToN.lean#L10410) appends an empty shell. [Superposition](ToN.lean#L10426) concatenates histories. [The four profiles](ToN.lean#L10450) forget order and sign. The old names label whole shells. A shell can contain several structural forms. |
| [Sign and polarity](ToN.lean#L10534) | Exact | Of the involutions that preserve both branch operations and commute with every left action, only flipping every leaf sign moves anything. [Polarity](ToN.lean#L11010) also reverses sequences, so it cannot play the central sign on all trees. |
| [Naming the shells](ToN.lean#L11056) | Conditional | A [reading](ToN.lean#L10877) detects a vector and a spinor, separates all four profiles and respects the sign. [Both assignments](ToN.lean#L10963) work until we require recovery of [signed motion](ToN.lean#L11053) on chains. Then pile detects the spinor and parallel detects the vector. [Such a reading exists](ToN.lean#L11085). |
| [Coupled shell](ToN.lean#L10985) | Derived | The product of the vector and spinor is nonzero exactly when both features occur. It is perpendicular to the spinor, so it contributes zero to the instantaneous change of squared length. |
| [Shell vocabulary](ToN.lean#L11219) | Minimal | With empty input available, a snapshot needs two features. Given `τ` and `⊙`, [three constants suffice](ToN.lean#L11373) for all signed histories and [three are necessary](ToN.lean#L11350). With only `⊙`, [four suffice](ToN.lean#L11422) and [four are necessary](ToN.lean#L11451). |
| [Finished steps](ToN.lean#L11344) | Exact | If every constant must already be a finished history, `τ` and `⊙` require the negative empty history and a one-step history of each nonempty profile. Combining two finished steps cannot recover a single coupled step. |
| [One shell rule](ToN.lean#L11861) | Least | On histories with fixed sign, the settled-question order is exactly [prefix extension](ToN.lean#L11619). Every set of moves giving this order must allow each of the [four one-shell extensions](ToN.lean#L11694) from every prefix. [Without fresh input](ToN.lean#L13372), a uniformly causal N step can append only vacuum. |
| [Remaining choices](ToN.lean#L13344) | Exact | At a fixed horizon and sign, an allowed extension is elementary iff the optimal remaining budget falls by two bits. [Unknown sign](ToN.lean#L12040) costs one additional bit overall. [Depth alone](ToN.lean#L11698) cannot certify an extension. |
| [Profile erasure](ToN.lean#L12247) | Exact | A known left action [retains its full input](ToN.lean#L12107). Looking only at the two features can hide zero, one or two bits. [Two tests](ToN.lean#L12160) determine recoverability. [No single totally ordered scale](ToN.lean#L12168) can. |
| [A single construction rule](ToN.lean#L1805) | Scope | One rule applies a chosen operation to already constructed arguments. The [six-symbol minimum](ToN.lean#L2045) counts choices of operation. [Any finite set of fixed inputs](ToN.lean#L10494) still misses some N trees if we allow all nine operations except forming a new sequence. |
| [Recovering arguments](ToN.lean#L2166) | Incompatible | Even with arbitrary N mints, if every operation lets us recover all its arguments, no expression can implement `X ↦ ⊙ X ⊤`. That operation identifies `⊤` with `∘ ⊤ ⊤` but distinguishes `⊤` from `⊥`. |
| [One test tree](ToN.lean#L1549) | Shortest | Producing `→ ↑ ∥ ⊤ ∘ ⊤ ⊥` suffices to establish closed expressiveness. [Withhold the primitive →](ToN.lean#L1552) and the same test establishes uniform expressiveness. Seven nodes are minimal for [closed](ToN.lean#L1628) and [uniform](ToN.lean#L1658) tests. |
| [Parallel as a uniform Chu tensor](ToN.lean#L2506) | Refuted | This interpretation fails if it also preserves truth and polarity. |
| [Quaternionic dimension](ToN.lean#L7836) | Conditional | In the Cayley–Dickson tower with `4 ≠ 0`, only two of 64 subsets of the six signed tests isolate quaternions. Noncommutativity and associativity suffice. For octonions the minimal pair is nonassociativity and norm composition. What forces the tower? |
| [Norm composition](ToN.lean#L7708) | Exact | Under the scalar laws, squared norm is multiplicative precisely at levels 0–3 or when `4 = 0`. [Arithmetic modulo four](ToN.lean#L7754) realizes the latter case at every level. |
| [Hurwitz integers](ToN.lean#L8891) | Exact | For rational quaternions, test whether squared lengths at `q, q+1, q+i, q+j, q+k` are integers. Any four suffice, no three do. Six of 32 selections work. |
| [Hurwitz units](ToN.lean#L10676) | Exact | The 24 units form [12 antipodal pairs](ToN.lean#L10656), four integral and eight half-integral. [Even and odd functions](ToN.lean#L10742) each have one free integer per pair. Both use all 12 pairs. |
| [Cycling the axes](ToN.lean#L8631) | Derived | The [earlier characterization](ToN.lean#L8461) assumed a unit cycling the axes. The largest family passing the squared-length tests contains such a unit automatically. |
| [Geometry and time](ToN.lean#L8330) | Conditional | Quaternion coordinates split uniquely into a scalar and three vector components. [Order of interaction](ToN.lean#L9983) gives a transverse displacement for faithful readings of signed chains. Their physical interpretation remains open. |
| [Two ends of a tick](ToN.lean#L11173) | Derived | The difference `Lq − qR` transforms consistently for all 24 Hurwitz units when a change of frame acts on the corresponding end. [Locking the axes together](ToN.lean#L11189) fails for a one-sided change by `i`. |
| [Archived Compass](ToN.lean#L10773) | Partial | The [geometric split](https://github.com/near-research-org/N/blob/b869902dd743bae57791d39a88183ceb8dfa7001/ToN/Kernel/Time.lean#L117-L119) follows from multiplication. The [archived inference rule](https://github.com/near-research-org/N/blob/2a693e0c80fbcd11593fd602998ec4fb11578f52/kernel/hurwitz_omega.bend#L2954-L2967) generalizes over instances. The [monotone potential](https://github.com/near-research-org/N/blob/2a693e0c80fbcd11593fd602998ec4fb11578f52/kernel/equidynamics.bend#L31-L45) was supplied separately. A [tick](ToN.lean#L10849) multiplies squared length by five in the current faithful example. |
| [Two clock positions](ToN.lean#L12579) | Conditional | Take composites of one-sided substitutions that preserve empty positive content at birth and have a positive tick count doubling on the second application. The only irreducible motions are root and leaf ticks. [Only the leaf tick](ToN.lean#L13310) preserves every settled question. |
| [Interaction law](ToN.lean#L12855) | Conditional | Integer bilinearity and covariance under all 24 Hurwitz units force `F(v,q) = (vq)c`. [A nonzero coefficient](ToN.lean#L13571) gives a response exactly when both clock tests fire. [Zero radial work](ToN.lean#L12886) is equivalent to compatibility with independent right multiplication. |
| [Energy direction](ToN.lean#L12988) | Underdetermined | Adding a drift compatible with both actions gives `−γq + c·vq` for scalar coefficients under right independence. [Every integer pair](ToN.lean#L12999) is possible. Symmetry leaves the sign of damping free. |
| [Losing the order](ToN.lean#L13111) | Exact | If the two tick results are averaged, their common squared length splits into squared length of the mean and squared half-difference. This loss is [positive exactly on paths with pile](ToN.lean#L13167). The discarded term is the [unique optimal drive](ToN.lean#L13247) for alignment gain minus squared effort. |
| [Reversal of signed chains](ToN.lean#L10052) | Derived | [Substitute the same single tick on opposite sides](ToN.lean#L1681) to get `→` and `τ`. Reversing the unary nodes while keeping the sign exchanges them and [reverses the order of superposition](ToN.lean#L10045). |
| [Mirror plane](ToN.lean#L10136) | Derived | For any faithful integer quaternion reading with letters A and B, reversal reflects across the plane normal to AB − BA in the vector part. [Palindromes lie exactly on the plane](ToN.lean#L10168). In the [current coordinates](ToN.lean#L10028) only the k component changes sign. |
| [Mirror on all trees](ToN.lean#L1744) | Refuted | Exchanging the ends cannot preserve parallel branching. Even without that condition, no bijection reverses [superposition](ToN.lean#L1756) or [structural substitution](ToN.lean#L1777) on all trees. |
| [Verifier agreement](ToN.lean#L9341) | Conditional | All [checked verifiers](ToN.lean#L9290) agree on the specified observations. The checks already require six codes, strict stage comparison and the quaternion operations. |
| [Closure under interaction](ToN.lean#L4120) | Partial | Decoders compose. Which other interactions must preserve the guarantees? |
| [Constructivity](ToN.lean#L3491) | Partial | The fragment converts evidence of truth into derivations. Effective proof search remains open. |
| [Axiom dependencies](ToN.lean#L16245) | Checked | Lean reports no axiom dependencies for the audited results. Their explicit hypotheses still matter. |
| Universality | Open | Which other theories must N represent, and what must the representation preserve? |
| Self-description | Open | Can N express its own judgments and checking rules faithfully? |
| Computational universality | Open | Exhibit a faithful simulation of a universal computation model. |
| [Theory of N](ToN.lean#L15311) | Open | [The current theorem](ToN.lean#L15365) assembles results about the chosen model. Can one set of requirements force the observational, mathematical and geometric results together? |

**How to read the six symbols.** A complete expression unfolds into
one [category](ToN.lean#L42). Any category can act on an input. The
first four rows describe structure. The last two describe dynamics.

| Symbol | Working name | What it does |
|---|---|---|
| `⊥` | Negative leaf | Acting on a tree exchanges its signs and reverses its sequences. |
| `↑ A` | Lift | Wraps A in one layer. Acting with the result keeps that layer around the output. |
| `∥ A B` | Parallel | Keeps two branches. Both receive the same input when the pair acts. |
| `∘ A B` | Sequence | Stores two branches. When run, B acts first and A acts on its result. |
| `τ A` | Evolution | Adds one tick to every leaf of A while retaining stored sequences. |
| `⊙ A X` | Interaction | Runs A on X. This is the operation called superposition. |

**Inference.** The [Compass of Time](ToN.lean#L11770) says that an
advance must keep settled questions settled.

<a id="minting-categories"></a>
**Minting categories.** A closed mint such as `copy` takes no parameters,
yet the category it names can act on another category. Start an open
mint with `𝒩`, then give its name, parameters and prefix expression.

```n
flip                  ⊥
keep                  ⊙ flip flip
copy                  ∥ keep keep

𝒩 pair near           ∥ near near
𝒩 + m near            ⊙ m near
𝒩 Δ kira near         kira near near
𝒩 exchange kira l m   ∥ kira l m kira m l

𝒩 join near           ↑ near
𝒩 join l m            ∘ m l

copies                Δ ∥ keep
lifted                join keep
stored                Δ join keep
branches              exchange ∘ keep flip
nested                exchange ↑ keep τ
```

The first known symbol or repeated parameter starts the body. Parameter
names such as `l`, `near`, `m` and `kira` must be fresh and each must occur
in the body. Their spelling carries no type. The reader infers each
parameter's rank from all its uses. Rank zero takes a category. Rank
`k > 0` takes a primitive or a resolved rule with `k` category arguments.

The two definitions of `join` share a name. In `lifted` there is only
one argument. In `stored`, `Δ` requires a binary rule for `kira`, so it
selects the second definition. A single body can also admit two readings.
In `branches`, `m` is a category. In `nested`, `m` is a unary rule.

Closed names are unique. Earlier native emitters permitted rebinding
a closed name. Give each step its own name when migrating such files.
Only open mints can share a name, and each closed mint must have exactly
one complete reading. The reader rejects ambiguity even if two readings
unfold identically. Neither declaration order nor expected output breaks
a tie. For example,
the two branches of `pair near` must agree. A future diagnostic could
explain why an expected `∥ keep flip` has no solution.

<a id="selecting-a-root"></a>
**What does a file select?** Run `"$N" --unfold FILE.n` from the
project root. The last closed mint in that file is the default.
Add a name to select a different closed mint declared there. Omit
`--unfold` for machine code. Each file can serve as an entry point
and contribute definitions to other entries.

Try these files in a fresh directory. Run `"$N" --unfold demo.n`.

```n
# values.n
𝒩 + l m             ⊙ l m
six                 Δ + three
three               τ τ τ zero
zero                ⊙ ⊥ ⊥
```

```n
# rules.n
𝒩 Δ kira near       kira near near
seven               + six τ zero
```

```n
# demo.n
answer              ∥ six seven
```

`values.n` needs `Δ` from `rules.n`, which in turn needs `six`.
The definitions have a finite order even though the files refer to
each other. The result pairs six ticks with seven.

[Discovery](bootstrap/Files.n) visits regular `.n` files recursively
under the working directory, skipping hidden names and symlinks.
Folders carry no namespace. There are no imports or exports.
[Resolution](bootstrap/Project.n) indexes the lines, then follows every
declaration of each referenced name before choosing a reading. A cycle
in that search fails even when a later check might discard one overload.
An unrelated cycle or unknown reference in an unused body stays out of
the result. File access and tokenization still cover the whole project.
The [Lean reader](ToN.lean#L2268) takes every declaration in `ToN.n` and `stdlib/*.n` as
a root so that each proof can refer to its own examples.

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
Keep parameter names fresh across the project. With the first file named
`example.n`, run `"$N" --explain example.n f` before and after the change.
The first line reads `f x/0 y/1 = y x`. The second reads `f x/0 = y y x`.

**What information does unfolding keep?** Compare `evolveLift` and
[`forkInside`](ToN.n#L557). Their full trees are identical. Only the
second depends on `forkDeep`. A linear representation can store the entire
finite tree. Recovering the original web also requires the references
between mints.

**Is unfolding a rewind?** Looking up a definition follows a dependency
backwards. That edge need not be a tick. For example, an alias introduces
a dependency and leaves the entire tree unchanged. When each dependency
really is strictly earlier, edge count decreases along the search and
rules out a cycle. This alone says nothing about whether a computation
with no final state is contradictory.

Compare [two paths to the same result](ToN.n#L564).

```n
pastCopy     ⊙ copy selfDual
pastLeaves   ⊙ leaves selfDual
```

`copy` repeats its input. `leaves` pairs the input with its dual.
Here `selfDual` is unchanged by polarity, so the result cannot tell
us which path was taken. [Lean proves](ToN.lean#L17310) the general
criterion using grafts. A graft replaces leaves while preserving the
stored tree. An interaction can also execute a stored sequence.

**What does an open mint buy us?** Compare two definitions from
[Natural.n](stdlib/Natural.n) and [Logic.n](stdlib/Logic.n).

```n
𝒩 edge near           ⊙ successorPair near
𝒩 against kira near   ⊙ near kira near
```

For `edge`, the same category acts on every input. For `against`, the
input acts on what `kira` returns for that very input. Take the two
sequences [`ordered` and `opposite`](ToN.n#L472). Any fixed left action
on these two sequences gives results with the same outer form. Running
the sequences themselves always gives a lift for the first and a tick
for the second, whatever `kira` returns. [Lean checks this distinction
on the source declarations](ToN.lean#L16265).

**In the emitter**, [`move`](bootstrap/Instructions.n#L52) takes destination
and source in ARM64 order. [`»`](stdlib/Sequence.n) takes two actions in
execution order. Its longer forms each add one input. Eight is the largest
block used here. The reader infers arities from use.

```n
MOV        move X0 X1
callX16    »₃ enter BLR leave
```

<a id="instruction-boundary"></a>
**Where does an instruction end?** The old expression
`run word A B C D E` could consume four bytes or a high half and two
bytes. Both readings could even emit [different programs](ToN.lean#L16681).
The library now spells the two choices separately.

```n
program     » word 94₁₆ 00₁₆ 00₁₆ 02₁₆ RET
same        » opcode blAhead 00₁₆ 02₁₆ RET
```

Both give `02000094c0035fd6`. The difference is in the inputs to
`word` and `opcode`. No expected output or implicit grouping is required.

**Can a single definition still be ambiguous?** In
[these declarations](ToN.n#L571), two middle parameters can exchange roles.

```n
𝒩 straight kira l m near   kira l m near
𝒩 crossed kira l m near    kira m l near
```

For `crossed ∥ ↑ ⊥ ↑ ⊥`, one reading passes `↑` as the first middle
argument and `⊥` as the second. The other passes `↑ ⊥` and `↑`.
[The results](ToN.lean#L17379) are `∥ ⊥ ↑ ↑ ⊥` and `∥ ↑ ↑ ⊥ ⊥`.
Using `straight` gives the same output on both readings. Either way,
a closed mint needs a single reading.

**What does a line capture about time?** A line gives an expression a
name. That lets us choose what evolves together. In the [N experiment](ToN.n#L540),
choose either `» A »₃ B C D` or `»₃ A » B C D`. Use `keep` for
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
𝒩 clockInside near  τ ⊙ keep near
𝒩 clockOutside near ⊙ step near
```

Both give the successor on every natural. On `lift`, one tick appears
inside the lift and the other outside it. If the operation must be a
single Compass advance, only the inside result qualifies. This is a
[mathematical selection rule](ToN.lean#L16434).

For a fixed interpretation, [two observations](ToN.lean#L16614) have a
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

At `keep`, the first ticks inside the lift and the second ticks outside.
On every input free of stored sequences, both pass the Compass, both
increase height by one and both have equal tick counts. Their [possible
futures are disjoint](ToN.lean#L16759). Requiring the intermediate
state `τ X` [selects the second](ToN.lean#L16769). A new fork can still
occur [after any number of shared ticks](ToN.lean#L16780).

The stronger condition that a unary N expression advance or preserve
**every** input forces a [fixed number of leaf ticks](ToN.lean#L16697).
Every duration is possible. Specifying the duration then determines
the output, even if several expressions produce it.

**When are structure and dynamics the same?** For any tree A, compare
`τ A` with `⊙ A ○`, where `○` is one empty step. [They agree exactly
when A contains no sequence](ToN.lean#L13805). Both readings use the same
continuation. Interaction executes the stored sequences first.

**Identity is a behavior.** In the [archived category laws](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Category.lean#L50-L63)
identity leaves its input unchanged. Both `⊤` and `∘ ⊤ ⊤` do this. Evolve
each and run on `⊤`. The first gives one tick, the second gives two.
[Only the bare positive leaf](ToN.lean#L13819) agrees with the identity
both now and after advancing both operators once.

**Where the two sixes meet.** Starting with `⊥ ↑ ∥ ∘ τ ⊙`, recover
`⊤` as `⊙ ⊥ ⊥`. Then `τ ⊤` gives one tick, and applying that tree to
`X` gives `→ X`. On `↑ ⊤`, the [two orders](ToN.lean#L9240) give
`(1, 2, 2, −4)` and `(1, 2, 2, 4)`. The reflection exchanges these
two results. It leaves the sign at the end of the chain intact.

**What picks the names?** The [archived action](https://github.com/near-research-org/N/blob/d4e78893189ce382d2a8e71368f5d689bd219638/world_model/lib/discrete_quantum_numbers.n#L159-L165)
sends a vector `v` to `u v ū` and a spinor `q` to `u q`. Replacing `u`
by `−u` [leaves the first unchanged and negates the second](ToN.lean#L10807).
For `↑ ⊤` and `↑ ⊥` the [differences between the two tick orders](ToN.lean#L11132)
are `−8k` and `+8k`. Any reading that recovers that difference has to
distinguish the two inputs. Only its spinor component can do so.

**What carries the history?** The same two flags, `unit` and `half`,
appeared under [Hurwitz](https://github.com/near-research-org/N/blob/b962964e8d02fe1550724e931cd0c04f08187d88/stdlib/ToN.bend#L3-L5),
[Spacetime](https://github.com/near-research-org/N/blob/8b2adfcdaedb5aba71903b37a015fff21a89d349/stdlib/ToN.bend#L3-L5)
and [Particle](https://github.com/near-research-org/N/blob/487ee2769c06789f0f28f1f1e4106430ad16541a/stdlib/ToN.bend#L1-L3).
After [four named shells](https://github.com/near-research-org/N/blob/b9f3245a32ed27672ee8a8bb2ad2106fe18bd547/stdlib/ToN.bend#L1-L6)
replaced the flags, a [signed leaf carried a whole history](https://github.com/near-research-org/N/blob/699e1401a7683791311d7cc591a3f38ab39a5ebc/stdlib/ToN.bend#L1-L14).
Today the [physical reading](ToN.lean#L13564) requires recovery of signed
motion. Identifying a particular particle would require explaining its
observable behavior over time.

**Where does the fourth quaternion direction appear?** On a signed
chain, take `lift` as i and `step` as j. Then `evolveLift` gives ij = k,
while `tickLift` gives ji = −k. The [archived photon calculation](https://github.com/near-research-org/N/blob/d4e78893189ce382d2a8e71368f5d689bd219638/world_model/lib/photon.n#L87-L95)
extracts k as (ij − ji)/2. In the [faithful chain reading](ToN.lean#L9240)
the same two orders differ by 8k.

Two bits can label either the four [shell profiles](ToN.lean#L10219)
or the four [quaternion axes up to sign](ToN.n#L293). Their products
differ. [Presence combines by OR](ToN.lean#L10254), so combining a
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

**One step or two?** In the [N examples](ToN.n#L501), `○` is one empty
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
[Lean distinguishes all three trees](ToN.lean#L13402). The choice to
put the pile outside the fork in `coupled` is a convention. The history
fragment permits [only identical branches](ToN.lean#L11523) and contains
no sequences, so the six-symbol minimum for all of N still applies.

**Why a direction emerges.** A root tick puts a new step before existing
work. A leaf tick extends the work already there. On `ψ` the distinction
is visible with [three small programs](ToN.lean#L13411).

```sh
"$N" --unfold ToN.n atRoot   # ⊙ τ ⊙ ⊥ ⊥ ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
"$N" --unfold ToN.n atLeaves      # ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
"$N" --unfold ToN.n nextVacuum    # ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
```

Ask whether the completed tree is exactly `→ ↑ → ⊤`. For `ψ` the
answer is settled. Every completion starts with `↑`, so the answer is
no. A root tick reopens the question because the final leaf can now
be `⊤` or `⊥`. A leaf tick keeps it settled. On a
history, [right action by the vacuum](ToN.lean#L11391) already computes
this leaf tick. On general N trees, `⊙` executes sequences while `τ`
preserves them.

For a concrete information budget, leave three positions in a history
with a known sign. There are 64 possible completions. Committing one
shell leaves 16, reducing the optimal budget from six bits to four.
This counts alternatives at a fixed horizon. The stored history itself
[can still be recovered](ToN.lean#L12096). In the quaternion reading,
averaging the two orders for `↑ ⊤` instead gives [25 = 9 + 16](ToN.lean#L13174)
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

Run `lean -DwarningAsError=true ToN.lean` with Lean 4.34.1 to check the
local theorems. The graph counts above are a separate calculation.

## Install a release

Use the GitHub CLI signed in to an account with access to this repository.
Run from the repository root.

```sh
make -C bootstrap install VERSION=n-v0.6.0
```

The installer checks the release checksum and code
signature. It keeps each version under `~/.local/share/near-n/` and points
`~/.local/bin/emit` at the selected version. Omit `VERSION` for the latest
emitter release or specify an older tag to switch back.

## Rebuild

With the Xcode Command Line Tools and N v0.4.0 or later installed, run either
command from the repository root.

```sh
make -C bootstrap check

# Use an older installed release without switching the active version.
make -C bootstrap check SEED="$HOME/.local/share/near-n/n-v0.4.0/emit-macos-arm64"
```

The first build feeds the installed emitter one ordered stream for
compatibility with v0.4.x. Each new generation then reads the project
directly, once with the default entry and once with explicit `Emit`.
Clang assembles a short entry point and a branch table for libSystem
I/O, directory traversal and memory allocation. Apple's linker builds
the Mach-O executable and adds an ad hoc signature.

The check compares three instruction streams and three executables byte
for byte, then unfolds and re-emits the compiler. It also tests multi-file
resolution, ambiguity, cycles, and emission through a small entry file.
Output goes to `~/Library/Caches/near-n/bootstrap/` unless you set `OUT`.
The active release stays in place. CI verifies the seed against the pinned
SHA-256 of the `n-v0.5.0` release.

## Explaining a mint

Inspect an open rule without choosing any inputs. A parameter marked
`/0` takes a category. A positive rank takes a rule with that many
category inputs. In the body a suffix marks where a rule is passed as
an argument. The suffixes and equals sign are diagnostic text.

```sh
emit --explain stdlib/Core.n Δ
# Δ kira/2 near/0 = kira near near

emit --explain ToN.n apart
# apart near/0 = crossed ∥/2 ↑ near ↑/1 near
# apart near/0 = crossed ∥/2 ↑/1 near ↑ near
```

The parameter lists agree. In one reading the second `↑` is the
unary argument. In the other the first `↑` is. Each line comes from
one complete reading retained by the [compiler](bootstrap/Explain.n).
There is no priority between readings. Two different paths can print
the same line if the difference is inside a referenced definition.

On a closed name, `--explain` prints its name and unfolded tree.
For a failed closed ambiguity it reports the source location and
shows two candidate readings of a referenced rule on stderr. For example,
in a fresh directory create `demo.n` with these lines.

```n
𝒩 swap kira l m near   kira m l near
use                    swap ∥ ↑ ⊥ ↑ ⊥
```

```sh
emit --explain demo.n
# ./demo.n:2: ambiguous mint: use
# swap kira/2 l/0 m/1 near/0 = kira m l near
# swap kira/2 l/1 m/0 near/0 = kira m l near
```

The command exits with status 1 and leaves stdout empty. Give
`↑ ⊥` a name and use it where you want a single category. For example,
`pair ↑ ⊥` followed by `use swap ∥ pair ↑ ⊥` selects the first signature.

### One probe with two readings

The [same line](ToN.n#L581) lets you test a binary rule or move a tick
across a unary rule. Each call below fixes the roles of its arguments.

```n
𝒩 observe kira l m   ∥ kira l m ∥ kira τ l m kira l τ m
```

Run `emit --explain ToN.n observe` to see both signatures.

| Call | First branch | Second branch | Third branch |
| --- | --- | --- | --- |
| `observe ⊙ 0 0` | `0` | `1` | `1` |
| `observe 1× ≻ 0` | `1` | `2` | `2` |
| `observe 1× 2× 0` | `0` | `1` | `2` |
| `observe 1× storedScale 0` | `∘ 0 0` | `∘ 1 1` | `∘ 2 0` |
| `observe run storedScale 0` | `0` | `2` | `2` |

In the [binary reading](ToN.lean#L19092) we vary one input at a time.
Reversing `⊙` passes all three tests at `0 0`, so the two orders agree
on every numeral pair. Change the starting point to `lift keep` and the
third test places the tick on opposite sides of the lift. Compare
`emit --unfold ToN.n liftOrder` and `emit --unfold ToN.n liftReverse`.

In the [unary reading](ToN.lean#L19110) the last two branches compare
evolving the output of `l` with evolving its input. For fixed N rules,
if the outer observer `kira` sees agreement at one step, it sees agreement
for every step from that start. The last two rows show why the choice
of observer matters. `1×` preserves both children of the sequence.
`run` executes it on `keep`, losing where the two ticks were stored.
The [stronger result](ToN.lean#L19147) holds for any positive numeral
`m`. The sequences `∘ m m` and `∘ 2× m 0` store their ticks differently,
yet they act identically on every argument after any equal number of
additional steps.

## The Unfolder

Each line mints a name for one prefix expression. Its body can refer to
other mints and its own parameters. Comments start with `#`. For a closed
name the Unfolder resolves bindings, evaluates the dynamics and prints a
self-contained expression in the six prefix operations.

```sh
printf 'keep ⊙ ⊥ ⊥\ns ∘ ↑ keep τ keep\nresult ⊙ s ⊥\n' | emit --unfold result
# ↑ ⊙ τ ⊙ ⊥ ⊥ ⊥
```

Here `s` first applies `τ keep` to the negative leaf, adding a tick.
The left action then wraps that result in `↑`.

| Expression | Rule |
| --- | --- |
| `⊙ ⊥ X` polarity | Exchange the signs of the leaves. Reverse the two children of each `∘`. |
| `τ X` evolution | Add one tick to every leaf. Preserve the existing structure. |
| `⊙ X Y` superposition | The positive leaf returns `Y` and the negative leaf returns its dual. Recurse under lifts and ticks, apply both sides of `∥` to `Y`, and apply `∘` right to left. |

For a standalone stream, `emit NAME < source` still reads declarations in
order and checks the whole stream. A first operand ending in `.n` selects
the project reader. `--unfold` prints one expression you can mint again.
Binary emission also requires a whole
instruction or a composition of whole instructions. A valid expression can
still use the wrong symbol for the intended operation.

Exit codes are 1 for invalid syntax, ambiguity or a reached cycle, 2 for
unknown names or a missing closed entry, 3 for invalid instruction shapes,
64 for usage and 74 for I/O or allocation failure.

### Source and unfolded form

Both the emitter and the Lean reader accept `⊥ ↑ ∥ ∘ τ ⊙` as primitives.
The three older spellings below are reserved and cause a syntax error.
To migrate older source, replace each occurrence as follows.

| Retired spelling | Expansion using the six symbols |
| --- | --- |
| `⊤` | `⊙ ⊥ ⊥` |
| `† X` | `⊙ ⊥ X` |
| `→ X` | `⊙ τ ⊙ ⊥ ⊥ X` |

Internally, unfolding leaves six structural forms, `⊤ ⊥ ↑ → ∥ ∘`.
In [ToN.n](ToN.n), `⊙ step lift` ticks the root of the lift, while
`τ lift` reaches the leaf inside it.

```sh
"$N" --unfold ToN.n tickLift   # ⊙ τ ⊙ ⊥ ⊥ ↑ ⊙ ⊥ ⊥
"$N" --unfold ToN.n evolveLift    # ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
lean ToN.lean
```

[ToN.lean](ToN.lean) reads the mints directly. `N.uniformBasis` proves
minimality among subsets of the nine symbols for expressions on arbitrary
inputs. `N.structuralBasis` proves unique decomposition, and
`N.exactlyFunctors` identifies the three operations that distribute
over parallel branches in their first argument.

## Releases

Pushes to `main` run the bootstrap check. A new `n-vX.Y.Z` tag runs it again
and publishes the checked executable and `SHA256SUMS` to GitHub Releases.
