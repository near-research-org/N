# N architecture and working rules

N is one mathematical language constructed recursively from the Fundamental Theorem of N (FTN).
A program defines a map. A proof constructs a term. Both use the same types, composition and reflection rules.
Build each new declaration from the FTN primitives and previously checked declarations.
Do not add a C-like imperative language beside the prover, hardcode a standard library in the compiler,
or port Lean/Mathlib proof boilerplate. Reuse library terms whose constructions can be traced to FTN.
The mathematical specification is [the Four-Pillar paper](PAPER_v2.md), especially §§2, 4–7 and 9.

## The three constructive engines

### 1. Predicative zero-axiom type theory $\mathcal T$

- Form types with $\Pi$, $\Sigma$, binary sum $+$, $\mathbf 0$, $\mathbf 1$, $\mathbf 2$,
  $\mathbb N$ and identity types $a =_A b$. Use their structural introduction and elimination rules (§2.1).
- Propositions are types. A refutation of $P$ is a map $P\to\mathbf 0$.
  Double-negated excluded middle $\neg\neg(P+\neg P)$ is constructive (§§2.3, 2.6).
  Do not assume excluded middle, choice, quotients, univalence or extensionality.
- Universes are cumulative, $U_0:U_1:\cdots$. A universe bounds the types a declaration can mention.
  A stage records when a declaration was checked. Keep these indices independent (§5.1).
- Explicit reflection from stage $s$ into stage $t$ requires $s<t$.
  A stage may directly use its own earlier checked declarations.
- $(\mathbb N,0,\mathrm{succ})$ is the natural numbers object, unique up to unique isomorphism
  preserving zero and successor. Uniqueness and the two inverse laws hold pointwise (Theorem 2.6(iii–iv)).
- The Lambek/Hilbert hotel map $\mathbf 1+\mathbb N\cong\mathbb N$ sends the new point to zero
  and each old point to its successor. Its inverse splits zero from successor (Theorem 7.7).
- Construct discrete arithmetic **inside this fixed $\mathbb N$**. Theorem 7.3 computes a vector
  of primes for every positive natural and proves uniqueness of the multiplicity of each prime.
- Theorem 7.6 normalizes semiring expressions to lists of monomials. Equal normal forms imply
  equal evaluations under every $\rho:\mathbb N\to\mathbb N$. Use this direction of reflection.

### 2. Polarized Chu algebra $\mathcal N_u$

An object $X$ has two carriers $X^+,X^-:U_u$ and a pairing
$\langle\cdot,\cdot\rangle_X:X^+\to X^-\to\mathbf 0$. A witness and a counter-witness cannot coexist.
The five irreducible generators are $\{\top_0,(\cdot)^\perp,\otimes,\circ,\uparrow\}$ (§6.2, Theorem 6.5).

| Generator | Construction |
|---|---|
| $\top_0$ | Truth has a unit witness and an empty counter-witness carrier. |
| $(\cdot)^\perp$ | Swap the carriers and reverse the pairing arguments. Two swaps recover the carriers definitionally. |
| $\otimes$ | Pair the two witnesses. A counter-witness identifies a failing factor by a sum injection. |
| $\circ$ | Compose witness maps in traversal order and counter-witness maps in reverse order. |
| $\uparrow$ | Tag each carrier with a type in $U_u$ to obtain an object of $\mathcal N_{u+1}$. |

Derive $\bot:=\top^\perp$ and $X\oplus Y:=(X^\perp\otimes Y^\perp)^\perp$ definitionally.
For $m=(f,b):X\to Y$, give $f:X^+\to Y^+$ and $b:Y^-\to X^-$ and establish
$\langle f(p),r\rangle_Y=\langle p,b(r)\rangle_X$ for every $p,r$ (§2.3).
Dualizing gives $m^\perp=(b,f):Y^\perp\to X^\perp$.

Universe inversion excludes $U_k:U_k$ (Proposition 5.2(i)). Irreflexivity excludes $s<s$ (Theorem 7.8).
These rules block self-typing and circular reflection. A polarized object carrying $U_u$ lives one level up.

### 3. Four-dimensional Hamilton quaternions $\mathbb H$

- The two-sided pinch (Theorem 4.2) selects $\mathbb H$ among the Cayley–Dickson algebras of
  dimensions 2, 4, 8 and 16. Only $\mathbb H$ combines associative multiplication, a positive-definite
  multiplicative squared norm and an order-sensitive real part of a triple product in this family.
- The complex slice commutes, the octonions lose associativity and the sedenions have zero divisors.
  In $\mathbb H$, $\operatorname{Re}((ij)k)=-1$ and $\operatorname{Re}((ji)k)=1$.
- Metric rigidity fixes the nonnegative diagonal coefficients at $(1,1,1,1)$ when $g_0$ is invertible
  and the norm is multiplicative on the five specified basis products (Theorem 4.3).
- For $\dot q=-\gamma q+\omega q$ with $\omega$ pure and $\gamma\ge0$, the rotation term is orthogonal
  to $q$, so $d\|q\|^2/dt=-2\gamma\|q\|^2$ (Theorem 4.4).
- The alternating polynomial $s_4$ vanishes identically on $\mathbb H$, while $s_3(i,j,k)=-6$ (Theorem 6.2).
- Use the native scalar axis $w+0i+0j+0k$ for $\mathbb R$ and read it with $\operatorname{Re}q$.
  Use the plane $w+xi$ for $\mathbb C$. In N1 these are the real coordinate and complex slice of `HQ`.

## The Four-Pillar FTN at stage 8

For every $u$, Theorem 7.9 constructs an explicit zero-axiom inhabitant of
$\mathsf{Irr}\times\mathsf{Dec}_u\times\mathsf{Phase}\times\mathsf{Front}_u$ in $U_{u+1}$.

| Pillar | What its term supplies (§7.7) |
|---|---|
| Irreducibility | Stage-6 generator separation and, for each prime $p$, proofs of $p\ne0$ and $p\ne1$. |
| Decomposition | Prime arithmetic, polynomial reflection, the stage-7 certificate, and Chu separation and closure at $u$. Bottom differs from top. There is a map $\bot_u\to\top_u$ and a refutation of every map $\top_u\to\bot_u$. |
| Phase | No natural equals its successor, and addition cancels. The type $\mathbb N$ itself absorbs one new point via the hotel isomorphism. |
| Vertical frontier | Lift both carriers, eliminate double negation for universal Boolean tests on naturals, descend refutations of the lifted negative carrier, escape pointwise enumeration by Cantor diagonalization, and exclude $s<s$. |

Stage 4 packages the pinch, double-negated excluded middle and the universe tower (§5.2).
Stage 6 uses that term and the quaternion certificates of stage 5. Stage 7 certifies the synthesis.
Stage 8 carries the pinch through the stage-7 certificate in decomposition (§§6.3, 7.1, 9).
Use the stage-8 witness in [FTN_v2_4Pillar.n](nc/nt/FTN_v2_4Pillar.n) for Four-Pillar developments.

## Coding in N

Write pure code as morphisms of $\mathcal T$. Define maps equationally with `:=`, use `@ U₀` for
small pure chalkboards, compose with `▷`, and eliminate constructors with structural `cases` or `match`.
Pass updated state as an argument. Put the recursive call in tail position for ARM64 `arm_tail` TCO.

Model effects, Universal IO and EL1 hypervisor operations as Chu morphisms in $\mathcal N_0$.
Give the forward map on valid witnesses (+), the backward map on faults (−), and their pairing law.
Guest and host views are related by $(\cdot)^\perp$. Lower to silicon `SVC`/`HVC` only at the hardware edge.

**Hypervisor slice and trap.** These target equations use a bounded batch of certified slices.
Take $G^+$ to be valid guest slices and $H^+$ their valid host mappings. In this example
$G^-=\neg G^+$ and $H^-=\neg H^+$, so a trap that refutes the host mapping pulls back to the guest.

~~~text
install  : G⁺ → H⁺
pullTrap : H⁻ → G⁻            pullTrap(r)(p) := r(install(p))
mapSlice : G → H              mapSlice := (install, pullTrap)
mapSlice⊥ : H⊥ → G⊥           mapSlice⊥ := (pullTrap, install)
drain([], acc)     := acc
drain(p ∷ ps, acc) := drain(ps, appendMapping(acc, install(p)))
~~~

For these refutation carriers, both pairings reduce to `r(install(p))`. The recursive branch consumes
one slice and passes the new accumulator directly to the tail call.

**Reject the C idiom** `while (p != nil) { if (bad(p)) return nil; acc = install(p); p = next(p); }`.
Enforce the single-syntax target step by step as legacy code migrates. Eliminate `while`, mutable `x = …`,
`if`/`else` statement blocks, untyped `nil`, `fn`, `let`, `return` and `;` from migrated code.

## Proving in N

Use `space` and `PolyHQ` for symbolic continuous, real and complex polynomial algebra.
Use `CertSOS` for certified sum-of-squares inequalities. Use Four-Pillar `Nat` for discrete arithmetic
and $\mathcal N_u$ for duality and refutation. Reflect the checked declaration into a later stage.

**Example (§§4.2, 7.3).** Keep the quaternion product and its discrete factorization in their native types.

~~~text
HQ    norm_sq((P3 * P5) * P7) == 105      -- polynomial identity in space
Nat   105 = 3 · 5 · 7                    -- each prime occurs once
Chu   b(r)(v) := r(productProof(v))      -- a refutation of product = 105 refutes this factorization
~~~

Here `v` certifies that a given vector is a prime factorization of 105. `productProof` projects its product equation (§7.2).
Swapping $P_3,P_5$ preserves the squared norm and changes the real part from $-2$ to $-4$.
Keep multiplication order in `HQ`. Apply commutative-semiring reflection only to the natural expression.
Reject a Lean-style `structure Complex where re im : Frac` to prove the quaternion identity.
Post-FTN `theory` must never introduce parallel `Complex`, `Real`, `Frac`, `Rat`, `CauchyName`,
`SliceName`, `SignedCount`, unary-`Nat` continuum emulators or duplicate Chu structures.
Never port raw external Lean/Mathlib proof spines into N1. Export a proof after constructing its N term.

## Native workflow and verification

- On Apple Silicon the single self-hosted stack is `nc-arm64` (direct ARM64 Mach-O), `nc-hv`
  (pure-N1 EL1 hypervisor) and `n1-mcp` (pure-N1 MCP server). The binaries link zero dylibs.
  The native stack uses no C, Python or Node.js. Use the [plugin workflow](plugins/n1/rules/AGENTS.md) for all `.n` operations.
- Keep `PAPER.*`, `PAPER_v2.*`, `nc/ftn/*`, `nc/lean_out/FTN.lean`, `nc/nt/FTN_v2_4Pillar.n`,
  `nc/lean_out/FTN_v2_4Pillar.lean` and `kernel/` immutable.
- On the Mac Mini, use fast native `nc-arm64` checking and export via `n1` to scratch files.
  Run `cmp` on each fresh export and its matching locked `nc/lean_out/*.lean` baseline for byte parity.
  Never run local `lean` compilation or `nix flake check` on the Mac Mini.
- Run full Lean 4.34.1 `#print axioms` audits on AWS. Run `nix run .#lean-aws -- verify-all` for both.
  For one baseline, run `nix run .#lean-aws -- sync`, then `nix run .#lean-aws -- verify-ftn`
  or `nix run .#lean-aws -- verify-ftn-v2`.
