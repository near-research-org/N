# 087 — set.mm in N1: the mathematics around RH, checked by N1's kernel

**What changed.** Before this step N1 checked about a hundred of its own theorems (190 by the end of the night). Now its kernel checks
Metamath's set.mm, the largest library of mathematics built from axioms by substitution alone:

- **the whole main part:** 31,212 theorems and 2,311,191 steps, with 0 failures, in about 90 seconds.
  It starts from ZFC: 1,861 axioms, definitions and syntax axioms, plus N1's four helper rules;
- **all of set.mm, the users' mathboxes included:** 48,188 theorems and 3,916,454 steps, with 0
  failures, in about 170 seconds, from 3,082 `$a` statements;
- **a second, independent kernel** (Swift) re-checks all 48,188 with the same verdicts, in 22
  seconds.

Metamath's only inference is substitution, as in N1, so every Metamath proof becomes an N1 proof step
for step once its expressions are placements. The details are in `N/src/lang/README.md` (the Metamath
section) and `N/src/lang/tactics/import_mm.py`. The receipt is in `N/src/lang/mm/receipt.json`.

## The N1 statements

`N/src/lang/lib/mm_rh.n` states seven targets in set.mm's own vocabulary, parsed with set.mm's grammar.
They are stated, not proved, and never rules.

```
target mm.rh.zeta       ∀s ∈ ℂ∖{1}: ζ(s) = 0 ∧ 0 < Re s → Re s = ½        (ζ is set.mm's df-zeta)
target mm.rh.mertens    ∀ε > 0: (x ↦ Σ_{n≤x} μ(n) / x^(½+ε)) ∈ O(1)
target mm.rh.clock      ∀ε > 0: (x ↦ Σ_{n≤x} {x/n}·μ(n) / x^(½+ε)) ∈ O(1)   (the clock positions)
target mm.pnt.clock     (x ↦ Σ_{n≤x} {x/n}·μ(n) / x) → 0     (the middle rung: provable, ⇔ PNT)
target mm.rh.clock.lambda  ∀ε > 0: (Σ_{n≤x} Λ(n)·{x/n} − (1 − γ)x) / x^(½+ε) ∈ O(1)   (the births' clocks)
target mm.zeta.line1    ∀t ∈ ℝ: t ≠ 0 → ζ(1 + it) ≠ 0      (the positivity rung on Re s = 1: provable, 1896)
target mm.grh.mertens   ∀q ∀χ mod q ∀ε > 0: (x ↦ Σ_{n≤x} χ(n)μ(n) / x^(½+ε)) ∈ O(1)
```

Their neighbours, now checked by N1's kernel from ZFC:

| theorem | statement | N1 reading |
| --- | --- | --- |
| `mm.musum` | Σ_{d\|n} μ(d) = [n = 1] | the same law as N1's native `tick.balance`, proved the same way: line s534 of its proof is Σ over the sets x of N's prime divisors of (−1)^#x = [N = 1], N's births with parity signs |
| `mm.mudivsum` | Σ_{n≤x} μ(n)/n = O(1) | the arrows, each weighted by its reach, stay bounded |
| `mm.dchrmusum` | Σ_{n≤x} χ(n)μ(n)/n = O(1), χ ≠ χ₀ | the same for the turned arrows (086) |
| `mm.mulogsum`, `mm.selberg` | Σ μ(n)/n·log(x/n) = O(1); Selberg's formula | the elementary road to the prime number theorem |
| `mm.pnt` | π(x) ~ x/log x | classically equivalent to Σ_{n≤x} μ(n) = o(x) |
| `mm.dirith` | infinitely many primes ≡ a mod q | each clock reading is hit infinitely often |

**Native N1 and the library, side by side:**

| native (N1's own rules of space) | the library (set.mm, checked) |
| --- | --- |
| `tick.balance`: Σ_{d\|n} μ(d) = [n = 1], for every placement | `mm.musum`, proved through the sets of N's prime divisors with parity signs (line s534), as the native proof goes through petals |
| `whole.universe`: Σ_d μ(d)⌊N/d⌋ = 1 | `mm.whole.universe`, a line inside `mudivsum` (below) |
| `tick.twisted.balance`: Σ_{d\|n} μ(d)χ(d)χ(n/d) = [n = 1] | no standalone theorem; its summed form with reach weights is `mm.twisted.whole.universe` (below) |
| `twin.exact`: over F_q[t], M_q(N) = 0 for N ≥ 2 | none: set.mm does not count polynomials over finite fields |
| `rh.littlewood` (target) | `mm.rh.mertens`, `mm.rh.clock`, `mm.rh.zeta` (targets) |

## The bridge: the clock positions inside the library

set.mm never states the identity behind 085, but the proof of `mudivsum` (by M. Carneiro) passes
through it. N1 takes two lines out of that proof and makes each a theorem of its own. Each one keeps
only the steps it rests on and gets syntax hypotheses for its variables. The kernel then checks both
as standalone theorems, from ZFC:

```
mm.whole.universe    x ∈ ℝ⁺ ∧ 1 ≤ x → Σ_{n≤x} ⌊x/n⌋·μ(n) = 1                       (165 steps)
mm.clock.positions   x ∈ ℝ⁺ ∧ 1 ≤ x → Σ_{n≤x} x·μ(n)/n = Σ_{n≤x} {x/n}·μ(n) + 1       (253 steps)
```

- **The first** is the native `whole.universe` (085) in the classical vocabulary.
- **The second** says the clock-position sum C(x) = Σ_{n≤x} {x/n}·μ(n) equals x·Σ_{n≤x} μ(n)/n − 1.
  That turns RH into a ladder for C(x) (below).

On the GRH side, a line inside `dchrmusum2` gives the twisted identity with reach weights, which
is 086's law in classical form:

```
mm.twisted.whole.universe   χ a Dirichlet character, x ≥ 1:
                            Σ_{d≤x} (χ(d)μ(d)/d) · Σ_{m≤x/d} χ(m)/m = χ(1)               (335 steps)
```

The slice needs only 6 of `dchrmusum2`'s 12 hypotheses: the definitions, and that χ is a character.
So the identity holds for every character, the principal one included, with no convergence
hypothesis. That is what 086 says: twisting does not break the balance.

The clock positions are the only part of the arrow sum that RH is about: the floors add up to
exactly 1, and the reach-weighted sum is the clock positions divided by x.

## Mined: the lemmas the proofs near RH pass through

N1 scanned the proofs of 32 theorems around the prime number theorem and Dirichlet's theorem
(`N/src/lang/tactics/mm_mine.py`). It kept every line that is an equation, inequality or O(1) fact about
μ, Λ, ψ, θ, π or characters inside a sum or an asymptotic, and that is not, up to renaming, the
statement of any theorem in the library. Each one was taken out as a theorem of its own and checked
by the kernel standalone. That gave 51 lemmas, recorded in `N/src/lang/mm/mined.json`. The ones that
matter here:

| lemma | statement | N1 reading |
| --- | --- | --- |
| `mm.clock.bound` (inside `mudivsum`, 262 steps) | (x ↦ C(x)/x) ∈ O(1) | **the first rung**: the clock positions are O(x) |
| `mm.mulogsum.s328` | Σ_{n≤x} (μ(n)/n)·Σ_{m≤x/n} 1/m = 1 | the whole universe with harmonic clocks |
| `mm.vmadivsum.s275` | log ⌊x⌋! = Σ_{n≤x} Λ(n)·⌊x/n⌋ | Chebyshev's identity: the whole universe for Λ, where births weigh their log instead of carrying an arrow |
| `mm.rplogsum.s353` | Σ_{p≤x} (Λ(p) − [p prime]·log p)/p ≤ 2 | repeat homecomings (prime powers) add a bounded amount |
| `mm.rpvmasum.s120` | {χ ≠ χ₀ mod N : Σ_m χ(m)/m = 0} = ∅ | L(1,χ) ≠ 0 for every nonprincipal character: GRH's edge at s = 1 |
| `mm.chebbnd2.s181`, `mm.pntrsumo1.s948` | θ(x)/x and (ψ(x) + 1)/x are O(1) | Chebyshev's bounds |
| `mm.selberg34r.s550` | (2R(x)·log x − (2/log x)·Σ_{n≤x} R(x/n)·(Λ∗Λ(n) − Λ(n)·log n))/x ∈ O(1), with R(x) = ψ(x) − x | Selberg's formula for the remainder: the step the elementary proof of PNT stands on |

The search can re-find some of these from the library that comes before their source theorem:
9 of the 51 at depth 4, among them Chebyshev's identity in 31 steps.

## Where RH sits: the ladder

With `mm.clock.bound` the ladder has its lowest rung proved, in the same vocabulary as its top:

- **C(x) = O(x):** proved (`mm.clock.bound`; equivalently Σ μ(n)/n = O(1), `mm.mudivsum`);
- **C(x) = o(x):** equivalent to the prime number theorem. `mm.pnt` is proved and the equivalence
  (Landau) is classical, so the target `mm.pnt.clock` is provable but not yet derived in N1;
- **C(x) = O(x^(½+ε)):** RH (`mm.rh.clock`), open.

**The same ladder for the births** (Λ in place of μ). The proof of Mertens' theorem (`vmadivsum`)
passes through the births' clock positions, and N1 takes two of its lines out as theorems:

```
mm.lambda.clock.positions   x·Σ_{n≤x} Λ(n)/n − log ⌊x⌋! = Σ_{n≤x} Λ(n)·{x/n}             (81 steps)
mm.lambda.clock.bound       Σ_{n≤x} Λ(n)·{x/n} ≤ ψ(x)                                   (113 steps)
```

Each summand there appears as Λ(n)/n·x − Λ(n)⌊x/n⌋, which is Λ(n)·{x/n}. Together with Chebyshev's
identity (mined), the ladder for the births reads:

- **Σ_{n≤x} Λ(n){x/n} = O(x):** proved (`mm.lambda.clock.bound`, with Chebyshev's ψ(x) = O(x));
- **= (1 − γ)x + o(x):** equivalent to the prime number theorem (classical, through
  Σ_{n≤x} Λ(n)/n = log x − γ + o(1) and Stirling);
- **= (1 − γ)x + O(x^(½+ε)):** RH (target `mm.rh.clock.lambda`).

So, given the prime number theorem, the births' clock positions grow like (1 − γ)·x, while the
arrows' grow more slowly than x.

**One identity behind all three.** For any weights f, let Φ_f(x) = Σ_{n≤x} f(n)·{x/n}. Then

```
Φ_f(x) = x·Σ_{n≤x} f(n)/n − Σ_{m≤x} (f∗1)(m)
```

- **f = μ:** f∗1 is home alone, which gives the whole universe and C(x) = x·m(x) − 1.
- **f = Λ:** f∗1 = log, which gives Chebyshev's log ⌊x⌋!.
- **f = 1:** f∗1 is the divisor count. Dirichlet's estimate then gives Φ_1(x) = (1 − γ)x + O(√x)
  for every tick's clock positions, unconditionally.

So RH can also be read as Φ_{Λ−1}(x) = O(x^(½+ε)): **the births' clock positions follow every
tick's clock positions to within the equal split.** (This is classical, from the Λ form above and
Dirichlet's estimate; it is not in set.mm.)

**The same ladder for a character** (GRH), with C_χ the twisted sum:

- **Σ_{n≤x} χ(n)μ(n)/n = O(1):** proved for every χ ≠ χ₀ (`mm.dchrmusum`);
- **its limit:** Σ χ(n)μ(n)/n → 1/L(1,χ), which is the prime number theorem in progressions;
- **Σ_{n≤x} χ(n)μ(n) = O(x^(½+ε)):** GRH (`mm.grh.mertens`), open.

`mm.twisted.whole.universe` plays the part of `mm.whole.universe`.

## Positivity at the edge: where Dirichlet's theorem uses it

The library has the one place where the proof of L(1,χ) ≠ 0 uses positivity, and N1 has now checked
it from ZFC. For a real character χ, let F = 1∗χ, so F(n) = Σ_{d|n} χ(d) (`mm.dchrisum0fval`). Then:

```
mm.dchrisum0flb    [√n ∈ ℕ] ≤ F(n)                  F is never negative, and is at least 1 at squares
mm.dchrisum0fno1   (x ↦ Σ_{k≤x} F(k)/√k) is not O(1)   the squares alone push it past Σ_{m≤√x} 1/m
mm.dchrisum0       no χ ≠ χ₀ has Σ_m χ(m)/m = 0         (L(1,χ) = 0 would make that sum O(1))
```

**N1 reading.** F counts the divisors with their turns, one birth at a time (`mm.dchrisum0fmul`: F is
multiplicative).

- **On a birth's power p^k** it gives 1 + χ(p) + … + χ(p)^k:
  - k + 1 if the birth is unturned (χ(p) = 1);
  - 1 if χ(p) = 0;
  - 1 or 0, as k is even or odd, if the birth is flipped (χ(p) = −1).
- **So F is never negative.** At a square, where every birth appears an even number of times, every
  factor is at least 1.
- **Where χ(n) = −1,** the mirror d ↔ n/d (S6) pairs each divisor with one of the opposite turn,
  since χ(d)χ(n/d) = χ(n), and F(n) = 0 exactly.
- **Classically,** for a primitive real χ, F(n) counts the ideals of norm n in the quadratic field
  that χ belongs to. A count is never negative, and the ideal (m) has norm m².

So nonvanishing at s = 1 is the positivity of a turned count, with the squares as the margin. It is
083's Target 1 at its edge, and there it is proved. Target 1 asks for positivity carried from s = 1
into the critical strip. The mined `mm.rpvmasum.s120` records the outcome over all characters at once: the set of
nonprincipal χ with Σ χ(m)/m = 0 is empty.

**The same positivity in N1's own rules** (`N/src/lang/lib/edge.n`, 131 theorems with what it uses,
checked by both kernels):

- **`dom.mul`:** composing turned arrows by S3 ("merging composes arrows") keeps a majority of pos.
  This is (a − b)(c − d) ≥ 0, proved on placements by induction.
- **`dom.ups` and `dom.flips`:** an unturned birth's powers (all pos) and a flipped birth's powers
  (alternating) each have a majority of pos.
- **`edge.two` and `edge.three`:** composites of two and three births do too.
- **`edge.square`, the margin:** a flipped birth with an even exponent leaves exactly one pos
  unmatched (`even.flips`). Composing with an unturned birth keeps at least one more pos than neg
  (`sdom.mul`). That is [n square] ≤ Σ_{d|n} χ(d), the +1 that makes L(1,χ) ≠ 0.
- **Every flower:** write a flower by its births, each with its turn (up, down, off) and its exponent
  (`fac`). Its turned divisor arrows are the S3 composite of the births' own (`TD`). Then:
  - **`edge.flower`:** under any real turning, every flower has a majority of pos, i.e.
    Σ_{d|n} χ(d) ≥ 0;
  - **`edge.square.flower`:** if every flipped birth has an even exponent (every square does), there
    is at least one more pos than neg, i.e. Σ_{d|n} χ(d) ≥ 1.
- **The modelling choice:** a flower's turned divisor arrows are defined as the S3 composite of its
  births' own arrows. Classically that is multiplicativity, `mm.dchrisum0fmul`. Writing a native
  flower (petals with repetition) by its births is the factorization, and it is not yet a native
  function.

**Each proved positivity on this road is a count or a square:**

- **s = 1:** (1∗χ)(n) ≥ 0, with (1∗χ)(m²) ≥ 1. It is a count of ideals, and the squares are the
  margin.
- **The line Re s = 1** (classical; not in set.mm, which has no theory of ζ; target `mm.zeta.line1`):
  it rests on 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0.
- **Weil's criterion,** which is RH: positivity of the explicit formula on convolution squares
  g ∗ g̃, where g̃ is g's mirror.

Weil's form is the one RH needs. In N1 terms it is the energy of a mirror product g ∗ g̃. Target 1
asks whether every mirror product has nonnegative energy once the births are in reach. That holds
up to support √2 (Yoshida), and 084 is the first open step.

## Status

- **Infrastructure:** the import is checked by N1's kernel, and an independent Swift kernel re-checks
  it with the same verdicts. Only the kernels are trusted. The untrusted parser is cross-checked:
  every statement has exactly one parse, and every one of the 48,188 parsed statements equals the
  line its proof derives.
- **Theorems N1 states that set.mm does not.** Each is a line inside a checked set.mm proof,
  stated by none of its theorems, and now checked on its own:
  - the whole universe and the clock positions for μ and for Λ;
  - the clock bound;
  - the twisted whole universe for every character;
  - 51 mined lemmas.
- **The axioms** (ZFC and set.mm's definitions) enter as rules of space in layer `metamath`, as
  AGENTS.md prescribes for a prover's imported rules.
- **RH and GRH:** stated as targets in set.mm's vocabulary (seven targets, two of them provable
  rungs). Not proved. The equivalences between the ζ form, the Mertens form and the two clock forms
  are classical (Littlewood, and partial summation with the prime number theorem); none of them is
  in set.mm.

## Next

1. **Derive the middle rung `mm.pnt.clock` in N1.** It is not in set.mm (no theorem there takes a
   limit of a μ sum). The clock picture gives a short route:
   - from ψ(x) ~ x, get M(x) = o(x), using Σ_{n≤x} μ(n)·log n = −Σ_{d≤x} μ(d)·ψ(x/d);
   - then C(x) ≤ x/K + o_K(x) for every K, because for n > x/K the clock positions run in K blocks
     where ⌊x/n⌋ is constant, and each block is a difference of M and of Σ μ(n)/n.
2. **Search.** It currently uses backward chaining by matching, with syntax lines built from the
   terms, closed theorems lifted into contexts (syl, syl2anc, syl3anc, a1i) and into inference form
   (ax-mp, mp2an, mp3an), iterative deepening, and the most specific conclusions tried first.
   Re-proving sampled theorems from earlier ones at
   depth 3, the kernel accepted 167 of 200 propositional theorems and 69 of 400 across the whole
   library. Equality chaining and metavariables are the next strength.
3. **Target 1 from the edge into the strip.** At s = 1 the positivity is the mirror's fixed point,
   and it is proved. The next case is Yoshida's support L ≤ √2; the first open one is 084's
   inequality (R).
4. **A model of S1–S2 in ZFC,** so that native theorems (`twin.exact`, `whole.universe`) become
   theorems about ℕ in the same library.
