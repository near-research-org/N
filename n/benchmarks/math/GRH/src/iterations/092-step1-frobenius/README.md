# 092 — Step 1: one motion for ticking and growing (Frobenius for the birth universe)

Read against [083](../083-structure-map/README.md) (W1) and [091](../091-weil-steps/README.md)
(the law Frob: G_X · Diag = psi(X)).

## N1 statement

Over finite fields, Frobenius x ↦ x^q respects + and × at once, and its fixed points are what the
count counts. Over the integers the only map respecting both is the identity; a^p ≡ a holds one
clock at a time. Step 1 asks for one motion of the birth universe that respects ticking and
growing, on all clocks at once plus the ruler (the time ring Ẑ and space), whose periodic orbits
are exactly the births:

- **Symmetry off its own clock.** Growing by a birth p is a symmetry of every clock where p does
  not come home, and collapses only p's own clock.
- **Fixed points.** Growing by X has a fixed point exactly when a single birth comes home at X:
  X = p^k.
- **Weight.** That orbit has length log p.

Then G_X · Diag, the fixed points of growing by X weighted by orbit length, is Λ(X), and summed it
is psi(X): 091's law Frob.

## N proof: the arithmetic, checked

| fact | in N | set.mm theorem |
| --- | --- | --- |
| growing by C cancels on the N-clock when C does not come home there (gcd(C, N) = 1 gives M = N) | symmetry off its own clock | `cncongr1` |
| Λ(A) ≠ 0 exactly when one birth comes home at A | fixed point ⇔ one center comes home (any depth) | `isppw` |
| Λ(A) ≠ 0 exactly when A = p^k | fixed point ⇔ growth is a power of one birth | `isppw2` |
| Λ(p^k) = log p | orbit length | `vmappw` |
| the prime count is the sum of the weights up to X: psi(X) = Σ_{n≤X} Λ(n) | the fixed points of every growth up to X, weighted by orbit length | `chpval` |
| the orbits dividing growth n, weighted by length, add to log n: Σ_{d∣n} Λ(d) = log n | W1's count (over F_q: Σ_{d∣n} d·a_d = N_n) | `vmasum` |

N1's kernel checks all six from ZFC: 7,623 theorems, 277,835 steps, 0 failed
(`step1-receipt.json`).

```sh
cd N/src/lang && python3 -B tactics/import_mm.py PATH/TO/set.mm --only cncongr1 isppw isppw2 vmappw chpval vmasum
```

## The motion in N1, native (`N/src/lang/lib/grow.n1`)

Growing by P sends the Q-clock state reached by N clicks to the one reached by N·P clicks, on every clock at once.

| theorem | says |
| --- | --- |
| `grow.add` | respects ticking: growing A + B clicks is growing A, then growing B |
| `grow.mult` | respects growing: growing by P, then R, is growing by P·R |
| `grow.home` | home stays home on every clock |
| `grow.collapse` | growing by P sends every state of P's own clock home |
| `grow.levels` | agrees across clocks: commutes with placing the Q-clock inside the Q·M clock |
| `grow.well` | growing is well defined on clock states |
| `grow.unit` | symmetry off its own clock: where P has an inverse on the clock, growing by P keeps different states different |
| `orbit.return` | growing by a birth P and then by its inverse returns every state off P's clock: the orbit closes |
| `orbit.home.part` | the part on P's own clock stays home under growing |

`python3 N/src/lang/n1.py check grow`: 439 theorems checked by the N1 kernel, including all of these.

## The law Frob, assembled

At height X only the births up to X enter, so a finite common clock holding every clock up to X
(lib/sieve.n1: every clock sits inside a common clock) carries the whole count:

1. A point supported at a birth p is home on p's clock and free off it. Growing by p keeps the
   p-part home (`orbit.home.part`) and, off p's clock, returns every state after the inverse growth
   (`orbit.return`); growth p^k runs that orbit k times (`grow.mult`). So growth λ closes the orbit
   of p exactly when λ = p^k.
2. No other growth closes an orbit: a growth with two births has Λ = 0 (`isppw`, `isppw2`).
3. Each closed orbit has length log p (`vmappw`).
4. Weighted by length, the orbits of growth n add to log n (`vmasum`): W1's count.
5. Summed up to X they give psi(X) (`chpval`).

That is 091's law Frob as a count: the fixed points of growing, weighted by orbit length, up to X,
are psi(X).

## The count as an intersection: Γ · Δ on the square (with 093)

The square's pairing (093) is Weil's: `NWeilBridge.pair_explicit_formula` equates the zero side with
Zeta23's `EF.literatureRHS` (Zeta23/ExplicitFormula.lean, line 70), whose births term is, verbatim,

    − Σ_{n≥1} Λ(n) n^(−1/2) (k(log n) + k(−log n)),      k = f ⋆ g̃.

Read on the square, the coefficient of growth n in D_f · Δ is Λ(n)·n^(−1/2):

- **Λ(n) is step 1's count:** the fixed points of growing by n, weighted by orbit length: log p when
  n = p^k, nothing otherwise (`isppw`, `isppw2`, `vmappw`, checked above).
- **n^(−1/2)** is the sphere weight at the equal split: the pairing is normalized on Re s = ½.
- **k(log n) + k(−log n):** growth n and its mirror, growth 1/n (S6, `mirror.n1`).

So Γ_n · Δ = Λ(n)·n^(−1/2), counted with its mirror: Weil's W1 term N_n = Γ_{Fⁿ} · Δ, for the birth
universe. Γ_n · Δ is finite; only Γ_n's self-intersection diverges (093).

## Status

**Step 1 is done** as the count Weil's proof uses: the motion is native in N1 (`grow.n1`, 439
theorems); the orbit theorem's arithmetic and the count are checked by N1's kernel through set.mm
(7,623 theorems, 0 failed).

The count is read as the intersection Γ_n · Δ on the square's pairing (093, Lean through
`NWeilBridge`); a geometric square with finite Γ² does not exist for the birth universe (093). The arithmetic statement that P has an
inverse on every clock where P does not come home is checked through set.mm (`cncongr1`), not natively.
RH is not proved here.
