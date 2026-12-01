# GRH for Dirichlet L-functions

The Alpöge–Sernau proof compares **the squared covolume of one family of theta lifts** from above and below. A prime-counting error enters only the upper bound. Subtracting the bounds leaves an inequality for that error. Dividing by the chain length $m≥\sqrt{x}$ puts the zero-free boundary at one half.

This presentation follows the compact Sernau edition of Levent Alpöge’s proof with Claude. Its source records credit Anthropic, PBC and carry the Apache 2.0 notice. [Attribution](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE)

The local Lean 4.34.1 core development constructs the reals from rational Cauchy sequences and proves that every nonempty bounded-above set has a least upper bound. It builds the complex field and its norm, the real exponential and logarithm, and improper Riemann integration on the positive half-line. The proofs include Jordan’s inequality, the harmonic and Stirling bounds, the geometric and $p$-series, and Fubini’s theorem for absolutely convergent double series. The scale module proves residue-class identities and derives the height, prime-sum and window inequalities from their stated numerical hypotheses. [Real and complex analysis](RealComplex.lean) · [Scale proofs](Scales.lean)

Lean proves that if `StarBound P` holds for every parameter choice, then every Dirichlet L-function zero in the open critical strip has real part ½. Specializing to the modulus-one character gives RH for all nontrivial zeta zeros. Phase 2 must still construct admissible data and prove the star inequality at every permitted secondary scale. Steps 3–6 below describe how the compact reference obtains that inequality from Theorems A–C. [Formal statements and deductions](Endgame.lean)

## Stage 2 proof boundary

The local development proves several ingredients of the height argument. The remaining implication needed for unconditional Dirichlet GRH is the uniform construction of the witnesses in `∀ P, StarBound P`.

| Ingredient | What Lean proves here | What the arithmetic application still needs |
| --- | --- | --- |
| Height and determinant | Local height postings multiply, their budgets add, and the rational product formula gives nonnegativity. Multiplicative determinant norms extend that deduction to algebraic auxiliary scalars with conjugate-product identities. The Gaussian quadratic example constructs its regular representation explicitly. Gram completion gives the forward height bound with the index cost. The logarithmic greedy-cover estimate uses the rank-nullity spread inequality. | The family of translated automorphic forms with that spread, its local integrality, and the required forward and reverse height estimates. [Heights](Heights.lean) · [Algebraic heights](AlgebraicHeight.lean) |
| Admissible data | The Behrend sphere gives the stated density for every allowed weighted three-term equation. Powers of 5 realize the cyclic quotient modulo a power of 2. The construction supplies the three-term field of `ScaleData.Admissible` and lifts the chosen classes through the dyadic and odd congruences. Repeated class labels give a principal cross product, and powers of two and three realize the numerical windows. | A simultaneous number-field realization of the class labels, prime windows, places, and density at every required scale. [Data](Data.lean) · [Dyadic residue classes](ThickPlaces.lean) |
| Local jets | At every column height, the mixed frames meet the exact rational coupling budget and their charge-weighted substitutions satisfy the global Frobenius null-cone equation. Universal integrality bounds the Taylor coefficients after this explicit substitution. | The arithmetic application requires null-cone integrality of the actual theta products, the integral standard-tableau identification, and the period and charge comparisons. [Null-cone substitutions](NullConeJets.lean) · [Valuation-ring frames](MixedFrames.lean) |
| Congruence denominators | The Dirichlet values at 0 and −1. At −1 the conductor-five character and all its powers have one sharp total reciprocal budget, at most log 2. Simultaneous residue-grid interpolation, exact finite tested denominators, unbounded odd-prime losses and sharp dyadic four-square bounds. | The same tame twist must meet the Hecke-value and projected-pairing budgets for all powers and eigenpackets. [Congruence wall](CONGRUENCE_WALL.md) |

### From mixed frames to local jet estimates

Let $d=p^t$ clear the denominators for the listed Frobenius powers $p^e$, with $e≤t$. Suppose divisibility is total in the coefficient ring and every element has a $d$th root. For any column multiplicities and allowed exemptions, Lean constructs one integral matrix $M_{σ,h}$ at each place and height. Writing $C$ for the sum of the original rational coupling counts, the proof gives an integer $E=dC$ and the inequality $|θ|^E≤(\prod_{σ,h}|\det M_{σ,h}|^{κ_{σ,h}})^d$. This includes $θ=0$, repeated partners, and positive multiplicities at both height one and higher columns. The Frobenius pairings vanish under every unital map to a characteristic-$p$ ring killing $θ$, including targets with nilpotents. [Mixed frames](MixedFrames.lean) · [Count identity](MixedCost.lean) · [Frobenius on finite sums](FrameFrobenius.lean)

For each exempted pairing, a positive charge at one endpoint inserts a factor of $p$ and kills that term in the residue ring. The resulting homogeneous linear forms satisfy the global null-cone equation. Assuming integrality of the theta series through the required degree on such substitutions, Lean bounds the coefficients of the actual transformed series. Transposing the finite coefficient table identifies its derivative directions, including the factor for the period and the charge of each column. The determinant covariance acts on these directions for arbitrary square frames. [Null-cone substitutions and jet bounds](NullConeJets.lean) · [Determinant covariance](FrameJets.lean)

For the resulting scalar jet $J$ in the original directions $Y$, let $B$ count the boxes, $a$ the sum of their charges and $V$ the coordinate bound. With $|ϖ|=p^{-ρ}$ and $|θ|=p^ω$, the verified inequality is

$$
|J|≤p^{\,a-[(1/(p-1)-ρ)B+ωC-V(\lfloor\log_p B\rfloor+1)]}.
$$

For a tableau with copy labels in a set of size $N$, the canonical encoding gives $V=|Φ|N^3$. Lean derives this coordinate bound and the sum of box charges from the tableau. For $B=0$ the formal floor logarithm is zero. [Scalar Schur-jet inequality](NullConeJets.lean) · [Factorial estimate](ValuedJets.lean)

For a single two-letter row alphabet, the native proof recovers every coordinate of a standard flag-minor expansion. A strictly increasing height-two column is forced to be (0,1), and the weakly ordered singleton entries are determined by their number of ones. For any number of full columns and q singletons, the q+1 resulting products have an identity matrix of ordinary monomial coefficients at explicitly selected monomials. On the lower unipotent matrices `[[1, 0], [t, 1]]`, a combination with coordinates $x_i$ evaluates to $\sum_i x_i t^i$. An upper bound at more than q integral points with pairwise unit differences therefore bounds all coordinates without denominator loss. Applying this result to a given evaluated jet requires its expansion in these flag polynomials and the scalar bounds at those matrices. [Rank-two flag coordinates and evaluation theorem](WeylCoordinates.lean)

The compact reference defines its full Schur-jet matrix using the integral basis of minor products constructed in its Schur-module library. The reference constructs its universal minor basis inductively by bordering one row at a time. Its proof expands a matrix coefficient in that basis and recovers the requested tableau coordinate from polynomial coefficients. Passing from the local scalar determinant-product estimate to those matrix entries requires that integral basis identification. Applying it to the arithmetic theta products also requires their null-cone integrality theorem and the period and charge comparisons. [Reference Schur-jet definition](../../../../grh-lean/grh-compact/src/Lib/Weil/Construction/DataProduct.lean) · [Reference jet proof](../../../../grh-lean/grh-compact/src/New/Curve/JetDivisibility.lean) · [Theta-product integrality](../../../../grh-lean/grh-compact/src/New/Curve/ThetaProducts.lean)

### Stage 2 verification

A clean external Lean 4.34.1 build compiled 98 modules with warnings treated as errors. The audit traversed the axiom dependencies of all 20,270 theorem declarations, including 15,415 public declarations, and rejected any repository-defined axiom. Every dependency belongs to `propext`, `Classical.choice` or `Quot.sound`. Lake resolved each registered RH, ERH and GrandRH module to this checkout. The independent build matched every compressed source and its transitive dependency fingerprint. [Full verification](</private/tmp/ton_olean/stage2-delivery-xUfgoa/final-gate.log>) · [Per-module axiom counts](</private/tmp/ton_olean/stage2-delivery-xUfgoa/audit.log>)

The Ruby and Lean codemod checked all 47 new domain modules. It converted 67 proof bodies into statement-only laws and inlined 38 private helpers, saving 111 lines and 4,037 UTF-8 bytes across the verified changes. Its optional proof search timed out on `PureCubicField.field_minimal`. The original proof passed the normal compiler and axiom audit. The table attributes author revisions separately from codemod savings. [Codemod measurements](</tmp/ton_codemod/stage2_compression_table.tsv>) · [Source hashes and trial results](</tmp/ton_codemod/stage2_compression.json>)

## Kernel and proof compression

The Milestone 1 build checked 35 modules and 9,361 theorem declarations with Lean 4.34.1 and `-DwarningAsError=true`. The audit traversed the transitive axiom dependencies of every theorem, including private and generated theorems. All dependencies belonged to `{propext, Classical.choice, Quot.sound}`.

| Source | Lines before → after | UTF-8 bytes before → after | Estimated tokens before → after | Statement-only laws before → after | Private proof helpers pruned |
|---|---:|---:|---:|---:|---:|
| `ToN/kernel/` | 9,369 → 10,469 | 405,947 → 458,642 | 101,487 → 114,661 | 15 → 15 | 1 |
| `Scales.lean` | 324 → 270 | 15,388 → 12,886 | 3,847 → 3,222 | 1 → 7 | 0 |
| `RealComplex.lean` | 4,601 → 4,202 | 194,750 → 177,617 | 48,688 → 44,405 | 0 → 46 | 35 |

The baseline is revision `1109a87`. Token estimates use UTF-8 bytes divided by four and rounded upward. The helper count excludes a private theorem promoted to the public API. The kernel grew to support generic ordered fields, certificate checking, finite operators and nested folds. These rules now discharge all six scale inequalities and identities, as well as the complex triangle inequality. The fixed-point pass tested the remaining three manual theorem bodies in `Scales.lean` and 265 in `RealComplex.lean`. Each trial ran before the declaration under test entered the environment.

### Phase 1 Lean results

- Arithmetic uses `Kernel.Ledger.primeNorm` at the finite places and derives the logarithmic product formula from `Kernel.Ledger.outside_mul_inside_eq_one`. The module proves character orthogonality in both directions, quadratic reciprocity, the primitive Gauss sum norm, and Pólya–Vinogradov for nonprincipal characters. [Arithmetic](Arithmetic.lean)
- The analytic proofs establish the Gaussian Poisson summation formula, the theta functional equation, and global analytic continuation of the regularized Dirichlet L-functions. The continuation agrees with the defining Dirichlet series on Re(s) > 1. Its value at the principal pole is φ(M)/M, or 1 at modulus one. Every regularized L-function is nonzero on Re(s) ≥ 1. [Analysis](RealComplex.lean) · [L-functions](LFunctions.lean)
- Landau’s one-sided theorem applies to the concrete prime error at every coprime modulus. Hadamard’s three-lines theorem, Pólya–Vinogradov and divergence of the prime series in unit residue classes supply a quadratic twist that is zero-free in the required box. The resulting one-sided criterion rules out a zero to the right of the prime-error exponent. [Landau and the twist criterion](Landau.lean)
- For admissible real data, `Data.heightPerRow_le` bounds the height using the quadratic–cyclotomic root discriminant, and `Data.remainder_eq` identifies the exact signed prime sum. The polar window and `StarBound` give the eventual error bound. At level 18,480q, this proves half-plane nonvanishing for a character of modulus q. Reflection places the strip zeros on Re(s) = ½. For zeta, the functional equation and ζ(0) = −½ account for the imaginary axis and the negative half-plane. [Endgame](Endgame.lean)

Lean 4.34.1 compiled all 50 modules from clean inputs with `-DwarningAsError=true`. The transitive axiom audit checked 12,826 public theorem declarations and 16,396 in total, including private and generated proofs. Every dependency belongs to `{propext, Classical.choice, Quot.sound}`. The compiled source hashes match the working tree.

### Milestone 2 compression

The Ruby codemod uses Lean’s command parser to locate declarations. It tests each statement-only `law` before its own proof can enter the environment, restores the original declaration after a failed trial, and recompiles the resulting module with warnings as errors. The kernel law `Kernel.Operators.listSum_family` handles any relation preserved by zero and pointwise addition. It applies to finite sums of integrals, analytic functions and limits. [Kernel law and tactic](../../../ToN/kernel/Kernel/Operators.lean)

The table estimates tokens by dividing each module’s UTF-8 byte count by four and rounding upward.

| Module | Lines | UTF-8 bytes | Estimated tokens | Statement-only laws |
| --- | ---: | ---: | ---: | ---: |
| Scales | 243 → 243 | 11,402 → 11,402 | 2,851 → 2,851 | 11 → 11 |
| RealComplex | 9,211 → 9,197 | 438,113 → 437,483 | 109,529 → 109,371 | 54 → 59 |
| Arithmetic | 3,531 → 3,525 | 183,961 → 183,938 | 45,991 → 45,985 | 4 → 5 |
| LFunctions | 9,089 → 9,059 | 512,388 → 511,438 | 128,097 → 127,860 | 0 → 6 |
| Landau | 4,046 → 4,026 | 224,921 → 224,063 | 56,231 → 56,016 | 0 → 8 |
| Endgame | 937 → 935 | 48,734 → 48,668 | 12,184 → 12,167 | 0 → 1 |
| Total | 27,057 → 26,985 | 1,419,519 → 1,416,992 | 354,883 → 354,250 | 69 → 90 |

| Module | Bodies tried | Initial timeouts | Dead helpers removed | Single-use helpers inlined | Remaining single-use helpers |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scales | 0 | 0 | 0 | 0 | 0 |
| RealComplex | 468 | 14 | 0 | 2 | 44 |
| Arithmetic | 185 | 4 | 0 | 6 | 29 |
| LFunctions | 426 | 38 | 1 | 12 | 131 |
| Landau | 152 | 11 | 0 | 1 | 51 |
| Endgame | 40 | 14 | 0 | 0 | 2 |
| Total | 1,271 | 81 | 1 | 21 | 257 |

Each pair shows the source size before and after compression. The codemod reconstructed the baseline by reversing verified edits, so both measurements include the same mathematical additions. The final pass tried 1,271 theorem bodies with an initial limit of 20,000 Lean heartbeats per trial. Each retained change passed a separate full-module check. All nine recurring inductions over finite sums became statement-only laws using `listSum_family`. The 21 inlined helpers are the 21 pruned glue declarations. The 257 remaining single-use declarations are recorded in the codemod report. All 81 initial timeouts were retried with the ordinary Lean budget against the final input or output sources. Lean rejected 55 replacements and reached its heartbeat limit on 26. Each original proof passed the clean build.

## The proof on one page


1. **Fix the primes to be counted.** Take a positive multiple $N₀$ of 18,480 and a prime $d≡N₀/2−1\pmod{N₀}$. Then $d≡7\pmod{8}$ and $d$ is coprime to $N₀$. In $K=\mathbb Q(\sqrt{-d})$, the weight $λ_M(n)=\mathbf1_{n≡1\bmod M}\,Λ(n)(1−(n/d))$ detects nonsplit primes. With $κ_M=\Re\,\mathrm{logDerivMean}_{d,M}(1)$, the normalized error is
   $$
   R_M(x)=\sum_{1≤n≤x}λ_M(n)(1/n-1/x)-\log x/φ(M)-κ_M .
   $$
   The constant at level one is $κ_1=-1-ℓ$, where $ℓ=\mathrm{chowlaSelbergConst}(d)$. [PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean)
2. **Choose the scales.** In $E=K(ζ_{N₁})$, let $T$ count the top places and $J$ count the thick places. Then $f=Tφ(N₀)$. The nominal weight is $a/x$ on the thick places and $a/x₁$ elsewhere. The long order $a$ is the least multiple of $N₁$ at least $xb$. Here $N₁=N₀\,3^{\lfloor\log_3 s\rfloor+5}2^s$. The ranks satisfy $r+1=k+m$, $t=5r$, $n_j=k+j(t+1)$. Here $\sqrt x≤m≤2\sqrt x$, $x^5≤r≤3x^5$, and $x^{11}≤T≤x^{11}(\log b)^{1/5}$. Admissibility requires $(\log b)^{100}≤x$, $x^{10^6}≤x₁$, $x₁^{10^6}≤b$, and $(\log x₁)^6≤\log b$. Write $B=fa\log^3 b$, $L=B\log b$, $H=mk\,\mathrm{dirCost}$, and $D=\dim(\mathrm{rows})$. [Admissible data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean) · [Scale comparisons](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean)
3. **A makes forms short.** Integral columns on definite $U(k)$ map by projected Poincaré series to rows on indefinite $U(r)$. The seesaw estimates the untwisted chain $Θ_1$ on these rows. Put $\bar w=f^{-1}\sum_σ\log w_σ$, $G=\log(g\,\mathrm{rd}_E/(2π))$. Stirling gives $\mathrm{jetSize}(a)-\mathrm{mainAsk}≤a(\bar w+G)+1+\tfrac12\log a$. Both terms on the left contain the same $-aℓ$, through $Ω=e^ℓ\,2π/\mathrm{rd}_E$ and $\mathrm{mainAsk}=a(\log a-1-ℓ-\bar w)$. The two auxiliary primes have product $b^{20}≤g≤b^{22}$. The chosen level prime has $m\log b≤\log N≤30m\log b$ and satisfies $m(\bar w+G)-G-\tfrac{15}2\log b≤\log N$. Thus $m a(\bar w+G)$ cancels against $a\log N$ in the height ledger at each top. The residual Stirling and level costs fit in $B$. The squared norm of each selected lift is at most $e^{H-m\,\mathrm{rem}+L}$ at every conjugate. [ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean)
4. **B supplies enough of those forms.** A finite set of translates spans at least $(1-4/b²)D$ dimensions. Choose $n$ independent rows from the translated short columns. Their logarithmic index satisfies $δ≤5D\log(1+b²)B$. Hadamard bounds their squared covolume by $e^V$ with $V=n(H-m\,\mathrm{rem}+L)$. The row family and the twist used for this upper bound are fixed before applying C. [FillingTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean) · [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean)
5. **C makes integral families long.** At every $ι:\mathbb C≃\overline{\mathbb Q}_ℓ$, choose an $m$-fold tame twist $θ_ι$ fitting the congruence budgets. Each stage uses $θ_ι^j$. The volume factors as $𝔷(ϑ)=\lVert c(ϑ)\rVert^D\prod_{j=1}^mλ_j(ϑ)$. Each stage costs at most $Dk(B_0\log b-\mathrm{dirCost})$, where $B_0=B/(mk)$. Multiplication across all $m$ stages gives $D(L-H)$ before squaring. The constants cost at most another $2DL$ in the squared ratio, giving a height at most $2D(2L-H)$. Complete the family to a basis with crude rows. One determinant bounds the forward ratio height by $V+2δ+Db$. Their product is exactly one,
   $$
     (𝔷(θ_ι)/𝔷(1))²\, (𝔷(1)²/𝔷(θ_ι)²)=1 .
   $$
   The product formula makes the sum of the bounds nonnegative. Since $Db≤DL$, it follows that $D(H-3L)≤V+2δ$. [Fit twists](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean) · [Volume factorization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean) · [Individual lift heights](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean)
6. **Collide the bounds.** With $D>0$, the precise form of the comparison is

   $$
     H-3L \;≤\; (V+2δ)/D \;≤\; H-m\,\mathrm{rem}+L+4x^{99}+10\log(1+b²)B .
   $$

   Write $h=H-m\,\mathrm{rem}+L$ and $nh=Dh+(D-n)(-h)$. The missing fraction costs at most $4D x^{99}$, using $-h≤b²x^{99}$. Divide by $D>0$. The two copies of $H$, including every occurrence of the direction cost, cancel. The full inequality is
   $$
     m\,\mathrm{rem}≤4L+4x^{99}+10\log(1+b²)B≤(\log b)^2B. \tag{⋆}
   $$
   The coefficient four on $L$ is the one unit from A plus the three from C. The coefficient ten is twice B's logarithmic index constant. [Upstream height comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean)
7. **Expose the signed prime sum.** The sum of all top asks contains the extra term $a[J(\log x-\log x₁)/φ(N₀)+T(\log x₁-1-ℓ)]$. Subtracting $T\,\mathrm{mainAsk}$ removes it exactly. The constant $κ_{N₀}$ drops out of a difference. What survives is
   $$
     \mathrm{rem}=a[J(R_{N₀}(x)-R_{N₀}(x₁))+T R_1(x₁)] .
   $$
   For $0<ε/6$, $ε<1/100$, admissible data exist at every sufficiently large $x$ with $\log b=x^ε$, initial $\log x₁=x^{ε/6}$, and $J≥T/\log b$. Set $t_0=10^6\log x$. The polar window selects $u∈[t_0,t_0²]$ with $R_{N₀}(e^u)-(T/J)R_1(e^u)≤e^{-t_0}$. Apply $⋆$ to the data with $\log x₁=u$. Division by $maJ$ leaves $f\log^5 b/(mJ)≤φ(N₀)\log^6 b/\sqrt x$. The factor $x^{-1/2}$ is the bound on $1/m$. The final scale comparison absorbs $φ(N₀)$ and $x^{-10^6}$, yielding $R_{N₀}(x)≤x^{8ε-1/2}$. [DataExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean) · [OneSidedCriterion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean)
8. **Exclude and reflect zeros.** For a possible zero $ρ$ to the right of one half, take $ε=(\min(\Reρ,1)-1/2)/51$ and $β=1/2+8ε<\Reρ$. Raise level $q$ to $M=18480q$. The residue class $a=9240q-1$ is its own inverse. Among its primes choose $d$ such that the quadratic twists have no zeros in the required box. The Mellin-transform residue at $s$ is the sum of the untwisted orders minus the twisted orders, divided by $φ(M)s(1-s)$. Real residues for $s>β$ are nonnegative, and Landau makes the residue at $ρ$ zero. A zero of the original character would supply a strictly positive order there. Reflecting $s\mapsto1-s$ gives the strip statement for all characters and its primitive restriction. At $q=1$, the principal character gives ζ. Its completed functional equation, $ζ(0)=-1/2$, and the gamma poles remove precisely the negative even trivial zeros from the zeta statement. [ZeroSymmetry.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/NumberTheory/ZeroSymmetry.lean) · [Public statements](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean)

## Unconditional compression target map

The pinned compact edition contains 794 Lean files and 76,149 code lines under `src/`. The tables cover `src/Lib/` (16 folders, 51,280 code lines) and `src/New/` (22 entries, 24,850 code lines). The latter has 21 folders and one top-level proof assembly file. Two further files at the root of `src/` contribute the remaining 19 code lines. [Compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) · [Guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/GUIDE.md) · [References](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md)

Physical lines include blanks and comments. Code lines contain at least one token outside comments. The Direct column counts distinct library modules imported directly by `New`. These imports reach 87 library modules directly and all 573 transitively.

| Lib folder | Files | Physical | Code | Direct | Source endpoint |
|---|---:|---:|---:|---:|---|
| General | 82 | 8,382 | 5,107 | 14 | DVR row determinant bound and imprimitive zero reflection. [BlockFittingBound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/Algebra/BlockFittingBound.lean) |
| Cyclotomic | 5 | 875 | 671 | 1 | One bounded integer controls the odd Sha lengths. [exists_length_shaOdd_le](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Cyclotomic/OddSha/OddShaBound.lean) |
| ClassField | 55 | 6,713 | 4,383 | 8 | Splitting characters, tame unitary characters, and paired local indices. [nonempty_splittingChar](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeCharacter/SplittingCharExists.lean) |
| CM | 11 | 1,868 | 1,249 | 5 | Chowla–Selberg period and a formal coefficient at a nonsplit prime. [FormalHeight](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/CM/FormalGroup/FormalHeight.lean) |
| Adelic | 56 | 7,171 | 4,336 | 8 | Evaluate free-level forms on double cosets and count dimensions. [DeltaForms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/DeltaForms.lean) |
| LocalGL | 23 | 3,220 | 2,265 | 6 | Label-character degrees and the Higman operator at auxiliary places. [LabelDegree](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/LocalGL/Green/LabelDegree.lean) |
| GLn | 16 | 1,740 | 1,102 | 1 | The mixed Cartan norm factors, and dual Weyl lattices have an integral isometry. [ClassSum](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/Dual/ClassSum.lean) |
| DiscreteSeries | 50 | 6,047 | 3,982 | 9 | Integrate against holomorphic minors to recover evaluation at the identity. [HolomorphicMinor](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/DiscreteSeries/Holomorphic/HolomorphicMinor.lean) |
| Shimura | 52 | 8,489 | 5,972 | 2 | Vanishing of descents forces the second-block period to vanish. [period_eq_zero](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Shimura/ComplexTheta/PeriodVanishing.lean) |
| Cohomology | 45 | 7,124 | 4,687 | 1 | Independence of Hodge–Tate images of point classes. [PointClass/GaloisRep](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Cohomology/PointClass/GaloisRep.lean) |
| PadicHodge | 37 | 5,867 | 3,792 | 4 | Local goodness via finite type and annihilation of inertia by X−1. [isGoodAt_iff](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/PadicHodge/Crystalline/GoodCriterion.lean) |
| PadicComparison | 24 | 3,517 | 2,366 | 0 | Natural period comparison with bijectivity in the proper charted case. [exists_period_map](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean) |
| GaloisRep | 32 | 4,321 | 3,234 | 4 | Attach Galois representations and compare local jumps and Frobenius to Hecke data. [sphericalCompat_std](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GaloisRep/Main/SphericalAllRanks.lean) |
| SiegelWeil | 13 | 2,312 | 1,700 | 4 | Theta integral equals mass times a sum over Lagrangians. [siegel_weil](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/SiegelWeil/Formula/SiegelWeilFormula.lean) |
| Weil | 67 | 9,502 | 5,924 | 18 | Rallis inner products and matching local kernels for seesaw periods. [RallisFormula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/CompactLift/RallisFormula.lean) |
| Analytic | 5 | 702 | 510 | 2 | Landau removes poles under a one-sided bound. A zero-density argument supplies a quadratic twist zero-free in a box. [PolarLandau](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean) · [ZeroFreeTwist](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean) |

| New entry | Files | Physical | Code | Role and source |
|---|---:|---:|---:|---|
| Data | 7 | 1,233 | 694 | Admissibility, CM fields, weights, place classes and existence. [DataExist](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean) |
| Curve | 12 | 1,525 | 1,106 | A. Formal CM jets and nonsplit-prime divisibility. [JetDivisibility](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/JetDivisibility.lean) |
| Columns | 7 | 1,376 | 975 | A. Integral ramified columns, spanning chains and their costs. [ChainValuation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean) |
| TwistedHecke | 8 | 1,304 | 948 | A. Elementary divisors and the cost of deep forms. [DeepFormCost](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/TwistedHecke/DeepFormCost.lean) |
| Core | 2 | 110 | 63 | A. Module-index and class-count estimates. [ModuleIndex](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Core/ModuleIndex.lean) |
| Seesaw | 21 | 3,143 | 2,102 | A. Match the theta chain with a scaled lift of the projected Poincaré series. [SeesawTheorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean) |
| Filling | 31 | 6,497 | 4,780 | B. Spread ramified columns across the space of good rows. [FillingTheorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean) |
| RealPlace | 18 | 3,117 | 2,328 | B. Archimedean local estimates for frame pairings and floor forms. [LocalTheorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/RealPlace/LocalTheorem.lean) |
| DiscreteSeries | 5 | 824 | 661 | B. Bessel functions and Gaussian-shape estimates in the real representation. [BesselExistence](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/DiscreteSeries/BesselExistence.lean) |
| Heights | 2 | 226 | 137 | B/C. Few translates, the auxiliary-scalar height, one determinant and the product formula. [OneDeterminant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean) |
| Rows | 19 | 3,231 | 2,252 | C. Identify lift volumes and bound their heights one stage at a time. [LiftVolumeHeight](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean) |
| Exchange | 31 | 4,258 | 3,012 | C. Exchange identities transport periods and build cruder integral rows to complete the basis. [CrudeRows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean) |
| Trace | 4 | 481 | 290 | C. Good idempotents, label rigidity, and transfer of good forms. [GoodIdempotent](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean) |
| GaloisRep | 1 | 59 | 45 | C. Uniqueness of occurring labels. [LabelUniqueness](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/GaloisRep/LabelUniqueness.lean) |
| Forms | 1 | 179 | 108 | C. The auxiliary pair, its conjugate kernel and its theta operator. [AuxiliaryPair](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Forms/AuxiliaryPair.lean) |
| SiegelWeil | 2 | 267 | 231 | C. Reflection sums and vanishing descents for auxiliary pairs. [AuxPairVanishing](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/SiegelWeil/AuxPairVanishing.lean) |
| Weil | 1 | 35 | 25 | C. Decay of real Fock coefficients. [FockCoeffDecay](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Weil/FockCoeffDecay.lean) |
| Selmer | 32 | 4,104 | 3,054 | C. Select twists with few congruences and bound the denominators of lift projections. [FitTwistsExist](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean) |
| Patching | 2 | 422 | 334 | C. The one-prime patching and tie used in the congruence estimates. [OnePrimeTie](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Patching/OnePrimeTie.lean) |
| Lift | 8 | 1,873 | 1,342 | C. Kummer-chart bounds, low jumps and tame exponents. [ExponentTheorems](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Lift/ExponentTheorems.lean) |
| Endgame | 4 | 480 | 299 | A/B/C, the finite prime-sum identity, the polar window and one-sided criterion. [LongForms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean) |
| Upstream proof assembly (file) | 1 | 204 | 64 | The height collision, one-sided prime bound, nonvanishing and reflection. [New/Main](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean) |
