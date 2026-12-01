# GRH for Dirichlet L-functions

The proof compares **the squared covolume of one family of theta lifts** from above and below. A prime-counting error enters only the upper bound. Subtracting the bounds leaves an inequality for that error. Dividing by the chain length $m≥\sqrt{x}$ puts the zero-free boundary at one half.

This presentation follows the compact Sernau edition of Levent Alpöge’s proof with Claude. Its source records credit Anthropic, PBC and carry the Apache 2.0 notice. [Attribution](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE)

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
   The coefficient four on $L$ is the one unit from A plus the three from C. The coefficient ten is twice B's logarithmic index constant. [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean)
7. **Expose the signed prime sum.** The sum of all top asks contains the extra term $a[J(\log x-\log x₁)/φ(N₀)+T(\log x₁-1-ℓ)]$. Subtracting $T\,\mathrm{mainAsk}$ removes it exactly. The constant $κ_{N₀}$ drops out of a difference. What survives is
   $$
     \mathrm{rem}=a[J(R_{N₀}(x)-R_{N₀}(x₁))+T R_1(x₁)] .
   $$
   For $0<ε/6$, $ε<1/100$, admissible data exist at every sufficiently large $x$ with $\log b=x^ε$, initial $\log x₁=x^{ε/6}$, and $J≥T/\log b$. Set $t_0=10^6\log x$. The polar window selects $u∈[t_0,t_0²]$ with $R_{N₀}(e^u)-(T/J)R_1(e^u)≤e^{-t_0}$. Apply $⋆$ to the data with $\log x₁=u$. Division by $maJ$ leaves $f\log^5 b/(mJ)≤φ(N₀)\log^6 b/\sqrt x$. The factor $x^{-1/2}$ is the bound on $1/m$. The final scale comparison absorbs $φ(N₀)$ and $x^{-10^6}$, yielding $R_{N₀}(x)≤x^{8ε-1/2}$. [DataExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean) · [OneSidedCriterion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean)
8. **Exclude and reflect zeros.** For a possible zero $ρ$ to the right of one half, take $ε=(\min(\Reρ,1)-1/2)/51$ and $β=1/2+8ε<\Reρ$. Raise level $q$ to $M=18480q$. The residue class $a=9240q-1$ is its own inverse. Among its primes choose $d$ such that the quadratic twists have no zeros in the required box. The Mellin-transform residue at $s$ is the sum of the untwisted orders minus the twisted orders, divided by $φ(M)s(1-s)$. Real residues for $s>β$ are nonnegative, and Landau makes the residue at $ρ$ zero. A zero of the original character would supply a strictly positive order there. Reflecting $s\mapsto1-s$ gives the strip statement for all characters and its primitive restriction. At $q=1$, the principal character gives ζ. Its completed functional equation, $ζ(0)=-1/2$, and the gamma poles remove precisely the negative even trivial zeros from the zeta statement. [ZeroSymmetry.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/NumberTheory/ZeroSymmetry.lean) · [Public statements](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean)

## Compression audit

Counts below use Lean files under each edition's `src/`. Physical lines include comments and blanks. A code line contains at least one token outside whitespace, line comments and nested block comments. Challenge files, axiom-print scripts and dependencies lie outside that scope.

| Corpus | Lean files | Physical lines | Code lines |
|---|---:|---:|---:|
| Alpöge archive, release 40e56bab | 175,187 | 17,374,215 | 15,531,759 |
| Sernau readable, entire src | 803 | 477,124 | 299,902 |
| ↳ Lib | 495 | 285,088 | 177,492 |
| ↳ New | 306 | 191,998 | 122,391 |
| Sernau compact, entire src | 794 | 112,827 | 76,149 |
| ↳ Lib | 573 | 77,850 | 51,280 |
| ↳ New | 219 | 34,948 | 24,850 |
| ↳ Main and Statements | 2 | 29 | 19 |
| ToN, four modules | 4 | 1,948 | 1,499 |
| ↳ Scales.lean | 1 | 324 | 253 |
| ↳ Background.lean | 1 | 442 | 307 |
| ↳ Pillars.lean | 1 | 850 | 658 |
| ↳ Main.lean | 1 | 332 | 281 |

The reading path through Scales, Pillars and Main is 1,192 code lines. The background atlas adds 307. The full count includes every theorem body, hypothesis, import, scope declaration, and axiom check. The original row comes from the release verifier's inventory. Both Sernau rows were measured from local checkout `72fead102f663d5c7a407964a13dc0cf9d977207`. Its compact README records the upstream kernel and Comparator checks against Lean 4.35.0 and Mathlib commit `56a00585`. The local verification here uses Lean 4.34.1. [Original release inventory](https://github.com/leanprover-community/riemann-hypothesis/blob/e50d09817ad81469f737e8f637561e6ccf86c670/verification/NOTES.md#size) · [Compact edition and checks](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)

## Source atlas

The complete declaration index records a path and SHA-256 for each of the 794 upstream files. Its 7,103 entries give the defining line, declaration kind and original spelling for every explicit lemma or theorem. Of these, 5,525 belong to Lib, 1,573 to New and five to Main. Open the referenced line for its original type and ambient variables. Definitions, instances and generated names are outside the index. [Declaration index](GRH/SourceIndex.tsv)

The direct imports from `New` reach 87 distinct library modules. Following their imports reaches all 573. The tables link a source endpoint in each folder. “Direct” counts distinct modules imported directly by `New`. The comparison layer reaches the proof transitively.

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

| New folder | Files | Physical | Code | Role and source |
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
| Main.lean | 1 | 204 | 64 | The height collision, one-sided prime bound, nonvanishing and reflection. [New/Main](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean) |

## What the Lean kernel checks here

- [Scales.lean](GRH/Scales.lean) defines the numerical data and the two ledgers. Its native proofs cancel the CM period, level term, logarithmic prime-sum main terms, main height and positive denominators. The arithmetic runs over a polymorphic ordered field. Rational specialization certifies the algebra without rounding the real parts of complex zeros.
- [Background.lean](GRH/Background.lean) gives typed interfaces to the sixteen upstream theories. Source citations identify the corresponding instances, general theorems or specialized consequences. `primeError` uses a finite sum, von Mangoldt weights, the quadratic symbol and the logarithmic derivative. `Polar` records the meromorphic continuation, growth, analyticity of the regularized transform at the edge, and residues of the transform.
- [Pillars.lean](GRH/Pillars.lean) proves the height rules from a common nonzero auxiliary scalar and local norm inequalities. It proves A/B selection, multiplies the individual C lift estimates, completes the basis, and applies the product formula to the reciprocal volume ratios. It exposes data existence, comparison estimates and the polar window. It proves the one-sided zero criterion from Landau, quadratic-twist avoidance and the residue formula.
- [Main.lean](GRH/Main.lean) composes those results once for all five public statements. `Interpretation` is an explicit input to the five theorems. It supplies the analytic functions and the data existence and geometric estimates needed to apply the proof. Axiom prints inspect the local proof terms. The original Mathlib interpretation and the proofs of the specialized background hypotheses live in the pinned upstream edition. The folder atlas covers the entire source tree. The native interfaces cover the named mathematical boundaries and leave internal upstream declarations to their defining files. [Compact guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/GUIDE.md) · [Upstream citation audit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md)

The clean verification run on Lean 4.34.1 completed all 18 invocations with zero errors and warnings. All 344 printed axiom sets were within the requested allowlist, including all 37 GRH checks. The two repository scans returned no Python files, Lean objects or Python cache directories. All 16 generated Lean objects were in `/tmp/ton_olean`.

## The GL(2) attack

Three inputs carry the arithmetic specific to GL(1).

1. **Residues that detect zeros.** The nonnegative prime weight uses nonsplitting in the imaginary quadratic field. The residue is a difference of zero orders. A quadratic twist zero-free in a box removes the negative orders there and makes the residue of an assumed zero visible. For GL(2), unitary-normalized prime traces can have either sign. Positivity of a squared trace can detect a Rankin–Selberg convolution with a different zero set. A candidate transform needs the sign of its real residues *and* a nonzero residue at the putative zero of the intended L-function.
2. **A long chain with controlled conductors.** The tame U(1) twist and its first m powers have the required conductor and congruence control. The height gain accumulates m times while the residual budget permits division by m. A quaternionic construction needs a comparable length at least √x and control of denominators simultaneously at every finite embedding.
3. **Two estimates for one covolume.** The definite-column/indefinite-row seesaw supplies the short family. The factorization of its twisted volumes, the completion to a basis, and the product formula force the opposing lower bound. The same row space, family and normalization must occur in both estimates. The field algebra and final division apply to a proposed quaternionic family as soon as these bounds are available.

In `GrandRHLiftObstruction`, v = log x, E is the main log-scale error and E₁ is its auxiliary error. `Star₂` asks for precisely this signed inequality for **every** eligible second scale u, using the same chain:

$$
m a\,[J(E(v)-E(u))+T E₁(u)] \;≤\; f a(\log b)^5,\qquad
u\in[10^6 v,(10^6 v)^2].
$$

Given the polar transforms, residue detection and sign, the scale comparison, and reflection for the dual representation, `grand_rh_of_gl2_theta_chain` proves that every zero in the unitary-normalized open strip has real part one half. Its proof selects a window point, divides (⋆₂), applies Landau, then reflects. Constructing the GL(2) tests and proving (⋆₂) for them are open obligations in this formalization.

Two project examples make the distinction testable. The historical Hurwitz-quaternion probe pairs a degree-six harmonic polynomial with the weight-eight, level-two form $f_8(z)=\eta(z)^8\eta(2z)^8$. At good primes it uses $a_p/p^{7/2}$. For the conductor-eleven curve $E_{11}: y^2+y=x^3-x^2-10x-20$, the weight-two normalization is $a_p/\sqrt p$. The local Brandt module certifies eigenvalues −2, −1, 1, −2 at 2, 3, 5, 7. These are coefficient identities. For each example the polar test, fitted chain and covolume comparison required by (⋆₂) remain to be constructed. [Historical f₈ probe](https://github.com/near-research-org/N/blob/ba39a26/benchmark/math/riemann/grand_rh_wall.py#L1-L11) · [Level-eleven Brandt module](BSD/QuaternionBrandt.lean) · [Curve model](BSD/EllipticCurve.lean)
