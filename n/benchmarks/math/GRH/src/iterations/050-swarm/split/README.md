# 050/split: are M and S large on the same character less often than the moment bounds allow?

Question. At the worst split, a zero-carrying character ψ has both
M(ψ) = N1^(-1/2) Σ_{n~N1} μ(n)ψ(n) and S(ψ) = N2^(-1/2) Σ_{n~N2} ψ(n) large.
Liu counts such ψ with the second moment of M and the fourth moment of S taken
separately. Is joint largeness rarer than that, and is there a mechanism one could prove?

## Answer

1. **In the proxy families, joint largeness is rarer than independence.** At q = 10^7, the
   characters in the top 1% for both |M|² and |S|² number 0.49× the independent
   prediction. In the top 0.3% they number 0.29×, and in the top 0.1% there are 0 where
   independence predicts 10. The t-aspect agrees. (Checked numerically.)
2. **The mechanism is multiplicative.** Σμψ n^(-s) is 1/L and Σψ n^(-s) is L, and their
   short pieces are pushed by the same small-prime values ψ(p), in opposite directions.
   Control coefficients confirm it (table 2): fixed random signs give exact independence,
   the plain coefficient 1 gives strong positive correlation, and Liouville λ (the opposite
   sign at every prime power) gives the strongest depletion. (Checked numerically; the
   mechanism itself is a heuristic.)
3. **The effect does not grow like a power of q.** The mixed-moment ratios settle as q
   grows (k = 2: 0.94, 0.88, 0.87 for q = 10^5, 10^6, 10^7). This fits an Euler-product
   effect, whose fluctuations are only on a log scale. No exponent is visible.
4. **At the real worst-split thresholds the proxy says nothing.** Nobody reaches the M
   threshold |M|² ≥ N1^δ, so the joint set is empty for a trivial reason. The moment bound
   allows about q^0.69 characters. That gap comes from the proxy having no adversarial
   (zero-carrying) characters. It does not come from joint structure.
5. **Simple provable mechanisms fail.**
   - Convolution cancellation inside M·S is only about 1%, a constant factor.
   - Cauchy–Schwarz on the product, with the large sieve, never lowers R: the zero answers
     by choosing a longer detector.
6. **A real lever.** A mixed second moment that beats the large sieve,
   Σ_ψ |MS|² ≪ U^(1+θ(s−1)) with θ ≤ 0.83 for every detector length U^s, s ∈ [1, 3/2],
   beats the record. With θ = 0 it reaches the 13/15 floor (table 5, in Liu's system rebuilt
   from 049). In the proxy the off-diagonal loss is absent: the observed behavior is θ = 0.
   But that is what any random-like polynomial does, and proving it is a large-values
   problem beyond the family length. (Heuristic, inside the 049 model.)

## Setup

- **Character family.** All q − 2 nonprincipal characters mod a prime q, for
  q = 10007, 100003, 1000003 and 10000019. Exact tables come from a primitive root and an
  index table, ψ_j(n) = e(−j·ind(n)/(q−1)). For each detector, the coefficients are binned
  by ind(n), and one FFT of length q − 1 gives the detector on every character at once.
  The family size plays the role of U, so U = q.
- **t-aspect.** ψ(n) = n^(−it), with t on a grid of spacing 0.5 in [T, 2T], for T = 10^4 and 10^5.
- **Lengths.** N1 = q^r, N2 = q^m. The worst split at the critical class
  (δ = 0.38858, x = 1/2, κ = 0.74991) comes from the count.py formulas
  ([worstsplit.py](worstsplit.py)). It is t* = 1.1242, r* = 0.7156, m* = 0.4086, and its
  thresholds are |M|² ≥ U^(δr) = U^0.278 and |S|² ≥ U^(δm) = U^0.159. Other splits with
  r + m = t* were checked, and also (2/3, 1/3) and (1, 1/2). They give the same picture
  ([out_small.txt](out_small.txt), [out_big.txt](out_big.txt)).
- **Pairs.** |M(ψ̄)| = |M(ψ)|, so every count comes in conjugate pairs and is even.

## Tables

**1. Worst split: dependence between |M|² and |S|².** The k columns give
E|M|^2k|S|^2k / (E|M|^2k · E|S|^2k). The p columns give joint/independence (Np²) for the
two top-p sets.

| family | N1 | N2 | k=1 | k=2 | k=3 | p=3% | p=1% | p=0.3% | p=0.1% |
|---|---|---|---|---|---|---|---|---|---|
| q=10^5 | 3786 | 110 | 0.991 | 0.940 | 0.748 | 0.89 | 6/10 | 0/0.9 | – |
| q=10^6 | 19669 | 283 | 0.990 | 0.877 | 0.590 | 0.80 | 0.38 | 4/9 | 0/1 |
| q=10^7 | 102191 | 725 | 0.990 | 0.870 | 0.563 | 0.78 | 0.49 | 26/90 | 0/10 |
| T=10^5 (t-aspect) | 3786 | 110 | 0.988 | 0.882 | 0.612 | 0.77 | 0.55 | 0/1.8 | – |

Shuffling S against M gives k=1 ratios of 1.000 ± 0.006 for q ≥ 10^5.

**2. Controls at q = 10^7.** The long detector's coefficient is swapped, and S stays the
same ([analyze.py](analyze.py)).

| long coefficient | Spearman | joint/indep at 1% | at 0.3% | k=3 ratio |
|---|---|---|---|---|
| μ (the real detector) | +0.002 | 0.49 | 0.29 | 0.56 |
| random ±1 on squarefrees (not multiplicative) | −0.000 | 0.96 | 1.16 | 1.00 |
| Liouville λ | −0.022 | 0.07 | 0/90 | 0.11 |
| 1 (same Euler direction as S) | +0.220 | 30.7 | 89 | 22.6 |

**3. Joint distribution at q = 10^7, worst split.** Counts are shown as observed/expected
under independence, in quantile bins ([grid.py](grid.py)). Rows are |M|² bins and columns
are |S|² bins.

```
              0-50%        50-90%        90-99%      99-99.9%      top 0.1%
   0-50%   2505889/2500002 1994044/2000004 449368/450000  45494/45000   5212/5001
  50-90%   1996244/2000003 1601516/1600004 361428/360000  36800/36000   4020/4001
  90-99%    446888/450000   363860/360000   81264/81000    7254/8100     734/900
99-99.9%     45794/45000     36472/36000     7276/8100      422/810       36/90
top 0.1%      5190/5001       4118/4001       664/900        30/90         0/10
```

The joint corner is depleted, and the missing mass moves to "one large, the other small".

**4. The real zero-detection thresholds** (V1 = N1^δ, V2 = N2^δ at the worst split)

| q | V1 | V2 | #\|M\|²≥V1 | #\|S\|²≥V2 (log_q) | S 4th-moment bound (log_q) | M 2nd-moment bound (log_q) | joint | max\|M\|² overall / on the S-large set |
|---|---|---|---|---|---|---|---|---|
| 10^5 | 24.6 | 6.21 | 0 | 958 (0.596) | 0.763 | 0.679 | 0 | 14.2 / 4.97 |
| 10^6 | 46.6 | 8.97 | 0 | 4024 (0.601) | 0.758 | 0.686 | 0 | 20.9 / 5.56 |
| 10^7 | 88.4 | 12.93 | 0 | 17282 (0.605) | 0.753 | 0.690 | 0 | 34.9 / 5.67 |

- The S-large set is genuinely populated, at about q^0.60.
- On that set, M behaves like a typical Gaussian sample that is slightly shrunk: the mean
  of |M|² is 0.55 against 0.61 overall.
- Its maximum, about 5.7, is more than 15 times below V1.
- Scaling the thresholds down (V1 = q^(θr), V2 = q^(θm), [out_big.txt](out_big.txt)) gives,
  at q = 10^7 and θ = 0.2, a joint count of 46 against 87 for independence and 6·10^5 for
  the moment bound. Almost all of the gap to the moment bound is the Gaussian tail of the
  M marginal. The joint/independence factor is 0.4–0.6, and its log_q does not settle to a
  fixed negative value as q grows.

**5. What a joint second moment would be worth.** This uses Liu's exponent system rebuilt
in 049; the baseline here reproduces 0.874957 ([mixrecord.py](mixrecord.py)). By
Cauchy–Schwarz,
#{|M|² ≥ U^(δr), |S|² ≥ U^(δm)} ≤ Σ_ψ|MS|² / U^(δs), with s = r + m.
The zero may choose any detector length s ≥ t, so the short count becomes
sup_{s≥t} min(separate(s), mixed(s)).

| hypothesis on Σ_ψ \|MS\|² for s ∈ [1, 3/2] | θ (record) |
|---|---|
| large sieve U + U^s (what is proved) | 0.874957 (no change at any class, [mixed.py](mixed.py) (2)) |
| U^(s − η), η = 0.02 | 0.874957 |
| U^(s − η), η = 0.025 / 0.05 / 0.1 | 0.874824 / 0.874085 / 0.872650 |
| U^(1 + θ'(s−1)), θ' = 0.85 | 0.874957 |
| θ' = 0.83 / 0.80 / 0.75 / 0.5 | 0.874939 / 0.874789 / 0.874507 / 0.871888 |
| θ' = 0 (no off-diagonal; what the proxy shows) | 0.866667 = 13/15 (the floor) |

Proxy fact: at q = 10^7 and s = 1.124, N1N2/q = 7.4, so the large sieve allows an
off-diagonal 7.4 times the diagonal. The measured E|MS|² equals 0.990·E|M|²E|S|², and the
pure diagonal ratio Σc(n)²/(N2 Σμ²) is 0.989–0.992 ([mixed.py](mixed.py) (1)). So the
off-diagonal is zero to within about 0.5%. The same holds at s = 1.5 (split (1, 1/2):
ratio 0.990).

## Mechanisms examined

- **Identity / convolution cancellation.** M·S = (N1N2)^(-1/2) Σ c(n)ψ(n), with
  c(n) = Σ_{ab=n, a~N1, b~N2} μ(a). The divisors d of n allowed in this window span a
  multiplicative width of at most 2, so the identity μ*1 = δ leaves almost nothing. The
  measured diagonal is Σc² = 0.99 × (independent value) for every (N1, N2) tested. It is a
  constant, not a power. (Checked numerically.)
- **Euler-product opposition.** This is the source of the measured depletion, as table 2
  shows. It acts through ψ(p) at small primes, whose log-Euler-product has variance of
  about ½ log log N. That explains why the effect is a constant or log-power effect that
  levels off as q grows, and not a power of q. It cannot be pushed to power-size
  thresholds by pretentiousness: Halász-type structure needs |Σψ| ≥ N/(log N)^c, but the
  zero only gives |Σ_{n~N2}ψ(n)| ≈ N2^0.69. (Heuristic.)
- **Cauchy–Schwarz on the product with proved inputs.** Proved inputs give no gain.
  - Large sieve: count ≤ U^(s(1−δ)). That beats the separate bound only for
    s < 1/(1 − δ/3) ≈ 1.149. The zero then moves to a longer s, so R is unchanged at every
    class (checked over a grid of (δ, x)).
  - Hölder Σ|M|²|S|² ≤ (Σ|M|⁴)^(1/2)(Σ|S|⁴)^(1/2): N1² = U^1.43 gives U^1.216, which is
    worse than the large sieve's U^1.124.
  - Pointwise Burgess on S (|S|² ≤ q^0.358 at m = 0.41) times Σ|M|² gives U^1.358, also
    worse.
- A crude small-prime proxy, Re Σ_{p≤N2} ψ(p)p^(−1/2), correlates with neither |M| nor |S|
  (|corr| < 0.03). The depletion is real (table 2), but this proxy does not capture it.
  The right proxy probably needs n^(it) twists and 1/p weights. Not pursued.

## Where it stops

- The proxy cannot test the worst case. Every family-wide mean value over all characters
  mod q behaves like a random one, so "the mixed moment has no off-diagonal" (θ' = 0) is
  what Montgomery's large-values conjecture predicts for any non-structured polynomial. It
  is not evidence that it can be proved.
- The large sieve is sharp for general coefficients. A proof of θ' ≤ 0.83 must use the
  structure of μ in the off-diagonal:
  - character aspect: ab ≡ a'b' (mod q) with ab ≠ a'b', which leads to Σ μ(a)μ(a')
    weighted by a lattice count depending on a'·ā mod q, a Kloosterman-fraction-type sum;
  - t-aspect: ab/(a'b') = 1 + O(1/T), additive-energy territory of the Guth–Maynard kind.
- θ' = 0 would give the density hypothesis for the family, so the full statement is at
  least as hard as DH there. Only θ' ≤ 0.83 at lengths U^1.12 is needed for a record.

## Single most promising next step

Test, and then try to prove, the off-diagonal saving at the actual worst split:
Σ_{a,a'~N1} μ(a)μ(a') · #{b,b'~N2 : ab ≡ a'b' (mod q), ab ≠ a'b'} = o((N1N2)²/q) with a
power saving, at N1 = q^0.72 and N2 = q^0.41 (it needs θ' ≤ 0.83, i.e. about
U^(−0.021)). This is a Möbius sum against Kloosterman-fraction weights at length q^0.72.
Then read Liu §34.3 and OpenAI (5.5) to check whether the real family's off-diagonal has
the same shape. If it is energy-type (t-aspect), the step is a Guth–Maynard-style input,
not a congruence count.

## Files

- [worstsplit.py](worstsplit.py): the worst split (t*, r*, m*) from count.py's formulas.
- [joint.py](joint.py): the exact character tables, moments, tail and threshold tables for
  five splits. Output is in [out_small.txt](out_small.txt) and [out_big.txt](out_big.txt).
  It writes worst_q.npz; the q = 10^7 file was deleted to save 73 MB, and rerunning
  `joint.py 10000019` (50 s) recreates it.
- [analyze.py](analyze.py): the controls (μ, random signs, λ, 1), mixed moments k ≤ 3, and
  conditional statistics at the real thresholds. Output is in
  [out_analyze.txt](out_analyze.txt).
- [grid.py](grid.py): table 3.
- [taspect.py](taspect.py): the t-aspect check. Output is in [out_taspect.txt](out_taspect.txt).
- [mixed.py](mixed.py): (1) the diagonal convolution cancellation; (2) the Cauchy–Schwarz
  product bound in the count model; (3) R under H(η). Output is in [out_mixed.txt](out_mixed.txt).
- [mixrecord.py](mixrecord.py): the record θ under H(η) and H'(θ') in Liu's full system.
  Output is in [out_mixrecord.txt](out_mixrecord.txt).

Run everything with `uv run -q --with numpy --with scipy python -B <script> [args]`.
Each run takes under a minute.

## Status

Proxy-family numerical evidence and a proposed mechanism. No analytic saving
for the actual worst detector split was established.
