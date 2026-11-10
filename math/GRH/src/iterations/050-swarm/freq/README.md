# 050 / freq: the long-range Möbius sawtooth, frequency by frequency

Labels: **[Lean]** proved (standard axioms only, no `sorry`). **[num]** checked numerically.
**[classical]** known, not formalized here. **[heur]** heuristic (explicit formula, stationary phase, or a
standard bilinear bound derived but not proved here).

Files:
- [Freq.lean](Freq.lean), built by [build.sh](build.sh) against the 047 and 050/mirror oleans. Every
  theorem prints `propext, Classical.choice, Quot.sound`.
- [freq.c](freq.c): segmented μ sieve plus per-frequency accumulation, with pthreads.
  `clang -O3 -mcpu=apple-m4 -o freq freq.c -lpthread`, then `./freq H JBANDS N1 N2 …`.
  `-DGTEST` builds a self-test of the closed-form partial Fourier sum G_X; its worst error against direct
  summation is 1e-9.
- [analyze.py](analyze.py), with outputs [out_run1.txt](out_run1.txt) (dyadic bands at 48 cutoffs from
  10⁶ to 10⁹) and [out_run23.txt](out_run23.txt) (regions, 48 cutoffs plus 10¹⁰, 1.25·10¹⁰ and
  1.6·10¹⁰). The raw data is in run1.txt, run2.txt and run3.txt.
- [zeros_coeffs.py](zeros_coeffs.py) → zeros.npz: the explicit-formula coefficient of every frequency
  for the first 300 zeros.
- [fractions.py](fractions.py) → [out_fractions.txt](out_fractions.txt): the frequencies regrouped by
  reduced fraction.

No reparametrisation was needed. μ is sieved segment by segment up to 1.6·10¹⁰. The exact check
W* = N·m(N) − 1 − M(N)/2 holds to 1e-7 at every cutoff.

## 0. Setup (exact)

    N·m(N) − 1 = Σ_{d≤N} μ(d){N/d} = M(N)/2 + F + L                                  (N > 1)
    F = Σ_{d≤√N} μ(d)ψ*(N/d),   L = Σ_{√N<d≤N} μ(d)ψ*(N/d),   ψ*(y) = −Σ_{h≥1} sin(2πhy)/(πh)

Here ψ* is ψ off the integers and 0 on them. Frequency h contributes
W_h = −(1/πh) Σ_{√N<d≤N} μ(d) sin(2πhN/d).

**[Lean] Freq.lean**
- `frac_walk`: Σ_{d≤N} μ(d)·(N mod d)/d = N·m(N) − 1.
- `frac_long`: Σ_{U<d≤N} μ(d)(N mod d)/d = N(m(N) − m(U)) − Σ_{e≤U}(M(N/e) − M(U)), with U = ⌊√N⌋.
  This is the long sawtooth read through the mirror.
- `mod_dft` / `frac_dft`: the sawtooth at a rational point is a finite sum of additive phases. For ζ a
  primitive d-th root of unity,
  (a mod d)/d = (d−1)/(2d) + (1/d)·Σ_{0<j<d} ζ^{ja}/(ζ^{−j} − 1).
- `walk_frequencies`: the walk is exactly a finite double sum of Möbius against additive phases,

      N·m(N) − 1 = Σ_{d≤N} μ(d)·[ (d−1)/(2d) + (1/d)·Σ_{0<j<d} e(jN/d)/(e(−j/d) − 1) ].

  The weight 1/(e(−j/d) − 1) = −½ + (i/2)cot(πj/d) is about d/(2πij) for small j. It is the discrete
  form of the coefficient −1/(πh) in ψ. Frequencies j and j + d coincide, so h is only defined mod d.

**[num] Regrouping by reduced fraction** (fractions.py; exact to 1e-10 for N ≤ 2·10⁴):

    N·m(N) − 1 = (M(N) − m(N))/2 + Σ_{2≤q≤N} (μ(q)/q)·K_q(N)·m_q(N/q)
    K_q(N) = Σ_{(a,q)=1} e(aN/q)/(e(−a/q) − 1)
    m_q(x) = Σ_{k≤x, (k,q)=1} μ(k)/k

Each frequency a/q multiplies a coprime walk at the reflected scale N/q. The weights are Vasyunin-type
cotangent sums. The content sits in the denominators q > √N, where the walks m_q are short and μ(q) at
large q carries everything. At N = 20000: q ≤ √N gives −0.06, q > √N gives +14.06, (M − m)/2 = 13.00, and
N·m − 1 = 27.01.

## 1. How the content is distributed over frequencies [num]

The pieces of N·m(N) − 1 have these sizes (51 cutoffs, 10⁶ … 1.6·10¹⁰):

| piece | rms / √N |
| --- | --- |
| N·m(N) − 1 | 0.176 |
| M(N)/2 (frequency 0) | 0.088 |
| L (d > √N) | 0.088 |
| F (d ≤ √N) | 0.0022 (≈ 0.19·N^{1/4} at 10¹⁰) |

M/2 and L each carry half of the walk. Both have corr 0.9998 with N·m − 1.

**The content is spread over all frequencies, with square-root decay; it is not concentrated.** The
dyadic bands [2^j, 2^{j+1}) of L, at 10⁸ ≤ N ≤ 10⁹, are:

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 12 | 16 | 20 | 23 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| rms/√N | .190 | .164 | .087 | .049 | .034 | .025 | .018 | .009 | .0021 | .0006 | .0001 | .00003 |
| rms·2^{j/2}/√N | .19 | .23 | .17 | .14 | .14 | .14 | .14 | .15 | .13 | .15 | .12 | .13 |

- From j = 3 up to j = 23 (h ~ 10⁷, far above √N), the band rms is 0.14·√(N/H). It does not stop at √N.
- The bands cancel each other. The regression shares of L are +1.50, −0.86, +0.37, … for j = 0, 1, 2.
  The h = 1 band alone has rms 2.2 × rms(L).
- Truncating at h < H leaves rms(L − partial) ≈ 0.2·√(N/H) for H ≥ 64. The remaining fraction of L is
  0.42, 0.23, 0.14, 0.081, 0.035 and 0.009 at H = 16, 64, 256, 1024, 4096 and 65536. Getting the residual
  below N^{1/4} takes H ~ √N.
- Bounding the frequencies h ≤ 64 one at a time (the triangle inequality) loses a factor of 4.5 to 10 in rms.

**Explicit formula** ([heur] derivation, [num] check). Frequency h carries
2Re Σ_ρ N^ρ c_h(ρ)/ζ′(ρ), with c_h(s) = −(1/πh)∫_1^∞ sin(2πhu)u^{−s−1}du and u = N/d.
- Σ_h c_h(ρ) = 1/(ρ−1) − 1/(2ρ) holds to 6e-12 for all 300 zeros. This is the Mellin factor of W, and it
  has no zero with Re s > 0. So **the frequency sum can never cancel a zero.**
- With 300 zeros, the predicted bands match the measured ones with corr 0.998, 0.995, 0.987, 0.974 for
  j = 0…3. The single frequencies h = 1, 2, 3 match with corr 0.995, 0.985, 0.982.
- Each zero is spread over h ≲ γ/2π, with |c_h| ≈ 1/(γ√h) and phase ≈ γ log h, so it behaves like a
  ζ-partial sum. The h = 1 coefficient is 2.0 × the zero's total coefficient for every γ.
  Σ_h |c_h| / |Σ_h c_h| ≈ 1.5·√γ. So a zero at height γ shows up first at frequency γ/2π, with stationary
  point d ≈ 2πhN/γ. Band H is fed by zeros with γ ≳ 2πH, which explains the √(N/H) law.

## 2. The frequency fold: where Poisson acts and where the content is [num]

The phase e(hN/d) moves hN/d² turns per unit d. So each frequency has its own fold, d_h = √(hN), and
h = 1 gives back the mirror's fold √N. Poisson in d sends d ∼ D to dual length hN/D², with phases
2√(hNm): Voronoi again, which is the mirror image of the pair (d, hN/d).

- **Region I**, h ≤ d²/N (d beyond the fold): dual length < 1, so there is nothing to reflect.
- **Region II**, h > d²/N: oscillating, so Poisson and van der Corput act.

| region (inside) | share of L | rms of the outside |
| --- | --- | --- |
| I(1/4): h ≤ d²/(4N) | 1.001 | 0.24·N^{1/4} |
| I(1): h ≤ d²/N | 0.997 | 0.15·N^{1/4} (fitted exponent ≈ 0.30) |
| I(4): h ≤ 4d²/N | 0.999 | 0.09·N^{1/4} |
| R(1/2): h ≤ d²/(2πN) | 1.000 | 0.28·N^{1/4} |
| R(3/4): h ≤ d^{3/2}/(2πN) | 0.966 | 1.2·N^{1/4} |
| R(7/8): h ≤ d^{5/4}/(2πN) | 0.815 | 4.8·N^{1/4} |

At N = 10¹⁰: L = −17168, I(1) = −17112, and the oscillating side is −56 = −0.18·N^{1/4}.

**The whole walk sits on the smooth side of the frequency fold.** The oscillating side is the only place
where the additive chain (Poisson, a functional equation) acts. It carries O(N^{1/4}), the same as the
short part F (both are ≈ 0.15–0.2·N^{1/4} at 10¹⁰). This sharpens the mirror's finding ("the
sawtooth piece is irrelevant for μ"). It is not only the short sawtooth that is irrelevant. In the long
sawtooth too, every frequency's content lies beyond its own fold √(hN), where e(hN/d) is a smooth weight.

## 3. Bilinear forms for the dominant cells [heur / classical]

Take a cell h, d ∼ D with D > √(hN), and set T = 2πhN/D ≤ 2πD. By stationary phase, e(hN/d) on d ∼ D is
a superposition of d^{−it} for t ∈ [T/2, T] with weight about 1/√T. So the cell is a Möbius Dirichlet
polynomial of length D at height T ≤ D: a long polynomial.

- **Type I** (Vaughan), Σ_{a≤A} α_a Σ_b e(hN/(ab)): Poisson in b has dual length (hN/D²)·a, which is < 1
  for small a. Only the zero frequency survives. With a smooth dyadic weight that term is
  non-stationary and small. The sharp cutoff d ≤ N, however, leaves a boundary term at d = N,
  ≈ (N/2πih)·Σ_{a≤A} α_a/a. That is the walk m at scale A again. This is 037's wall exactly: the signed
  sum over combinations just below N. Feeding a walk bound at scale A = N^α back in gives
  θ′ = 1 − α(1 − θ) > θ. That is the same no-fixed-point map as the mirror's θ ↦ (1+θ)/2.
- **Type II**, Σ α_a β_b e(hN/(ab)): Cauchy–Schwarz over a, then Kusmin–Landau in a for the differenced
  phase hN(b′−b)/(abb′), gives ≲ D·(B^{−1/2} + (D/hN)^{1/2}) = D·(B^{−1/2} + c·T^{−1/2}). The mean-value
  route via ∫c(t)A(it)B(it)dt gives the same D/√T. **This is a barrier, not slack.** A bilinear form
  resonating with one d^{it} attains it. A zero ρ = β + iγ at height ~T enters the cell as about D^β/√T,
  so a hypothetical zero with β ≈ 1 looks exactly like the Type II bound. Type II reaches D^θ iff
  T ≥ D^{2(1−θ)}.
- **Known estimates.**
  - Vinogradov/Vaughan with exponent pairs give power savings on the oscillating side
    (T ≥ D, region II and the short part). Examples are the bounds for Σ_{d≤√x} Λ(d)ψ(x/d) behind the
    Σ Λ([x/n]) results of Bordellès–Dai–Heyman–Pan–Shparlinski and Ma–Wu, at the level x^{1/2−δ}
    [classical, quoted from memory, not checked here].
  - Bourgain–Sarnak–Ziegler/Kátai needs e(f(pn) − f(qn)) to oscillate. For f = hN/n the derivative is
    hN|p−q|/(pqn²), which is < 1 in region I, so the criterion gives nothing there. In region II it
    gives only o(D).
  - Kloosterman-type phases appear only after Poisson in the Type II dual, so only in region II.
  - On the smooth side, the only unconditional saving is the Vinogradov–Korobov one,
    exp(−c(log N)^{3/5−ε}). A power saving there for heights T ≤ D^{2(1−θ)} would amount to a zero-free
    strip Re s > θ at those heights.

## 4. The obstruction, stated in mirror terms

1. **Truncation alone needs h ≤ N^{1−θ}** [classical, Vaaler]. Without cancellation in μ, cutting ψ at
   H costs ≍ N·log H/H. The Vaaler majorant contributes N/H, plus (1/H)Σ_h|Σ_{d≤N} e(hN/d)|, whose terms
   are ≍ N/h from d near N. So any bound N^θ must control every frequency h ≤ N^{1−θ}. For θ < 7/8 that
   is h ≤ N^{1/8}. For RH it is h ≤ N^{1/2}. (With μ's real cancellation the residual is only
   0.2·√(N/H), [num].)
2. **The cells that need zero-free input** [heur]. Write S_h(D) = Σ_{d∼D} μ(d)e(hN/d) with
   √N < D ≤ N and h ≤ N^{1−θ}. Walk exponent θ needs S_h(D) ≪ N^{θ−ε}. Type II can deliver this only
   where T = 2πhN/D ≥ D^{2(1−θ)}. What remains is the region

       R_θ = { (h, D) : D^{3−2θ} > 2πhN }.

   There, a zero with Re ρ > θ at height T ≤ D^{2(1−θ)} would be visible, so zero-free input is required.
   - **θ < 7/8:** R = {D > (2πhN)^{4/5}}, h < N^{1/4}/2π, heights T ≲ N^{1/4}. [num] 82% of the walk
     lies in this corner. The rest (rms 4.8·N^{1/4}, about 18% at 10¹⁰) is in principle Type II
     territory.
   - **RH (θ = 1/2):** R = the whole smooth side D > √(2πhN), heights up to D. [num] 100% of the walk
     lies there; the outside is 0.28·N^{1/4}.
3. **So the frequency route is a restatement, not a reduction.** Over all N, the heights in R_θ cover
   everything. Bounding R_θ is the zero-free strip Re s > θ, which 047 already shows is equivalent to
   walk exponent θ. The decomposition moves no zero, since Σ_h c_h(ρ) = 1/(ρ−1) − 1/(2ρ) ≠ 0. It only
   locates the zero information: on the far side of the frequency fold, in Möbius polynomials longer than
   their height. Liu's 0.874957 (049) must come from somewhere other than this decomposition. For RH there
   is nothing additive left to exploit, because the walk's entire mass lies where the dual Poisson sum is
   empty.

## Where it stops

- **Proved:** the sawtooth walk identity, its mirrored long half, the finite DFT of {a/d}, and the walk
  as an exact finite sum of Möbius against additive phases e(jN/d).
- **Numerical:**
  - the band profile: rms ≈ 0.14√(N/H) for H from 8 to 10⁷, with bands cancelling;
  - the explicit-formula match;
  - the fold split: the smooth side carries the whole walk, the oscillating side ~0.15·N^{1/4};
  - the R_θ shares;
  - the reduced-fraction regrouping.
- **Heuristic:** the Type I/II analysis, the D/√T barrier, and the R_θ region. A rigorous version would
  need the full Vaughan range bookkeeping.
- **Not progress on RH.** It is a clean negative result. The additive phases that Fourier expansion of ψ
  brings in are inert exactly where the walk lives.

**Most promising next step.** Make the outside of R_{7/8} rigorous: prove (on paper, then in Lean as an
inequality chain) that the cells with T ≥ D^{1/4} contribute ≪ N^{7/8−δ} by Vaughan + Type II. This would
turn the heuristic of section 4 into a localisation theorem: walk exponent 7/8 − δ is equivalent to a
bound on the corner D > (hN)^{4/5}, h < N^{1/4} alone. That corner is a family of Möbius polynomials at
heights ≤ N^{1/4}, much longer than their height. It is the natural object to compare with Liu's "worst
split" in 049, which lives at a critical zero class, not at a frequency. Be honest about the limit,
though. A single zero with Re ρ > θ already appears in the corner as N^{(Re ρ)}, so no averaging over h or
over heights (zero density) can replace a zero-free strip there. The localisation would say where the
strip is needed, not remove the need. At accessible N the split is not empty: 18% of the walk lies
outside the corner at 10¹⁰.

## Status

Historical Lean exact Fourier/sawtooth identities and finite numerical
localization. The uniform estimate at the identified corner remains open.
