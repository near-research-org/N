# 050/beurling: what the integer chain adds

A Beurling system keeps glyph N1's composition (a free commutative monoid on the
glyphs) and keeps a chain that respects composition (W < V ⇒ WX < VX, i.e. real
sizes ≥ 1). It drops **distributivity**, the one law in N1 that ties 𝒩 to
composition. This folder sorts our results by which side of that line they fall on,
builds explicit systems where RH fails, and finds the first chain law that rules
them out.

## Summary

1. **Composition-only results hold in every Beurling system.** The fold, the
   see-through count and the stacking are now proved in Lean for an arbitrary free
   commutative monoid with sizes ([BeurlingFold.lean](BeurlingFold.lean), standard
   axioms only). The fold, stacking and inverse stacking also check exactly in all
   12 numerical systems. Half of the θ dictionary carries over: walk exponent θ ⇒
   no zeros with Re s > θ. The mirror edge 1 − θ does not.
2. **RH fails in systems whose integer count is far better than √x.** System A has
   a provable zero of ζ_A at s = 0.8 and a walk L_A(10⁸) = −734 340 = −73·√x,
   while its integer count stays within 142 of c·x + d over [10⁷, 10⁸].
   For ℕ, L(10⁸) = −3 884 = −0.39·√x.
3. **First chain law that fails (found here): the ◆-alternation law.** "W contains
   ◆ ⇔ 𝒩W does not contain ◆", which is equivalent to pos(◆W) = 2·pos(W). It is
   distributivity for one glyph and one step. It holds in ℕ and fails in A at
   chain place 6. On paper, any Beurling system that obeys it has **no real zero
   in (0, 1)**, and that is exactly how A fails. It says nothing about complex
   zeros.
4. **The two-point shift law is independent of RH among Beurling systems.**
   - System D (doubled primes) has no zeros right of 1/2 but violates the shift
     law: Σλλ′/N = 0.87.
   - System Ap (RH false, zero at 0.8) satisfies it: Σλλ′/N = 0.0022, which equals
     the predicted bias² term ≈ N^{2β−1}/N.
   - ℕ gives Σ_{n≤10⁸} λ(n)λ(n+1) = −3 917.

   The shift law needs additive structure (its proof uses n ↦ an + b), but it is
   not the additive input RH needs.

## The systems

Each system's generalized primes are built so that the prime count tracks a chosen
density with a controlled error E(x). For prime-count density ρ(u),
log ζ_B(s) = ∫u^{−s}ρ(u)du + ∫u^{−s}dE + (prime-power terms), and the last two
terms are holomorphic on Re s > 1/2 when E is small. The density
(1 − u^{β−1})/log u gives ∫ = log((s−β)/(s−1)) **exactly**. So:

| name | primes | ζ right of Re s = 1/2 | status of that claim |
| --- | --- | --- | --- |
| ℕ | 2, 3, 5, … | ζ (no zeros, if RH) | — |
| A(β) | p_k = Li_β⁻¹(k − ½), Li_β(x) = ∫₁ˣ(1−u^{β−1})/log u | (s−β)/(s−1)·e^{H}: **one zero, at β** | proved (|E| ≤ ½) |
| Aj(β) | p_k = Li_β⁻¹(k − U_k), U_k uniform | same | proved (|E| ≤ 1) |
| A*(β) | A, with Riemann's correction Σμ(k)/k·Li_β(x^{1/k}) | same, and H is holomorphic on Re s > 0 | proved (error O(log log x)) |
| Ap(β) | Poisson points with intensity (1−u^{β−1})/log u | same | almost surely |
| B(β,u₀) | ℕ with primes > u₀ deleted along (u^{β−1}−u^{−1})/log u | ζ(s)·(s−β)/s·e^{H}: **adds a zero at β** | proved (E ≪ x^{β−0.475}) |
| C | p_k = Li₀⁻¹(k − ½) | s/(s−1)·e^{H}: no zeros | proved |
| D | q_k = Li₀⁻¹(2k − 1), each taken twice | (√(s/(s−1))·e^{H/2})² : no zeros | proved |

B(β, 1000) is ℕ below 1019: every word < 1019 and its chain place are the same as
in ℕ, and the sizes are integers. It is an ℕ-sieve of the same kind Broucke,
Debruyne and Révész use (below). The "proved" entries are short arguments on paper,
not Lean.

Code: [systems.py](systems.py) (constructions), [walks.py](walks.py) (all
measurements, `uv run -q --with numpy --with scipy python -B walks.py 1e8`),
[show.py](show.py), [plot.py](plot.py), [probe_shift.py](probe_shift.py),
[alternation.py](alternation.py). Raw output: `results_100000000.json` and
`results_10000000.json`.

## 1. What holds in every Beurling system

**Proved in Lean** ([BeurlingFold.lean](BeurlingFold.lean); run `./build.sh`;
`#print axioms` gives propext, Classical.choice, Quot.sound; no sorry). Words are
`α →₀ ℕ` for an arbitrary glyph type α, and sizes are any `sz : α → ℝ` with `sz ≥ 1`.

- `fold_free`: Σ_{d ≤ w} (−1)^{level d} = [w see-through]. This is 041's
  `directions_pair_off` with no integers in it.
- `folded_walk_free`: over any finite set of words, the folded walk counts its
  see-through words.
- `seeThrough_count`: #{see-through, size ≤ x} = #{words of size ≤ √x}. So the
  folded walk up to x is N_B(√x) in every Beurling system. The square scale is
  pure composition plus multiplicative sizes.
- `stacking`: L(x) = Σ_{|U| ≤ √x} M(x/|U|²). This is 046's
  `walk_stacks_class_walks` for every Beurling system.

**Checked numerically.** In all 12 systems at 12 cutoffs up to 10⁸, the following
are exact:
- fold: Σ_{d ≤ x} λ(d)·N(x/d) = N(√x);
- stacking;
- inverse stacking: M = Σ μ(U)·L(x/UU).

**On paper (not Lean): the dictionary.**
- 047's ClassBound uses only Σ_U |U|^{−1−2ε} < ∞, which is ζ_B(1 + 2ε) < ∞.
- NoZerosRight uses only Abel summation, Σμ_B(n)n^{−s} = s∫M_B(x)x^{−s−1}dx.

So in any Beurling system with N_B(x) = O(x), a walk exponent θ gives ζ_B ≠ 0 on
Re s > θ. The numbers show this edge is sharp: the fitted walk exponents are
0.801 (A(0.8)), 0.900 (A(0.9)), 0.806 (B(0.8,1)) and 0.903 (B(0.9,1)). Each equals
the zero.

**Fails in Beurling systems:**
- **Reflect** (s ↔ 1 − s). There is no functional equation: ζ_A has one zero at
  0.8 and none at 0.2. This is the first link of 047's chain that fails, but it is
  not on the hard path, since it only clears the left half.
- **OpenAI's 7/8 strip.** A(0.9) has a zero at 0.9 > 7/8. The OAI proof
  (`OAI/NumberTheory/DirichletL/`) runs through Poisson, GaussSum, Reciprocity,
  EisensteinTheta and characters mod q. Those are residue classes, i.e. additive
  structure, which a Beurling system lacks.
- **shift_law**, see §4.

## 2. The walk in a Beurling system where RH fails (x ≤ 10⁸)

| system | zero | words ≤ 10⁸ | c | max\|N − cx − d\| on [10⁷,10⁸] | L(10⁸) | L/x^β | L/√x | share L>0 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ℕ | — | 10⁸ | 1 | 0.5 | −3 884 | — | −0.39 | 0 |
| A(0.8) | 0.8 | 19 523 052 | 0.1952 | 142 | −734 340 | −0.292 | −73.4 | 0 |
| Aj(0.8) | 0.8 | 20 549 012 | 0.2055 | 203 | −703 392 | −0.280 | −70.3 | 0 |
| A*(0.8) | 0.8 | 16 853 967 | 0.1685 | 119 | −873 411 | −0.348 | −87.3 | 0 |
| Ap(0.8) | 0.8 | 17 694 487 | 0.1769 | 1 568 | −799 487 | −0.318 | −80.0 | 0 |
| A(0.9) | 0.9 | 9 421 644 | 0.0942 | 78 | −1 943 914 | −0.123 | −194 | 0 |
| B(0.8,1) | 0.8 | 20 325 941 | 0.2033 | 126 | −822 575 | −0.328 | −82.3 | 0 |
| B(0.8,1000) | 0.8 | 88 955 600 | 0.889 | (transient)¹ | −125 960 | −0.050 | −12.6 | 0 |
| B(0.9,1) | 0.9 | 11 039 759 | 0.1104 | 188 | −1 881 093 | −0.119 | −188 | 0 |
| C | — | 160 439 338 | 1.604 | (transient)¹ | −1 518 | — | −0.15 | 0 |
| D | — | 123 875 543 | 1.239 | 6 609 | −1 985 | — | −0.20 | 0.11 |

¹ A slowly converging lower-order term (from e^{H} with large constants) makes a
linear fit on one decade poor. The error shrinks from decade to decade (B(0.8,1000):
44 153 → 35 041 → 12 870).

- L/x^β settles to a constant in every A and B system (A(0.8): −0.279, −0.286,
  −0.289, −0.291, −0.292, −0.292 at 10³…10⁸). The walk is the zero, visibly.
- **The integer count is not the issue.**
  - In A, A* and B(·,1) the count error over the top decade is 78–203, against
    √x = 10⁴.
  - Measured exponents of the count error are 0.0–0.37 (numerical only).
  - Literature:
    - DMV (2006) build systems with N(x) = cx + O(x^θ), θ > 1/2, and large prime
      oscillation.
    - Broucke–Debruyne–Révész ([arXiv 2309.01567](https://arxiv.org/abs/2309.01567),
      Thm 1.3) build, **assuming RH**, discrete systems with an integer error below
      x^{1/2} and a prime exponent α ∈ (1/2, 2/3). They delete primes, like B.
    - Hilberdink: max(α_π, β_N) ≥ 1/2. This allows our systems, since α_π = 0.8.
  - Our deterministic A* looks better than any unconditional construction we know.
    But the numbers cannot determine an exponent, so this is not a claim.
- So **"N(x) = cx + small" does not imply RH**. The continuous model shows this
  sharply: dN = δ₁ + (1−β)dx gives N(x) = (1−β)x + β exactly, and ζ = (s−β)/(s−1).
  Whether the zero is to the right of 1/2 depends only on the density: RH holds
  iff c ≥ 1/2. ℕ has c = 1, but its sawtooth −{x} is what actually matters.

![walks](walks.png)

## 3. The first chain law that fails: ◆-alternation

Go up the N1 ladder from composition toward distributivity and test each rung
against A:

| rung (N1 statement) | ℕ | A, Ap, A* | B(0.8,1000) | kills A's zero? |
| --- | --- | --- | --- | --- |
| fold, stacking, inverse stacking | ✓ | ✓ (Lean, numerics) | ✓ | no |
| chain respects composition | ✓ | ✓ (axiom) | ✓ | no |
| N(x) = cx + O(small) | ✓ | ✓ (error ≤ 203 to 10⁸) | ✓ | no |
| chain shift law Σλ(W)λ(𝒩W) = o(N) | ✓ | ✓ (Ap: 0.0022) | ✓ (−0.0000) | no |
| **◆-alternation: W ∋ ◆ ⇔ 𝒩W ∌ ◆** | ✓ | **✗ at place 6** (Ap: 4) | **✗ at place 1019** | **yes, all real zeros** |
| pos(WV) = pos(W)pos(V) (full distributivity) | ✓ | ✗ (pos(p₁p₂) = 8 ≠ 6) | ✗ (6·170) | ⇔ ℕ |

[alternation.py](alternation.py): up to 10⁶, the law holds at 100% of chain
places in ℕ and at 49.9–50.4% in A, Ap, B and C, which is chance level.

**Proposition (proved on paper, not in Lean).** Let a Beurling system with words
n₁ = 1 < n₂ < ⋯ have a glyph ◆ of size p with ◆ | n_k ⇔ k even. Then:

1. η(s) := Σ(−1)^{k−1} n_k^{−s} converges and is holomorphic on Re s > 0. To see
   this, pair the terms: |n_{2k−1}^{−s} − n_{2k}^{−s}| ≤ |s|∫ u^{−σ−1} over
   [n_{2k−1}, n_{2k}].
2. For Re s > 1 the ◆-words are exactly the even places, so
   η = ζ_B − 2p^{−s}ζ_B = (1 − 2p^{−s})·ζ_B. Hence ζ_B = η/(1 − 2p^{−s}) is
   **meromorphic on Re s > 0 with no counting hypothesis at all**.
3. For real 0 < σ < 1, η(σ) is an alternating series with decreasing terms, so
   η(σ) ≥ 1 − n₂^{−σ} > 0. Hence **ζ_B(σ) ≠ 0**.
4. The law forces n_{2k} = p·n_k. Together with N(x) ~ cx this forces p = 2, and
   then ζ_B(σ) < 0 on (0, 1).

This is the classical proof that ζ has no real zeros in (0, 1), via η > 0, and it
uses only one N1 law: 𝒩 flips whether ◆ is present. It is also where 046's sign
comes from. The direction walk's main term is U/ζ(1/2) with ζ(1/2) < 0, so L stays
negative, and ζ(1/2) < 0 is item 4 of the proposition at σ = 1/2.

So the **minimal additive input that removes our counterexample** is the
◆-alternation law. It is the ◆ instance of 032's gear law ("each glyph p is a gear
of period p on the chain"). The gear law for every glyph is full distributivity,
which by Erdős' theorem on increasing multiplicative functions gives ℕ.

**Where it stops.**
- The alternation law says nothing about complex zeros ρ = β + iγ. DMV-type systems
  have only complex zeros, so they are not excluded.
- We do not know whether any Beurling system other than ℕ obeys the law exactly.
  It is a strong pointwise constraint: with O(x) the ◆-free count,
  O(x) − Σ_{j≥1}O(x/2^j) ∈ {0, 1} for every x.

## 4. The shift law in Beurling systems

The analogue is Σ_k λ(n_k)λ(n_{k+1}) over consecutive words on the chain. Ratios
are Σ/#words:

| system | RH-type? | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |
| --- | --- | --- | --- | --- | --- | --- |
| ℕ | yes | 0.0111 | 0.0007 | −0.0011 | −0.0002 | −0.0000 (Σ = −3 917) |
| D (doubled primes) | **yes** | 0.795 | 0.826 | 0.845 | 0.860 | **0.871** |
| C | yes | −0.026 | −0.011 | −0.008 | −0.005 | −0.0036 |
| Ap(0.8) (Poisson) | **no** | 0.090 | 0.028 | 0.011 | 0.006 | **0.0022** |
| B(0.8,1) | no | 0.058 | 0.019 | 0.012 | 0.006 | 0.0026 |
| B(0.9,1) | no | 0.156 | 0.091 | 0.075 | 0.059 | 0.041 |
| A(0.8) (lattice primes) | no | −0.174 | −0.183 | −0.162 | −0.140 | −0.118 |

- **D violates the shift law while satisfying RH.** Every word has a twin of
  exactly the same size and level, so neighbours on the chain usually share their
  direction. The shift law is therefore not a consequence of composition plus
  counting. It needs additive structure. In ℕ the OAI proof
  (`OAI/NumberTheory/TwoPoint/`: MRT short intervals, `affineSum` over a₁n+b₁,
  a₂n+b₂) uses p(n+1) = pn + p, which is distributivity.
- **RH failure does not violate it.** A real zero at β gives λ a local bias
  m(x) ≍ x^{β−1}, and the shift sum is ≈ Σ m² ≍ N^{2β−1} = o(N). For Ap(0.8) the
  bias² prediction at 10⁸ is 0.0022 and the observed ratio is 0.0022. So the
  analogue holds, with a power saving of N^{−2(1−β)}.
  - Heuristic: only a near-square-root shift law, Σλλ′ ≪ N^{1/2+ε}, would start to
    see zeros, and only those with β > 3/4.
- **Side finding.** "Lattice" primes (A, Aj, A*: one prime per unit of Li) create
  a real anti-correlation between neighbours: −0.12 at 10⁸, decaying slowly.
  Poisson primes with the same zero do not ([probe_shift.py](probe_shift.py): at
  chain distance 1 the correlation is −0.14 deterministic vs +0.005 Poisson).
  Removing the small primes does not remove it, so it comes from the
  regularly spaced large primes, not from the zero.

Over Beurling systems, RH and the two-point shift law are independent: D has RH
without the shift law, and Ap has the shift law without RH.

## Honest status

| claim | status |
| --- | --- |
| fold, see-through count, stacking in every Beurling system | **proved in Lean** |
| inverse stacking in Beurling systems | checked numerically (exact, 12 systems × 12 cutoffs); not in Lean |
| ζ_A, ζ_{A*}, ζ_B have a zero at β; C, D have none right of 1/2 | proved on paper (short); not Lean |
| walk exponent θ ⇒ no zeros on Re s > θ, any Beurling system | on paper (047's ClassBound + NoZerosRight carry over verbatim) |
| L_A ≍ x^{0.8}, L_A ≍ x^{0.9}; count error ≪ √x in range | numerical, x ≤ 10⁸ |
| ◆-alternation ⇒ no real zeros in (0,1), continuation to Re s > 0 | proved on paper (classical η argument); not Lean |
| shift law independent of RH over Beurling systems | numerical (D: 0.87; Ap: 0.0022), with a clear mechanism |
| progress on RH for ℕ | **none**. This locates the additive input; it does not supply it. |

## Most promising next step

Test whether **one gear is enough**: try to build a Beurling system that obeys the
◆-alternation law exactly (greedy rounding of a DMV-type density under the
constraint O(x) − Σ_j O(x/2^j) ∈ {0, 1}) and has a complex zero pair 0.8 ± iγ.
- If such a system exists, the minimal additive input is more than one glyph's
  distributivity, and the next rung is the ▲-gear (period 3).
- If the constraint makes it impossible, then "𝒩 flips ◆" alone yields a zero-free
  statement off the real axis. That would be a genuinely new N1 law.

A cheap first experiment: run the η-positivity argument with complex s for
ℕ vs A* and measure how far off the real axis η(s) ≠ 0 can be certified from
the alternation alone.

Sources: [Broucke–Debruyne–Révész, Some examples of well-behaved Beurling number systems](https://arxiv.org/abs/2309.01567);
[Diamond–Montgomery–Vorhauer, Beurling primes with large oscillation, Math. Ann. 334 (2006)](https://deepblue.lib.umich.edu/handle/2027.42/46253);
[Broucke–Debruyne–Vindas, Beurling integers with RH and large oscillation](https://arxiv.org/abs/2004.11501).

## Status

Historical Lean fold/stacking identities and finite records; the analytic
counterexamples are classical prose arguments. The integer η application
was later formalized in [052](../../052-one-sided/README.md). No RH proof.
