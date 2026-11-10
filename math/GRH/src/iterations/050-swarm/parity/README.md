# 050 / parity: what the two-point shift law gives the walk

Question: OpenAI's library proves the two-point shift law with a log saving,
|Σ_{n≤N} λ(a₁n+b₁)λ(a₂n+b₂)| ≪ N/(log N)^c whenever a₁b₂ ≠ a₂b₁. What does that give
for the walk L(N) = Σ_{n≤N} λ(n), and what stands between it and RH?

Short answer: it gives exact statements about **averages of short windows** of the
walk. It gives nothing about the **single window [1, N]**, which is the window that
L(N) is. The exact identity below shows why. Bounding each shift separately, even with
the best size the data support, stops at walk exponent 3/4. RH needs the correlations
at different shifts to cancel against each other, and that requirement is the walk
bound itself, restated.

Files: `Parity.lean` (Lean, 9 theorems), `build.sh` (checker; it uses the 047
oleans and the OpenAI slice), `build.log` (axiom output), `walk_variance.py` and
`walk_variance.out` (numerics, X = 2·10⁷).

Notation: `corr h M = Σ_{n≤M} λ(n)λ(n+h)`; window S_H(x) = L(x+H) − L(x).

## 1. Proved in Lean (no sorry; every theorem uses only propext, Classical.choice, Quot.sound)

```
'Parity.walk_sq_eq'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.window_sq_sum_eq'                 depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.double_corr'                      depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.shift_law_all'                    depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.double_next_law'                  depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.window_variance_law'              depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.walkTheta_of_uniform_shift_law'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.zeros_of_uniform_shift_law'       depends on axioms: [propext, Classical.choice, Quot.sound]
'Parity.walk_steps_cancel'                depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Exact identities (pure algebra, using only λ² = 1):**

- `walk_sq_eq`: **L(N)² = N + 2 Σ_{h=1}^{N−1} corr h (N−h).** The square of the walk
  is the sum of all two-point correlations, each shift counted once, each on its
  full overlap.
- `window_sq_sum_eq`: **Σ_{x<X} S_H(x)² = H·X + 2 Σ_{1≤h<H} Σ_{0≤i<H−h} (corr h (X+i) − corr h i).**
  This is the short-window variance identity: the integral ∫|L(x+H) − L(x)|² dx from
  the brief equals Σ_h (H−h)·C(h) up to explicit edge terms.

**Unconditional, from OpenAI's `liouville_log_saving`:**

- `shift_law_all`: there is one exponent c > 0 that works for every shift h ≥ 1:
  |corr h M| ≤ C_h·M/(log M)^c. The constant C_h depends on h.
- `window_variance_law`: **for every fixed H, Σ_{x<X} (L(x+H) − L(x))² = H·X + O_H(X/(log X)^c + 1).**
  Short steps of the walk have exactly the mean square of a fair-coin walk.
- `double_next_law` (a₁=1, a₂=2): Σ_{n≤N} λ(n)λ(2n+1) ≪ N/(log N)^c. In N terms: a
  word's direction and the direction of the word after its double are unrelated on
  average.
- `double_corr`: λ(2n) = −λ(n), so Σ_{n≤N} λ(n)λ(2n) = −N exactly. Doubling adds a ◆
  and flips the direction. The pair (n, 2n) is proportional (1·0 = 2·0), so the law's
  nondegeneracy condition is necessary.

**Unconditional, from MRT Theorem 1.3 in the same library (`mrtLiouvilleShortInput`):**

- `walk_steps_cancel`: **for 10 ≤ H ≤ X, Σ_{x<X} |L(x+H) − L(x)| ≤ C·H·X·(log log H / log H + (log X)^(−1/700)).**
  This is Matomäki–Radziwiłł for λ in weak quantitative form, uniform in H: almost
  every window of length H → ∞ has direction count o(H). The proof turns the
  library's integral over interval origins into the sum over integer origins, since
  the integrand is constant on each (x, x+1).

**Conditional, which locates the gap:**

- `walkTheta_of_uniform_shift_law`: if |corr h M| ≤ C·M^β for **every h ≥ 1 and every M,
  with one C**, then L has walk exponent (1+β)/2 (`ThetaBound` of 047).
- `zeros_of_uniform_shift_law`: under the same hypothesis with β < 1, every nontrivial
  zero satisfies (1−β)/2 ≤ Re s ≤ (1+β)/2. The proof goes through 047's
  `walkTheta_confines_zeros`.

## 2. Numerics (`walk_variance.out`, X = 2·10⁷)

- Both exact identities hold as checked: L(X)² = 20 340 100 = X + 2Σ_h corr h (X−h)
  (correlations at all 2·10⁷ shifts at once, by FFT). The window identity matches
  exactly for H = 2, 5, 10.
- **Each shift is square-root sized.** corr h (X−h)/√(X−h) has rms 0.9995–1.0005 in
  every band from h = 10³ up to h = X. The maximum over all shifts is 5.77 ≈ √(2 log X),
  which is the Gaussian maximum. Small shifts (h < 10) carry a negative bias (mean
  −0.32), consistent with the walk's known negative bias. corr 1 (M)/M = 7·10⁻⁴,
  −1.1·10⁻³ and −2·10⁻⁴ at M = 10⁵, 10⁶ and 10⁷.
- **Shifts cancel against each other.** Σ_h |corr h (X−h)| = 4.756·10¹⁰. The Gaussian
  prediction (2/3)√(2/π)·X^{3/2} = 4.758·10¹⁰ agrees to 0.03%, so this sum is about
  X^{1.46}. The signed sum is (L² − X)/2 = 170 050 ≈ 0.009·X. The partial sums over
  h ≤ K wander up to about 0.4·X and come back.
- **Window variance V(H)/H** = (1/X)Σ_x S_H(x)²/H is 1.000, 0.999, 0.993, 0.984,
  0.950, 0.924, 0.998, 1.035 at H = 1, 10, 100, 10³, 10⁴, 3·10⁴, 10⁵, 2·10⁵. So the
  variance is still about H far beyond fixed H, but that is not proved for growing H.
  The MR ratio E|S_H|/H tracks √(2/(πH)) (for example 0.00253 against 0.00252 at
  H = 10⁵).

## 3. The exact gap

**(a) One window against averages of windows.** Everything unconditional above is an
average over the window origin x. L(N) = S_N(0) is one window, whose length equals the
scale. No average over x of shorter windows determines it (the single-orbit wall, 037).
The identity `walk_sq_eq` is the only route from correlations to L(N). It uses **every**
shift h < N, including shifts comparable to N and overlaps of length N − h → 0.

**(b) A log saving per shift does not help, even if it were uniform.** If
|corr h M| ≤ C·M/(log M)^c held for all h ≤ M, then L(N)² ≪ N²/(log N)^c, so
L ≪ N/(log N)^{c/2}. That is weaker than the classical prime-number-theorem bound.
The actual law is not uniform at all: C_h is not controlled in h.

**(c) Uniform power saving β gives θ = (1+β)/2, and at best 3/4** (Lean,
`walkTheta_of_uniform_shift_law`). The data show each shift at its random size M^{1/2}
(β = 1/2+ε). That is the best possible per-shift input, and it still gives walk
exponent 3/4, that is, zeros in [1/4, 3/4]. The triangle-inequality budget
Σ_h |corr h (N−h)| ≈ 0.53·N^{3/2} is attained numerically, so taking absolute values
shift by shift cannot get below 3/4. For comparison with the swarm's levers:
**a uniform shift law with β < 3/4 would beat the 7/8 strip.** No power saving is
known for even a single shift.

**(d) RH is cancellation across shifts, and that is the walk restated.** By the
identity, L(N) ≪ N^{1/2+ε} ⇔ Σ_{h<N} corr h (N−h) ≪ N^{1+2ε}: about N terms of size
N^{1/2} must cancel down to N^{1+ε}. This is the RH walk bound rewritten, not a weaker
target. The mean-square form behaves the same way. Σ_{N≤X} L(N)² ≪ X^{2+ε} implies RH
(standard, by Cauchy–Schwarz in ∫L(x)x^{−s−1}dx; not in Lean), and it equals a sum over h < X of smoothed
correlations, which again needs cross-shift cancellation.

**(e) k-point correlations make it worse (heuristic count, not in Lean).** Expanding L(N)^{2k} gives sums over
(2k−1) shifts, each up to N. Bounding every 2k-point correlation by N^β, uniformly,
gives L(N)^{2k} ≪ N^{2k−1+β}, so L ≪ N^{1−(1−β)/(2k)}. That worsens as k grows, and
at β = 1/2 it is 1 − 1/(4k) against 3/4 for k = 1. More correlation data only
increases the number of terms that would have to cancel.

**(f) The window variance for growing H is also open.** The identity gives
V(H)·X = H·X + 2Σ_{h<H}(H−h)·corr h (X) + edges. Variance ~ H for H → ∞ needs
Σ_{h<H}(H−h)·corr h (X) = o(H·X), which is cross-shift cancellation again. MRT's
averaged Chowla bound, Σ_{h≤H}|corr h (X)| = o(H·X), gives only o(H²X). That is no
better than `walk_steps_cancel` combined with |S_H| ≤ H.

## 4. Tried and not done

- **Möbius version Σ μ(n)μ(n+1).** It is not derived. Stacking gives
  μ = λ * (μ on squares). Then Σ μ(n)μ(n+1) becomes Σ_{d,e} μ(d)μ(e) times affine
  λ-correlations with coefficients (e², d²), over infinitely many pairs. The library's
  constant C(a₁, a₂, b₁, b₂) is not uniform in the coefficients, so truncating at
  d, e ≤ D (tail ≪ N/D) would give only o(N) with no rate, after a substantial CRT
  parametrization. The library's `affine_corrected_elliott` would give μ directly
  (μ(p) = λ(p) = −1, so the pretentious distances agree). But it needs
  `UniformlyNonpretentious`, which the library does not prove even for λ: it proves
  only MRT's bounded-modulus distance bound.
- **Classes of consecutive words** (squarefree parts): this reduces to the Möbius
  case above, so it is not done either.

## 5. Most promising next step

The only quantitative route from correlations to the walk that is not circular is a
**uniform-in-shift power saving**, |corr h M| ≪ M^β for all h ≤ M with β < 3/4. That
would beat 7/8 by `zeros_of_uniform_shift_law`. It is much stronger than anything
known, since no power saving is known even for h = 1. A more realistic first test is
whether the library's proof makes the dependence of C_h on h explicit, say C_h ≪ h^A.
That would make `window_variance_law` uniform for H ≤ (log X)^{c/(A+1)−ε} and give the
first proved range of growing H where the walk's window variance is about H. It would
still say nothing about L(N) itself, for the reasons in 3(a) and 3(d).

## Status

Historical Lean correlation/window identities and conditional reductions.
The uniform-in-shift power-saving hypothesis is not proved.
