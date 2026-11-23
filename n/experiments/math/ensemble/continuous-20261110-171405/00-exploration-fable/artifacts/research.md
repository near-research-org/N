# Exploration notes: mechanisms for the FTN +/−/0 rule (target: ordinary RH)

Status: **research notes only. Nothing here proves RH, and nothing here is proposed for
adoption.** No `proof_claim.json` is written. Everything labelled "heuristic", "prediction" or
"research conjecture" is unproved. Numerics are finite evidence.

## 0. Context limits and source assumptions

- Only the pasted `FTN.lean`, `RH.lean` and `AUDIT.md` were available. The audited modules
  (`TraceBirth`, `TraceMass`, ...) are not in this directory; I rely on AUDIT.md's description
  of them and did not rebuild anything. No Lean was run.
- No network, so **no literature check was done**. Several statements below are, I believe,
  standard analytic number theory (Selberg–Delange, explicit formulas, sums over
  1/|ζ'(ρ)|²). I make no novelty claim for any of it.
- `numpy`/`scipy` are absent; all experiments are pure Python + `mpmath 1.4.1` (Python 3.9.6),
  N ≤ 3·10⁵, each run under 15 s. Scripts are deterministic (no seeds needed).
- "Heuristic" residue computations assume the usual contour-shift justifications and simple
  zeros; I did not prove convergence of any sum over zeros.

Files: `scripts/common.py`, `scripts/exp1_trace_plane.py`, `scripts/exp2_angle_flow.py`,
`scripts/exp3_birth_trajectory.py`, `scripts/exp4_resonance_residue_and_average.py`;
outputs in `outputs/exp1.txt` … `exp4.txt`. Reproduce with `python3 scripts/expK_*.py`.

---

## 1. Summary of what was tried

| # | Mechanism | Verdict |
|---|-----------|---------|
| A | Two-parameter plane of local rules `1 − c[p|n] + b[p²|n]`; where does the square-root law live? | Clean classification; explains why constant-angle interpolation c=1→2 hits a barrier. Numerically consistent. |
| B | **Log-clock angle flow**: prime-dependent angle θ_p = r·log p, i.e. c_p = 2cos(r log p). | Main proposal. Stays meromorphic for every r, "tunes" the rule to a frequency r, zeros appear as resonances with **sign-definite** amplitude. Numerics match predictions to <1 √N-unit. Missing step is a one-sided bound. |
| C | Births as a finite-dimensional linear dynamics on the hyperbola lattice D_N (dim ≈ 2√N); look for a Lyapunov/monotone energy. | Negative: trajectory is not monotone; cancellation happens only in the last births. Kept as a recorded dead end plus one identity. |
| D | Mass positivity `2 − c_p ≥ 0` as a source of classical nonnegativity arguments. | Reduces to the trivial `|ζ(σ+ir)| ≤ ζ(σ)`; the classical 3-4-1 inequality is `(2+c)² ≥ 0`. Known barrier, not pursued. |

---

## 2. Mechanism A — the (c,b) plane and the barrier for constant angles

Local rule `a(p,n) = 1 − c[p|n] + b[p²|n]`; the multiplicative function has f(p)=1−c,
f(p^k)=1−c+b (k≥2), Euler factor `(1 − c x + b x²)/(1 − x)`, x = p^{-s}.

**Formal identity (elementary, comparing log-Euler-factors to second order):**

    F_{c,b}(s) = ζ(s)^{1−c} · ζ(2s)^{b − c(c−1)/2} · H(s),   H absolutely convergent for Re s > 1/3.

Consequences (heuristic via Selberg–Delange where c is not an integer; not literature-checked):

1. The exponent of ζ(s) depends **only on the trace c**. For c ∉ {1,2,3,…} there is a branch
   point at s=1 and the tally has a main term ≍ H·N(log N)^{−c}/Γ(1−c). So any path with
   constant c strictly between 1 and 2 loses the square-root law completely. This is an
   independent (and, I think, robust) form of the "interpolation barrier": it is not a
   polynomial-expansion artefact, it is the pole of ζ at s=1 raised to a non-integer power.
2. c=1 (any b): no ζ(s) at all — pure sparsity (powerful numbers), as AUDIT.md says.
3. c=2 (any b): `F = ζ(2s)^{b−1}·H/ζ(s)`. Every b gives an RH-equivalent `N^{1/2+ε}` law.
   So **the RH content of the rule is carried entirely by "−" having weight 2**; the "0"
   (b=1) is exponent-irrelevant. But b=1 is exactly the value killing the secondary ζ(2s)
   factor: the "clean curve" is `b = C(c,2)`, passing through (0,0)=ζ, (1,0)=identity,
   (2,1)=μ. FTN's (1,−2,1) is the unique clean point on the trace-2 line.

**Run (exp1, N ≤ 3·10⁵).** G/√N stays O(1) for μ and (−1)^ω (b=0); for (c,b)=(2,3) it grows
like log N (−2.5, −8.5, −14.5, −17.8 at 10³…3·10⁵), consistent with the predicted ζ(2s)²
double pole at s=1/2; c=1.5 gives G(log N)^{1.5}/N ≈ −0.78…−0.90 (leading prediction −0.48,
with O(1/log N) corrections — the sign and order of magnitude match, precision is poor);
c=0 gives density 1.5182 vs predicted 1.5198. Powerful count/√N → 1.99 (expected
ζ(3/2)/ζ(3) ≈ 2.17 minus an N^{1/3} term).

Evidence status: identity is a two-line formal computation (not machine-checked); asymptotic
claims are standard-looking heuristics; numerics agree qualitatively.

---

## 3. Mechanism B — the log-clock angle flow θ_p = r log p (main proposal)

### 3.1 Idea

The audited trace algebra allows **prime-dependent** real traces c_p. Instead of a constant
angle, let the angle of ball p be read on the log clock:

    c_p(r) = 2cos(r·log p),   1 − c_p x + x² = (1 − p^{ir}x)(1 − p^{−ir}x).

So the "−2" of FTN is split into two half-arrows carrying opposite phases p^{±ir}:

    spin_r = 1 * (μ·n^{ir}) * (μ·n^{−ir}),      F_r(s) = ζ(s) / (ζ(s+ir) ζ(s−ir)).

r=0 is exactly FTN (F_0 = 1/ζ). For every real r:

- `birth_update` holds with −2 replaced by −2cos(r log p) (instance of the audited
  `TraceBirth.birth_update`; not re-verified here).
- The divisor mass is `∏_{p|n} v_p(n)·4 sin²(r log p / 2) ≥ 0` (instance of
  `mass_identity` / `mass_nonnegative_iff`, since c_p ≤ 2). Mass Dirichlet series:
  `ζ(s)²/(ζ(s+ir)ζ(s−ir))`, nonnegative coefficients.
- F_r is **meromorphic** — no branch point, unlike constant c. This is the structural
  difference from the earlier interpolation: the flow never leaves the class of rules whose
  square-root law is equivalent to RH.

Operator reading on the log clock (T_p = translation by log p, `T_p g(N) = g(⌊N/p⌋)`):
`1 − c T_p + T_p² = T_p·(T_p + T_p^{-1} − c)`, Fourier multiplier `2cos(ξ log p) − c` up to
a unit shift. c=2 is the spectral edge (multiplier ≤ 0, a discrete Laplacian with its zero at
frequency ξ=0). The flow c_p(r)=2cos(r log p) moves that zero to ξ=±r **simultaneously for
all primes**. That is what "tuning the rule to frequency r" means, and why it should
resonate with zeros at height r.

### 3.2 Predictions (heuristic residue calculus)

Write `G_r(N) = Σ_{n≤N} spin_r(n) = N/|ζ(1+ir)|² + E_r(N)` (r ≠ 0; density is ≥ 0 and
vanishes only at r=0 — this is why FTN itself has no main term).

- (P1) RH ⇔ `E_r(N) = O_{r,ε}(N^{1/2+ε})` for each r (poles of F_r at ρ ∓ ir).
- (P2) **Resonance.** If r=γ is the ordinate of a simple zero ρ=β+iγ, the two zeros ρ, ρ̄
  land on the same real point: F_γ has a double pole at s=β with
  `E_γ(N) ∋ ζ(β)/(β·|ζ'(ρ)|²) · N^β · log N` (leading term). Since ζ(β)<0 on (0,1), the
  coefficient is **strictly negative for every zero**. Near resonance (δ=γ−r):
  `E_r(N) ≈ (ζ(β)/(β|ζ'(ρ)|²)) · N^β · sin(δ log N)/δ` — an undamped oscillator driven at
  detuning δ, in the clock u = log N. RH says no mode has gain (β − 1/2 = 0).
- (P3) **r-averaging removes the oscillation.** For a weight w ≥ 0,
  `I_w(N) = ∫ w(r) E_r(N) dr`. The r-contour is pinched between a pole from ζ(s+ir) (zero
  ρ_a) and one from ζ(s−ir) (zero ρ_b) at s=(ρ_a+ρ_b)/2, r=(γ_a−γ_b)/2. The diagonal pairs
  (ρ, ρ̄) give **real exponents**:

      I_w(N) ∋ Σ_ρ  π·w(γ)·ζ(β) / (β·|ζ'(ρ)|²) · N^β        (every term negative),

  plus off-diagonal terms N^{(ρ_a+ρ_b)/2} weighted by w((γ_a−γ_b)/2) (oscillating; their
  total size is not controlled here).
  Arithmetically, `∫w(r)G_r(N)dr = Σ_{d·e·m ≤ N} μ(d)μ(e)·ŵ(log(d/e))`, a quadratic form in μ
  with a positive-definite kernel (Bochner) but a hyperbolic, not box, truncation.

### 3.3 Calculations actually run

**exp2 (N = 2·10⁴, 2·10⁵; 33 values of r).** Off resonance |E_r|/√N is ≲ 5 (r = 0, 1, 5, 10,
17.5, 19, 23). Scanning r ∈ [13.6, 14.7] in steps 0.05, E_r/(√N log N) dips to −5.18 at
r=γ₁ (leading prediction 2ζ(½)/|ζ'(ρ₁)|² = −4.64; the gap is the lower-order √N part of the
double-pole residue, see exp4). The first sign change on the right is between r=14.35 and
14.40, matching δ = π/log N = 0.257. Zeros 2 and 3: −2.51 (pred. −2.26), −1.85 (pred. −1.55).

**exp4(a): full double-pole residue (mpmath contour integral, radius 0.2 around s=½) vs measured E_γ(N).**

| zero | N | E measured | residue | (E−res)/√N |
|---|---|---|---|---|
| 1 | 2·10³ | −1913.56 | −1888.88 | −0.55 |
| 1 | 2·10⁴ | −7439.63 | −7484.99 | +0.32 |
| 1 | 2·10⁵ | −28253.44 | −28450.36 | +0.44 |
| 2 | 2·10⁵ | −13728.16 | −14250.07 | +1.17 |
| 3 | 2·10⁵ | −10077.74 | −9908.39 | −0.38 |

(all nine rows are in `outputs/exp4.txt`). The residue explains E to within about one √N-unit,
the expected size of the remaining non-resonant zero terms.

**exp4(b): Gaussian r-average around γ₁** (width 0.3, trapezoid step 0.01, 241 nodes).
Prediction `I_w(N)/√N → 2πζ(½)/|ζ'(ρ₁)|² = −14.585`. Measured: −14.22 (N=2·10³),
−14.19 (2·10⁴), −14.54 (2·10⁵). So the averaged remainder is, to this precision, a
**non-oscillating negative multiple of √N**, as (P3) says.

Evidence status: predictions are heuristic; numerics agree at three zeros and three scales.
This checks the residue bookkeeping, not RH.

### 3.4 Why it might matter

M(N) is a sum of oscillating terms N^ρ/(ρζ'(ρ)) with no sign structure, so a hypothetical
off-line zero can hide in cancellation. In the flow, the same zero would produce, at r=γ, a
**monotone negative** term ≈ −κ·N^β·log N (κ>0), and in I_w a negative term −κ'·N^β with all
zeros of equal β adding, not cancelling. So the two-sided RH bound is replaced by a
one-sided target at a tuned frequency:

> **Research conjecture B1 (unproved; presumably equivalent to RH, so not easier a priori).**
> For every r ∈ ℝ and ε > 0 there is C with `E_r(N) ≥ −C·N^{1/2+ε}` for all N ≥ 1.
>
> **Heuristic claim B2 (unproved).** B1 ⇒ RH, at least when sup Re ρ is attained by a simple
> zero: at r=γ the term ζ(β)N^β log N/(β|ζ'(ρ)|²) dominates the other poles on Re s=β by a
> factor log N.

### 3.5 Exact missing steps

1. **A source of one-sidedness.** The only positivity FTN supplies is the mass
   `Σ_{n≤N} G_r(⌊N/n⌋) = Σ_{m≤N} mass_r(m) ≥ 0`. Inverting it (`G_r = Z^{-1}·Mass`) destroys
   sign. Needed: an inequality for `E_r` (or `I_w`) from below not passing through Möbius
   inversion. I have none. Landau-type arguments on the mass series only see its double pole
   at s=1.
2. **Hyperbolic vs box truncation.** `Σ_{d,e≤D} μ(d)μ(e)(de)^{-σ} ŵ(log d/e) =
   ∫w(r)|M_D(σ+ir)|²dr ≥ 0` is genuinely positive, and I_w is the same form on the region
   dem ≤ N. A comparison between the two regions with error below N^{β} would transfer
   positivity. Not attempted; the off-diagonal terms are the obstruction.
3. **Rigour of P2/P3**: convergence of the sums over zeros, the case where sup Re ρ is not
   attained, multiple zeros, and control of off-diagonal pinch terms.
4. **Literature check** — sums of the shape Σ w(γ)/|ζ'(ρ)|² and mean squares of 1/ζ are
   classical territory; I could not check what is already known.

### 3.6 Proposed experiments (not run)

- One-sided scan: `min_r E_r(N)/(√N log N)` and `max_r` on a fine r-grid for several N; the
  sin(δ log N)/δ profile predicts the minimum sits at zeros and scales like log N, with
  positive side lobes about 0.22 times as deep (exp2 already shows +10√N lobes beside γ₁).
- I_w with the window centred between zeros (prediction ≈ 0·√N) and covering several zeros
  (prediction: sum of the individual negative constants).
- Box form `∫w(r)|M_D(σ+ir)|²dr` for σ = 0.55, 0.6 and growing D, compared with
  `∫w/|ζ(σ+ir)|²`.
- **Character version** (uses the χ slot of `Isomorphism`): c_p = 2Re(χ(p)p^{ir}) gives
  `ζ(s)/(L(s+ir,χ)L(s−ir,χ̄))`; the same scan should resonate at zeros of L(s,χ). Would test
  whether the mechanism is uniform across the GRH family.
- Lean-sized target (no analysis): prove `spin_r = 1 * μn^{ir} * μn^{−ir}` pointwise from the
  audited trace definitions, i.e. the half-arrow factorisation, in an isolated module.

---

## 4. Mechanism C — births as finite-dimensional dynamics (mostly negative)

Because ⌊⌊N/a⌋/p⌋ = ⌊N/(ap)⌋, `birth_update` closes on D_N = {⌊N/k⌋}, |D_N| ≈ 2√N:
`g ↦ (1−T_p)² g`, starting from g(x)=x and ending at g(x)=M(x). The square root appears as
the **dimension of the state space**. Hope: a quadratic energy on ℝ^{D_N} that decreases at
every birth.

**Run (exp3, N=10⁵, dim 631, all 9592 births; final value −48 = M(10⁵) checked).**
- |G_y(N)| increased at 3125 of 9592 births. The energy mean_x G_y(x)²/x is not monotone
  (falls to 1.2 near y=19, rises to 4.7 near y=211, then decays).
- G_y(N)/√N: 316 → 7.0 (y=31) → −5.6 (y≈√N) → **+28.0 at y=N/2** → −0.15 at y=N. The final
  collapse is exactly `−2(π(N)−π(N/2)) = −8918`.

So cancellation is not gradual in the birth direction; it is a late balance between the
composite walk and the prime births (FTN's `walk_split`). Identity behind it (elementary,
from `birth_update` with p>√N):

    M(N) = G_{≤√N}(N) − 2·Σ_{√N<p≤N} M(⌊N/p⌋).

Verdict: no Lyapunov function of this naive type. Unusual leftover (untested): on D_N,
`(1−T_p)^{-1} = Σ_k T_p^k` is a nonnegative matrix, so Z = ∏_p(1−T_p)^{-1} is a
Leontief-type inverse and M = Z^{-1}·1; bounding one entry-row of the inverse of an explicit
nonnegative unipotent 2√N-dimensional matrix is the whole problem. The row's entries are
block sums of μ, so the trivial bound is N, not √N.

## 5. Mechanism D — mass positivity and classical inequalities (not pursued)

Mass ≥ 0 at trace c=2cosθ is `2 − 2cosθ ≥ 0`, i.e. `|ζ(σ+ir)| ≤ ζ(σ)`. The classical
zero-free-region inequality 3+4cosθ+cos2θ = (2+c)²/2 ≥ 0 is a *squared mass at trace −c*.
Composing traces gives other nonnegative trigonometric polynomials, but that route is known
to yield only zero-free regions of width ~1/log t, never a strip. Recorded for completeness.

---

## 6. Handoff

- Most promising: Mechanism B. It is an exact, audited-algebra-compatible deformation of the
  +/−/0 rule that keeps meromorphy, and it converts hypothetical off-line zeros into
  sign-definite secular terms. Its bookkeeping is numerically confirmed; its missing
  ingredient (one-sided control, §3.5 items 1–2) is real and unsolved.
- Mechanism A is a useful map: trace 2 carries the RH content, b=1 is the clean point, and
  constant-angle interpolation is blocked by ζ(s)^{1−c}.
- Mechanism C's Lyapunov hope is refuted at N=10⁵ for the energies tried.
- Nothing here changes accepted theory or assumes any research hypothesis in a proof.
