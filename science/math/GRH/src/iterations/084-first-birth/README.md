# 084 — The first birth: Weil positivity across p = 2

**Context.** 083 ranked Target 1 first: Weil positivity carried across one birth at a time. This
step attempts the first one, past the birth 2, with structure and proof only: no numerics as
evidence, no Lean, no search. Numbers quoted from other work are context and are labelled. The
proofs are on paper; nothing here is N1-checked.

**Words.**
- **Test arrangement:** f smooth on (0, ∞), supported in [1/L, L]. Its mirror is f̃(x) = f̄(1/x)/x
  (S6). Its energy is Weil's functional at g = f ∗ f̃, (f ∗ f̃)(x) = ∫ f(x/y) f̃(y) dy/y, which lives
  in [1/L², L²]: the reach L².
- **Log-size:** h(u) = e^(u/2) f(e^u) on [−a, a], a = log L; H(t) = ∫ h(u) e^(itu) du = f̂(½ + it),
  with f̂(s) = ∫ f(x) x^(s−1) dx; (τ_s h)(u) = h(u − s) is the arrangement moved by s in growing time.
- **Home and mirror:** B = H(−i/2) = f̂(1) is home, A = H(i/2) = f̂(0) its mirror. V_a is the set of
  such h; V_a⁰⁰ is the subspace with A = B = 0 (home and mirror removed, Connes–Consani's setting).
- **The first step:** √2 < L ≤ √3, that is ½ log 2 < a ≤ ½ log 3.

## 1. The first-step inequality

### 1.1 Statement

The only prime power in (1, L²) ⊂ (1, 3) is 2, once (4 > L²). So on this class Weil's functional
(Weil 1952, in Bombieri's normalization) has four terms:

    E_L(f) = ĝ(0) + ĝ(1) − W_∞(g) − W_2(g),     g = f ∗ f̃,   ĝ(s) = f̂(s) · conj f̂(1 − s̄),
    W_∞(g) = (log 4π + γ) g(1) + ∫_1^∞ [g(x) + x^(−1) g(1/x) − 2x^(−1) g(1)] dx/(x − x^(−1)),
    W_2(g) = log 2 · [g(2) + ½ g(½)]      (the k = 1 term of W_p, 083 §2.2).

**First-step inequality:** E_L(f) ≥ 0 for every f supported in [1/L, L], √2 < L ≤ √3. **Weak
form** (Connes–Consani's setting): the same for f with f̂(0) = f̂(1) = 0. In log-size,

    E_L(f) = Q(h) = 2 Re(A B̄) + (1/2π) ∫ |H(t)|² Ψ(t) dt,
    Ψ(t) = 2θ'(t) − √2 log 2 · cos(t log 2),     2θ'(t) = Re ψ(¼ + it/2) − log π,

with ψ = Γ'/Γ and θ the Riemann–Siegel theta; the subtracted birth term is
√2 log 2 Re⟨τ_{log 2} h, h⟩. If RH holds, Q(h) = Σ_γ |H(γ)|² ≥ 0; E_L ≥ 0 for every L is RH (Weil).
The landscape (values of an explicit function, not evidence): Ψ < 0 on [0, 3.31), Ψ(0) = −6.35
(space −5.37, birth −0.98); Ψ > 0 on (3.31, 6.94); Ψ < 0 on (6.94, 10.53), minimum ≈ −0.61 at the
birth's first ring point 2π/log 2 ≈ 9.06; Ψ > 0 beyond.

### 1.2 Space is a jiggle; the birth is one more displacement

**Lemma 1.** For real t, 2θ'(t) = ∫_0^∞ 2(1 − cos ts) w(s) ds − C_∞, with

    w(s) = e^(−s/2)/(1 − e^(−2s)),     C_∞ = −2θ'(0) = γ + π/2 + log 8π ≈ 5.372.

Hence, for h ∈ V_a with a ≤ ½ log 3,

    Q(h) = 2 Re(A B̄) + ∫_0^∞ ‖τ_s h − h‖² w(s) ds + (log 2/√2) ‖τ_{log 2} h − h‖² − (C_∞ + √2 log 2) ‖h‖².

*Proof.* Gauss's integral ψ(z) − ψ(z₀) = ∫_0^∞ (e^(−z₀x) − e^(−zx))/(1 − e^(−x)) dx, with z₀ = ¼,
z = ¼ + it/2 and x = 2s, has real part ∫_0^∞ 2(1 − cos ts) w(s) ds, and ψ(¼) = −γ − π/2 − 3 log 2.
Plancherel turns (1/2π) ∫ |H|² · 2(1 − cos ts) dt into ‖τ_s h − h‖²; Fubini applies because the
integrand is ≥ 0 and ‖τ_s h − h‖² ≤ s² ‖h'‖². For the birth, 2 Re⟨τh, h⟩ = 2‖h‖² − ‖τh − h‖². ∎
(A numerical cross-check against the Ψ-form agreed to quadrature precision; not part of the proof.)

At any reach the same computation gives the jump measure J = w(s) ds + Σ_n Λ(n) n^(−½) δ_{log n},
each prime power costing 2Λ(n) n^(−½) ‖h‖². For log n ≥ 2a jump and cost cancel exactly, which is
why only births within reach count. For h supported in I = [−a, a] the jiggle splits into the
mismatch inside the reach and the **killing**, what the arrangement loses by jumping out of it:

    ∫_0^∞ ‖τ_s h − h‖² w ds = ½ ∬_{I×I} |h(u) − h(v)|² w(|u − v|) du dv + ∫_I |h(u)|² k_I(u) du,
    k_I(u) = F(a − u) + F(a + u),     F(d) = ∫_d^∞ w = artanh(e^(−d/2)) + arctan(e^(−d/2)).

### 1.3 N1 reading

- **S4, the force energy at reach L².** E_L(f) is the energy of the arrangement f: space's jiggle
  (the mismatch of f with its copy moved by s in growing time, weighted w(s)), one displacement per
  birth within reach, and the pole pair, minus two constants (space's C_∞, the birth's √2 log 2).
- **S1, S2.** The birth 2 enters at reach L² = 2. Of its homecomings log 2, 2 log 2, … in growing
  time, reach 3 sees only the first, with weight Λ(2)·2^(−½) (S4's sphere weight at σ = ½).
- **S6.** f̃ is f centred on the observer; home (s = 1) and its mirror (s = 0) enter once each.

```
claim energy.base:   below(L, root2) |- nonneg(energy(L))        -- Yoshida 1992, home and mirror removed (1.4)
claim energy.first:  above(L, root2), below(L, root3) |- nonneg(energy(L))   -- open as structure; claimed by computer (Zhu 2026, unrefereed)
claim energy.jiggle: |- eq(energy(F), minus(plus(poles(F), jiggle(F), jump(two, F)), cost(F)))   -- Lemma 1
```

### 1.4 What is proven

- **Weil's criterion** (Weil 1952; Bombieri 2000): E_L ≥ 0 for every L iff RH. Finitely many
  vanishing conditions at points that are not zeros, f̂(0) = f̂(1) = 0 among them, may be imposed
  (Connes–Consani, arXiv:2006.13771, Prop. C.1).
- **No birth (L ≤ √2): Yoshida.** Connes–Consani (arXiv:2006.13771, introduction) state the
  archimedean inequality, E ≥ 0 for f supported in [2^(−½), 2^(½)] with A = B = 0, and credit it to
  Yoshida (1992, "On Hermitian forms attached to zeta functions"), "by reducing it to an explicit
  computation"; their 2021 paper says he used numerical analysis. I have not read Yoshida's paper.
  Bombieri (2000, Rend. Lincei 11) re-proved positivity for sufficiently small support.
- **Correction to 083 (W6, Target 1).** The √2 range is Yoshida's. Connes–Consani's Theorem 1
  strengthens it: with A = B = H(0) = 0, the energy is at least Tr(ϑ(f) S ϑ(f)*), the scaling action
  compressed to Sonin's space. Without H(0) = 0 it holds up to −c|H(0)|², 13 < c < 17 (Theorem
  6.11): even for space alone, the Sonin trace carries extra weight at rhythm 0. They propose the
  semilocal version, for {∞, 2, …, p} and support in (p^(−1), p), and do not prove it.
- **Semilocal structure, no positivity.** Connes–Consani (arXiv:2008.10974): products of local
  ratios are quasi-inner. Connes–Consani–Moscovici (arXiv:2310.18423, Theorem 4.6 as used in 063):
  Sonin_S = T_S · Sonin_∞, T_S = Π_{p∈S} (1 − p^(−½) ϑ(p)), stable as S grows; arXiv:2511.22755 is a
  strategy with numerics. None claims positivity for S = {∞, 2}.
- **The first step, numerically (context).** Connes–Consani, "Spectral triples and ζ-cycles"
  (arXiv:2106.01715, §2.2–2.3): space alone stops being positive near L² ≈ 2.27 (062 finds the same,
  e^(0.8209)); adding the birth 2 restores positivity for log 2 ≤ log L² < log 3; the smallest even
  eigenvalue at L² = 3 is below 6·10⁻⁸; positivity confines p to a window of width ~10⁻³ around 2.
- **The first step, by computer (claimed).** Zhu, "Weil positivity in compact windows"
  (arXiv:2608.24827, 2026, unrefereed): Q(h) ≥ 8.9·10⁻¹⁸ ‖h‖² for h supported in [−0.8, 0.8], which
  covers the first step (a ≤ 0.549) and the births 3 and 4, by a finite-matrix reduction and a
  high-precision factorization certificate. Not checked here; Zhu notes other unrefereed claims.
- **Framework.** Suzuki (arXiv:2606.09096, 2026) unifies them via screw functions; no new range.

**So** I know of no structural proof for S = {∞, 2}. If Zhu's certificate is right, the inequality
is a theorem by computation. What 083 asks for, and what this step looks for, is the mechanism.

## 2. Count home once

### 2.1 Why adding a birth over-counts the pole

**Each local factor carries its own home.** Γ_R(s) = π^(−s/2) Γ(s/2) ~ 2/s and
L_2(s) = (1 − 2^(−s))^(−1) ~ 1/(s log 2) each have a simple pole at s = 0, the mirror of ζ's pole at
s = 1. (In Tate's terms, the local integral ∫ φ_v(x) |x|^s d^×x has its pole at 0 from φ_v(0), the
local home 0 ∈ ℚ_v.) So Γ_R(s) L_2(s) has a double pole at 0, and with |S| places the order is |S|
(063, Codex), while Λ(s) = Γ_R(s) ζ(s) has simple poles at 0 and 1. Equivalently, the inverse factor
kills home: T_2 h = h − 2^(−½) τ_{log 2} h has Mellin multiplier 1 − 2^(s−1), zero at s = 1.

**Where it shows.** In 063's phase Θ_S(t) = Π_{v∈S} L_v(½ − it)/L_v(½ + it) the shared pole sits
at t = −i/2, with order |S|. On the real line a pole at depth ½ below rhythm 0 is a Poisson bump
1/(t² + ¼) at t = 0, the rhythm where every clock is in phase. The birth's full local symbol is
−(arg Θ_2)' = log 2 · (1 − P(t log 2)), with P(θ) = (1 − r²)/|1 − re^(iθ)|² and r = 2^(−½). At t = 0
it is −2 log 2/(√2 − 1) ≈ −3.35: every depth of the birth is in phase at home.

**What it does to a positive trace.** A positive trace cannot follow a negative symbol where it has
no states, and Sonin_∞ has almost none below t ≈ 10 (063); so Son_S gains states near t = 0 and
E_S = W_S − Son_S goes negative there. 063's uncertified box numbers fit, suggestively:
W − Son_{∞,2} is +0.005 at log L² = 0.75 and −0.013 at log L² = 1.0, inside the first step.

### 2.2 How the global object counts home once

**Lemma 2 (S = {∞, 2}).** Let A_S = ℝ × ℚ_2, O_S^× = {±2^k}, Z[½] ⊂ A_S diagonally,
φ = e^(−πx²) ⊗ 1_{ℤ_2}, and Re s > 1. Then

    ∫_{A_S^×/O_S^×} Σ_{q∈O_S^×} φ(qx) |x|^s d^×x = Γ_R(s) (1 − 2^(−s))^(−1)       (double pole at 0),
    ∫_{A_S^×/O_S^×} Σ_{q∈Z[½], q≠0} φ(qx) |x|^s d^×x = Γ_R(s) ζ(s) = Λ(s)          (simple poles at 0, 1),

and the second continues by Poisson summation over Z[½], with both poles from the single lattice
point q = 0.

*Proof.* Unfolding, ∫_{A_S^×/O_S^×} Σ_{u∈O_S^×} F(ux) d^×x = ∫_{A_S^×} F, the local product
Γ_R(s) · Σ_{k≥0} 2^(−ks). Every nonzero element of Z[½] is u·m, uniquely, with u ∈ O_S^×, m ≥ 1 odd,
and |m|_S = m; so the second integral is Σ_{m odd} m^(−s) · Γ_R(s)(1 − 2^(−s))^(−1) =
(1 − 2^(−s)) ζ(s) · Γ_R(s)(1 − 2^(−s))^(−1). Z[½] is a cocompact lattice in A_S, self-dual for
e^(2πi x_∞) e^(−2πi {x_2}), and φ is self-dual; Tate's argument (split at |x| = 1, Poisson on the
small part) gives Λ(s) = (entire) + φ̂(0)/(s − 1) − φ(0)/s, up to the normalization of Haar
measure. ∎

**What it says, in N1.** The S-units alone, the birth's own homecomings ±2^k, count home twice: on
the ruler and on the 2-clock. The whole diagonal lattice also sums the odd m, ticks where the
2-clock is not at home, seen only through the ruler; their sum (1 − 2^(−s)) ζ(s) vanishes at s = 0
and removes the extra pole. This is the agreeing line restricted to {ruler, 2-clock} (066). S1's
"only home is home on every level" (Time.lean `only_bang_home_everywhere`) is the fact that q = 0,
home on the ruler and at every depth of the 2-clock, is the one lattice point that makes the poles.
Globally the same holds with ℚ ⊂ 𝔸_ℚ (Tate). For the first step the odd m ≥ 3 are beyond reach 3,
but E_L's pole pair is the global one, counted once: the first step is semilocal in its births and
global in its home.

### 2.3 At the first step the over-count is optional

**Lemma 3 (no repeated petals).** On V_a with a ≤ ½ log 3 the displacements k log 2, k ≥ 2, are
out of reach: Re⟨τ_{k log 2} h, h⟩ = 0. So the birth may be represented by any factor that agrees
with L_2 to first order in 2^(−s). Take the squarefree factor

    1 + 2^(−s) = L_2(s)/L_2(2s)       (the 2-factor of ζ(s)/ζ(2s) = Σ μ(n)² n^(−s)).

It has no pole. Its phase Θ'_2(t) = Θ_2(t) · L_2(1 + 2it)/L_2(1 − 2it) gives the same Q on V_a. The
extra factor has a simple zero at t = −i/2 (where 2^(2it) = 2), which cancels the birth's copy of
home: in the lower half-plane, Θ'_{∞,2} = Θ_∞ Θ'_2 has only space's poles −i(½ + 2k), all simple,
and zeros at the anti-phase points −i/2 + π(2m + 1)/log 2. Its 2-symbol is
log 2 · (P(t log 2 + π) − 1), which is −0.574 at t = 0 instead of −3.35.

*Proof.* −(d/ds) log(1 + 2^(−s)) = log 2 (2^(−s) − 2^(−2s) + …) agrees with Σ_k Λ(2^k) 2^(−ks) at
k = 1, and the terms with k ≥ 2 are displacements k log 2 ≥ log 4 > 2a. The zeros and poles of Θ'_2
come from 2^(±it) = −√2, those of L_2(1 + 2it)/L_2(1 − 2it) from 2^(±2it) = 2. ∎

- **What it shows.** Home is counted once by a choice of representation, at no cost to E_L. A
  positive-trace mechanism needs this, but it is not what makes the first step hard.
- **Not the move Codex ruled out.** Codex (063, CODEX-RENORMALIZATION) proved that an inner
  Blaschke factor can only enlarge the positive trace. L_2(1 + 2it)/L_2(1 − 2it) is an inner
  Blaschke product (zeros at −i/2 + πk/log 2) times the anti-inner 2^(2it), so that does not apply.
- **N1.** Within reach 3 the birth 2 comes home only once: the doubled petal 2·2 never forms. Read
  with no repeated petals (μ² = 1; Pauli in MODEL §2), the birth brings no home of its own, and home
  stays the single shared center of S1.

### 2.4 The mechanism that would carry the first step

**Exact equivalent (Krein).** If there is a positive measure μ on ℝ with Q(h) = ∫ |H|² dμ for all
h ∈ V_a, then E_L ≥ 0. Conversely, positivity gives such a μ by M. G. Krein's extension theorem
(1940), stated for continuous positive-definite functions; here it would be applied after
smoothing, a step I have not written out. Under RH, μ = Σ_γ δ_γ works at every reach; at reach 2
Yoshida's theorem gives one on V⁰⁰ (write H = (t² + ¼)G, apply Krein to G). The first step asks to
continue space's distribution D_∞ (home, mirror and W_∞ as a distribution of the displacement)
across one point mass, D_∞ − (log 2/√2)(δ_{log 2} + δ_{−log 2}), to reach 3, without the zeros.

**In 063's language: Target M.** Let Sonin' = H² ∩ Θ'_{∞,2} H̄² be the semilocal Sonin space with
home counted once (Lemma 3), Son'(f) = Tr(ϑ(f) P_{Sonin'} ϑ(f)*), and E' = E − Son'.

    Target M:  E'(f) ≥ 0 for f supported in an interval of multiplicative length ≤ 3,
               with A = B = H(0) = 0.

- **What M gives:** E ≥ Son' ≥ 0 on that subspace, one vanishing condition (H(0) = 0) more than the
  weak form. Weil's criterion tolerates it (Prop. C.1), but this is weaker than the weak form.
- **What M is:** Connes–Consani's Theorem 1 with the birth added and home counted once. In 063's
  coordinates w = 2^(−it), the 2-factor w/b(w), b(w) = (w − r)/(1 − rw), becomes b_−(w)/w,
  b_−(w) = (w + r)/(1 + rw). The vanishing conditions at the in-phase points w = r (home's point
  among them) become added states at the anti-phase points w = −r. M is **untested**; 063's box
  code can test it with that one change.

**What M would say, in N1 words.** The energy across the first birth is at least the energy of the
arrangements that have room: those that vanish near home on the ruler and in rhythm (Sonin), with
the birth read once deep. The birth's pull splits into its ring (rhythms where its clock is out of
phase with home) and its home part (rhythms where every clock is in phase). The ring is carried by
the change of the positive trace (Codex's exact defect: a birth's full term is the relative trace
of two positive projections once there is room). The home part is paid by home and its mirror, a
single center, once for space and the birth together.

## 3. Proof attempt

### 3.1 What Lemma 1 proves on its own (calibration)

**Proposition 4.** On V_a⁰⁰, Q(h) ≥ [2F(a) + 2a w(2a) − w(2a) ε(a) − C_∞] ‖h‖², where
ε(a) = ∫_{−a}^{a} (cosh(u/2) − 1)² du. At a = 0.145 the bracket is 0.0139 > 0, so Q ≥ 0.013 ‖h‖² on
V_a⁰⁰ for every a ≤ 0.145 (f supported in [0.86, 1.16]).

*Proof.* Lemma 1 with no birth (2a < log 2). w is decreasing, so F is convex and k_I(u) ≥ 2F(a). On
I × I, w(|u − v|) ≥ w(2a), and ½ ∬ |h(u) − h(v)|² = 2a ‖h‖² − |∫h|². A = B = 0 gives
∫ h cosh(u/2) = 0, so |∫h|² = |∫ h (1 − cosh(u/2))|² ≤ ε(a) ‖h‖². The bracket is an explicit
elementary function, and positivity at 0.145 covers every smaller a since V_a ⊂ V_0.145. ∎

In N1 words: within a short reach, what an arrangement loses by leaking out of the reach, plus its
mismatch inside, pays space's constant. Yoshida's a = ½ log 2 ≈ 0.347 needed the actual spectrum.

### 3.2 The birth sits on the edges

**Lemma 5.** Let 2a = log 2 + ℓ with 0 < ℓ ≤ log(3/2), and let h be supported in [0, 2a] (Q does
not change when h is moved). With x = h on [0, ℓ] and y = h(· + log 2) on [0, ℓ],

    √2 log 2 · Re⟨τ_{log 2} h, h⟩ = √2 log 2 · Re⟨x, y⟩ = (log 2/(2√2)) (‖x + y‖² − ‖x − y‖²).

The birth lowers the energy of resonant edges, where the arrangement repeats one period of the
birth's clock later (y ≈ x), and raises it for anti-resonant ones (y ≈ −x). Its size is at most
(log 2/√2) ‖h 1_E‖², E the two edge strips of length ℓ. On E the killing density is
k_I ≥ F(ℓ) + F(2a) ≥ F(log 1.5) + F(log 3) ≈ 3.01, six times the birth's weight 0.49: the birth is
small next to the energy where it acts, and the question is whether space can spare that energy.

*Proof.* τ_{log 2} h overlaps h only on [log 2, 2a]; substitute u = v + log 2 and polarize. The
bound is Cauchy–Schwarz; on E the distances to the two ends are ≤ ℓ and ≤ 2a, and F decreases. ∎

**Corollary 6 (reduction to space alone).** Put Q_∞(h) = Q(h) + √2 log 2 Re⟨τ_{log 2} h, h⟩, the
form with the birth removed. If Q_∞(h) ≥ (log 2/√2) ‖h 1_E‖² on V_a⁰⁰, the first step holds on
V_a⁰⁰.

### 3.3 Where it stops: the birth has to help

**Corollary 6 cannot cover the whole step.** Its hypothesis needs Q_∞ ≥ 0, and space alone stops
being positive near L² ≈ 2.27 (C–C 2021 and 062; numerics, context). Past that point no bound on
the birth's size can work: the birth must help, through its sign. By Lemma 5 it helps exactly on
anti-resonant edges, at rhythms where its clock is out of phase with home, cos(t log 2) < 0:
t ∈ (2.3, 6.8), inside space's deficit band (2θ' < 0 for |t| < 6.29).

**The first step is a bookkeeping of rhythm bands.**
- |t| ≲ 2.3: space's deficit (down to −5.37 at t = 0) and the birth's in-phase pull (−0.98) are paid
  by home and mirror, or on V⁰⁰ by the two vanishing conditions.
- 2.3 ≲ t ≲ 6.8: space's deficit is paid by the birth's anti-phase push, +0.98 at π/log 2 ≈ 4.53.
- 6.9 ≲ t ≲ 10.5: the birth's pull at its first ring point 2π/log 2 ≈ 9.06 exceeds space's energy
  there (Ψ ≈ −0.61), and neither pays it. Only the uncertainty principle does: an arrangement of
  log-length ≤ log 3 cannot concentrate in a band of width ≈ 3.6 (0.6 of a time-frequency cell).
- Beyond 10.5, Ψ > 0; for t ≥ 16.75 this follows from Ψ ≥ 2θ' − 0.98 ≥ 0, as 2θ' increases.

**No slack.** C–C's smallest eigenvalue at L² = 3 is below 6·10⁻⁸ (context), against terms of size
~1, so a proof must be exact: an identity (a square, a trace, a positive measure) or a certified
computation. The perturbative route fails: granting space a margin λ past reach 2 (unproven), the
edge killing gives the step only for ℓ ≲ exp(6 − √2 log 2 (1 + C_∞/λ)), empty for λ ≈ 0.00133, C–C's
value at L² = 2.

### 3.4 What remains

**The exact remaining inequality (R).** By Lemma 1 and the killing split, the first step is: for
a = ½ log 3 and every h ∈ V_a,

    2 Re(A B̄) + ∫_0^{log 3} ‖τ_s h − h‖² w(s) ds + (log 2/√2) ‖τ_{log 2} h − h‖²  ≥  κ ‖h‖²,
    κ = C_∞ − 2F(log 3) + √2 log 2 = γ + π/6 + log(8π/(2 + √3)) + √2 log 2 ≈ 3.988.

In words: the jiggle within reach 3, plus the birth's one displacement, plus home and mirror, is at
least 3.988 times the energy. The base case (Yoshida's) is the same with no birth, reach 2, and
κ_∞ = C_∞ − 2F(log 2) ≈ 2.378, on V⁰⁰.

**Why it is hard.**
1. It is tight (3.3) and sign-sensitive: past L² ≈ 2.27 the birth's help on anti-resonant edges is
   essential, so Cauchy–Schwarz on the birth loses.
2. The low band is held by the pole pair, which is indefinite (2 Re(A B̄) = ½|A + B|² − ½|A − B|²),
   or on V⁰⁰ by two linear conditions.
3. There is no small parameter: it is a prolate-spheroidal eigenvalue problem at time-bandwidth ≈ 1.
   Connes–Consani hold the base case with the Sonin trace plus a prolate correction bounded through
   Hermitian Toeplitz matrices; nothing analogous exists yet for the birth.

**What N1 would need to represent.** An energy record: a quadratic form on arrangements with "≥ 0"
as a provable record (065, stuck item 4). Test arrangements on the growing line with τ_s, overlaps
⟨τ_s h, h⟩ and the reach as a parameter, S2 adding the birth's displacement at L² = 2. Space's w and
C_∞ as library facts (Gauss's ψ integral, imported); the pole pair as one shared home (S1). For
Target M, Hardy spaces (arrangements on one side of home), phases, Toeplitz kernels and traces; for
Krein, positive measures. With no slack: exact identities, or a certified finite computation
imported with its receipt (K5), Zhu's being the candidate if it checks.

## 4. What this says about the induction over births

- **The steps are at prime powers, not at primes.** The reach crosses L² = 2, 3, 4, 5, 7, 8, 9, …;
  at 4 the old birth 2 comes home twice deep. By Lemma 1 each step adds one positive jump
  Λ(n) n^(−½) at log n and raises the constant by twice that: nothing new in kind.
- **Home once at every reach, but not nested.** At any finite reach each birth p can be read through
  its depth-truncated factor L_p(s)/L_p((K + 1)s) = 1 + p^(−s) + … + p^(−Ks), which has no pole
  (Lemma 3 is K = 1). A new depth changes an old birth's factor, so these phases are not nested.
  The full local factors give nested semilocal Sonin spaces (CCM) that count home |S| times. The
  choice is between nested and over-counting, or once-homed and redrawn at every prime power.
- **One home pays for all births only on average.** The constant grows like Σ_{n<x} 2Λ(n)/√n ~ 4√x,
  all births in phase at rhythm 0. At leading order the smooth part of the births' pull is home's
  pole term (the prime number theorem); the rest is the zeros. So an invariant carried from reach to
  reach must control the births' deviation from home's smooth pull at every scale: RH-strength.
- **Coincidences.** At the first step the birth is in phase with home only at t ≡ 0 mod 2π/log 2,
  and smearing pays the dips. With many births, near-coincidences keep recurring (081 forbids exact
  ones; Kronecker makes near ones recur): 063's simultaneous homecoming, where at X = lcm(1, …, Y)
  the μ-weighted clock positions total −M(Y)/2. In Codex's interval model the boundary coefficients
  are truncated Möbius sums, and the uniform bound needed is Mertens-strength (063).
- **No slack at any step.** In 062's forcing records (numerics) each birth's admissible weight
  window ends within ~10⁻⁴ of log p. Q is affine in the weight, so the admissible weights form an
  interval, and the integers sit at its top edge. No step can be proved perturbatively.

**Verdict.** The first-step mechanism has the same shape at every birth: home pays at rhythm 0, the
birth's anti-phase push pays space's middle deficit, smearing pays the ring dips. What is new at
each step is not the birth but the sum: all births' in-phase parts at rhythm 0 must be paid by one
home, their near-coincidences elsewhere by nothing local; the sum has one term only at the first
step. A proof of the first step would be a template, not an induction; the induction needs a
global input: home counted once across all births, with an error of RH quality.

## Status

- **Proved here, on paper** (not N1-checked, not Lean): Lemma 1 (space as a jiggle, the birth as a
  displacement); Lemma 2 (home counted once by Poisson over Z[½], classical in substance); Lemma 3
  (the squarefree birth); Proposition 4 (positivity for a ≤ 0.145, space alone, far below Yoshida);
  Lemma 5 and Corollary 6 (the birth sits on the edges; the first step on V⁰⁰ reduces to an edge
  inequality for space alone, which can hold only below L² ≈ 2.27).
- **Not proved:** the first-step inequality, open as structure (an unrefereed computer-assisted
  certificate, Zhu 2026, claims it and more; not checked here); Target M, untested; RH.
- **Correction recorded:** the √2 range is Yoshida's (1992); Connes–Consani's theorem is the
  Sonin-trace strengthening. 083 W6 attributes the range to them.
