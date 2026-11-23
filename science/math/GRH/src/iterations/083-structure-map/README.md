# 083 — Structure map: what a proof of RH and GRH must use, in N1's rules

**Context.** 082 wrote N1's rules of space S1–S6 and stated GRH in them. Its named hole is uniform
unlocking. This step maps structure only: which objects and rules a proof must use, how the proven
twin (curves over finite fields) gets them, and exactly where the integers lack them. No numerics,
no Lean, no search. It covers N/src/lang/NIGHT.md tasks R2–R4 as a map; no `.n` proofs are written.

**Words.**
- **Rules (082).** S1 tick, S2 birth, S3 arrow, S4 force, S5 switch, S6 mirror. An allowed arrow
  field is a Dirichlet character χ; the force at weight σ and rhythm τ is L(σ + iτ, χ); a locking
  is a zero; the equal split is σ = ½; the mirror is s ↔ 1 − s.
- **Two times (MODEL §1).** Ticking (+1) runs the birth rule on the time ring Ẑ, every clock at
  once. Growing (×) carries the rhythms: birth p turns at rate log p, tick n by n^(−iτ).
- **Space.** A tick's size enters N1 through S4's reach (the ticks up to now: a ball of the real
  ruler) with its sphere weight n^(−σ), and through S6's mirror (each reach centred on its
  observer). That is the archimedean place: in the locked physics, space, while the prime circles
  are time (MODEL §1–2; the time README's next step is "the adeles: time × space").
- **N1 library.** `lib/time.n` (S1, S2), `lib/arrows.n` (`tick.balance`: Σ_{d|n} μ(d) = [n = 1],
  kernel-checked) and `lib/rh.n` (RH in Littlewood's form, a target). S4–S6 have no module yet.
  Other formulas use N/src/lang's pattern syntax but are schematic, not kernel-checked. `claim` (not a
  kernel keyword) marks a statement N1 has not checked; the comment says if it is proven elsewhere.

## 1. The proven twin

### 1.1 The simplest twin: the birth rule over F_q[t]

**The rule.** Positions are the monic polynomials over the finite field F_q. Shell n holds the qⁿ
positions of degree n. A center P comes home at f when P divides f, and deeper when P², P³, … do.
Where no smaller center comes home, a center is born, so the births are the monic irreducibles. A
position's flower is the merge of its home centers with depth (unique factorization). Its arrow
μ(f) is 0 if some center comes home twice deep, and otherwise (−1)^(number of home centers).
- **No ticking by +1.** In characteristic p, +1 comes back after p steps, so the twin runs shell by
  shell: its ticks are steps of growing time (degree = log_q of size), all qⁿ positions of a shell
  at once. The integers tick by +1 along one line, ordered by the ruler.
- **All six rules have twins.** S1 is divisibility, S2 the irreducibles, S3 the arrows (allowed
  fields: the Dirichlet characters of F_q[t]), S4 the degree reach with sphere weight
  q^(−σ·deg f), S5 a zero of L(u, χ), S6 the functional equation from Riemann–Roch.

**N1 statement.** Every shell past the first balances exactly: M(n) = Σ_{deg f = n} μ(f) = 0 for
n ≥ 2 (M(0) = 1, M(1) = −q).

**N proof.**
1. **Petal cancellation:** Σ_{d|f} μ(d) = [f = 1]. This is `tick.balance` (`lib/arrows.n`; S1,
   S3). It is a theorem about placements, so it holds for the twin's flowers unchanged.
2. **Whole clocks:** a center d of degree k ≤ n comes home at exactly q^(n−k) positions of shell n
   (the positions d·g, g monic of degree n − k). Law: the reach "degree < n" is closed under +, so
   it holds every residue class mod d equally often.
3. **Sum step 1 over shell n:** Σ_{k=0}^{n} M(k)·q^(n−k) = [n = 0].
4. **Read off:** with S(n) the left side, S(n) = M(n) + q·S(n − 1), so M(1) = −q and M(n) = 0 (n ≥ 2).

Classical reading: 1/Z(u) = 1 − qu, where Z(u) = Σ_f u^(deg f) = 1/(1 − qu). Births weighted by
degree also fill each shell exactly: Σ_{d|n} d·π_q(d) = qⁿ (Gauss).

**What the integers have extra: an archimedean place at infinity, the real ruler (space).** The
twin has a place at infinity too, its degree: size is q^(deg f). The difference is the ruler.
- **The twin's ruler is ultrametric.** Its balls are subgroups, so every reach is a union of whole
  cycles of every clock that fits. Step 2 has no remainder.
- **The integers' ruler is archimedean: space.** The reach [1, x] is not closed under +; it ends
  inside the cycle of almost every clock. Step 2 becomes ⌊x/d⌋ = x/d − {x/d}. The remainder is
  clock d's position at the reach: S1 read at S4's reach.

```
claim shell.twin:  |- eq(homes(D, shell(N)), pow(q, minus(N, deg(D))))       -- whole clocks
claim shell.ruler: |- eq(homes(D, reach(X)), minus(over(X, D), clock(D, X)))  -- clock(D, X) = {X/D}
```

**That extra is exactly the wobble.** Steps 1–3 over the integers give Σ_{d≤x} μ(d)⌊x/d⌋ = 1, so

    x · Σ_{d≤x} μ(d)/d  =  1 + Σ_{d≤x} μ(d)·{x/d}.

| | twin F_q[t] | integers |
| --- | --- | --- |
| the reach | degree ≤ n: a subgroup | [1, x]: not a subgroup |
| homecomings of d in the reach | exactly q^(n − deg d) | x/d − {x/d} |
| step 3 | Σ_k M(k) q^(n−k) = [n = 0] | Σ_{d≤x} μ(d)⌊x/d⌋ = 1 |
| balance | M(n) = 0 (n ≥ 2); Σ_{deg d≤n} μ(d) q^(−deg d) = 0 (n ≥ 1) | x·m(x) = 1 + Σ_{d≤x} μ(d){x/d} |
| frequencies (zeros) | none (genus 0) | θ(T)/π + 1 + S(T) of them up to height T |
| wobble | none | at least √x (M(x) = Ω±(√x), classical); at most x^(½+ε) ⇔ RH |

- **The births read at the clock positions are the whole wobble.** With m(x) = Σ_{d≤x} μ(d)/d,
  m(x) ≪ x^(−½+ε) if and only if RH holds (partial summation, Littlewood), so RH ⇔
  Σ_{d≤x} μ(d){x/d} = O(x^(½+ε)). Classical; NIGHT.md's R1 log has the same reading.
- **Space sets how many frequencies there are.** In the Riemann–von Mangoldt count, θ(T) is the
  phase of the archimedean factor Γ_R(s) = π^(−s/2)Γ(s/2) and gives the main term
  (T/2π) log(T/2π). The births only move zeros: S(T) = O(log T).
- **Rhythms.** A twin birth of degree d turns at rate d·log q: the rhythms are commensurable, so the
  force is periodic in τ and rational in u = q^(−s). The integers' rhythms log p are independent
  (081 `prime_clocks_independent`): the force is almost periodic, never periodic.
- **Genus.** A twin curve of genus g ≥ 1 does wobble: its Möbius sum over degree-n divisors is the
  uⁿ coefficient of (1 − u)(1 − qu)/P(u), 2g terms of size q^(n/2) (Weil). Among twins the wobble
  is the genus. The integers have no finite genus; their wobble is the archimedean cut.
- **GRH in the twin.** For non-trivial χ mod m on F_q[t], L(u, χ) is a polynomial of degree
  ≤ deg m − 1 whose inverse roots, apart from a factor 1 − u for even χ, are Frobenius eigenvalues
  on a cover (Carlitz), so Weil gives |α| = √q: the twin's GRH is RH for covers. Over Z, χ mod q
  lives on Spec Z[ζ_q]. Nothing below changes between RH and GRH except which cover carries χ.

### 1.2 Weil's proof, step by step

C is a smooth projective curve of genus g over F_q, N_n = #C(F_{qⁿ}), and
Z(C, u) = exp(Σ N_n uⁿ/n) = P(u)/((1 − u)(1 − qu)) with P(u) = Π_{i≤2g}(1 − α_i u). RH for C is
|α_i| = √q, equivalently |N_n − qⁿ − 1| ≤ 2g q^(n/2) for all n (Weil 1948).

| step | object, operation | N1 | integers (Spec Z ∪ ∞) |
| --- | --- | --- | --- |
| W1 | Frobenius F: x ↦ x^q on C(F̄_q). A closed point of degree d is an F-orbit of length d. N_n = #Fix(Fⁿ) = Σ_{d∣n} d·a_d | **S1 on points:** every point advances one click per tick; a closed point of degree d is a center of period d; N_n counts the homecomings at tick n, each weighted by its period. F is also the unit step of growing time (degree = log_q of size) | **Split in two.** Ticking (+1) runs the births on Ẑ. Growing carries them: birth p comes home at t = k·log p, weighted by log p (Λ; ψ(eᵗ) is N_n's analogue). No single map does both: Z's only ring endomorphism is the identity, and Frobenius exists clock by clock (a^p ≡ a mod p). Closest: the scaling flow on the adele class space, whose closed orbits have length log p (Connes) |
| W2 | the count as a trace: N_n = qⁿ + 1 − Σ α_iⁿ (H², H⁰, H¹) | **S4:** home (the pole s = 1) plus its mirror (s = 0) minus the frequencies | **Yes:** ψ(x) = x − Σ_ρ x^ρ/ρ − log 2π − ½ log(1 − x^(−2)); Weil's explicit formula, one local term per place |
| W3 | Riemann–Roch: ℓ(D) − ℓ(K − D) = deg D + 1 − g. It makes Z rational, with Z(1/(qu)) = q^(1−g) u^(2−2g) Z(u) | **S6:** a reach D and its mirror K − D. Riemann–Roch is the mirror applied to reaches | **Half.** The mirror holds: θ(1/t) = √t·θ(t) gives ξ(s) = ξ(1 − s) (Riemann; Tate: Riemann–Roch is Poisson summation on A/K; 057 `seeTheta_self_dual`), and h⁰ = log θ obeys an exact Riemann–Roch (van der Geer–Schoof 2000). Rationality fails. h⁰ is a real number, not a dimension: there is no field of constants, so no linear algebra |
| W4 | the square C × C: graphs Γ_{Fⁿ}, the diagonal Δ, fibres F₁ = pt × C and F₂ = C × pt. N_n = Γ_{Fⁿ}·Δ (transversal, since dF = 0) | pairs of points, the graph of the tick, intersection as counting coincidences. **Nothing in the library** | **No.** There is no square over an absolute base: Spec Z ×_{Spec Z} Spec Z = Spec Z. Its numbers survive only inside the explicit formula. Candidates: Connes–Consani's arithmetic and scaling sites |
| W5 | Δ² = 2 − 2g, Γ_F² = q(2 − 2g), Γ_F·F₁ = 1, Γ_F·F₂ = q | none | **Only as numbers:** 2 − Δ² = 2g counts the twin's frequencies; for Z the archimedean term does that job, (1/2π) log(t/2π) per unit height |
| W6 | Hodge index (Castelnuovo–Severi): D² ≤ 2(D·F₁)(D·F₂) for every divisor D | **S4:** the force energy is ≥ 0 away from home and its mirror | **The statement, not the reason.** Weil positivity (2.2) is RH. It is proven only where no birth enters: support in [2^(−½), 2^(½)] (Yoshida 1992; Connes–Consani 2021 prove a stronger Sonin-trace form, see 084). An arithmetic Hodge index (Faltings, Hriljac) holds on arithmetic surfaces (curves over Spec Z), not on a square of Spec Z |
| W7 | the discriminant: D = rΓ_{Fⁿ} + sΔ gives g qⁿ r² − (N_n − qⁿ − 1) rs + g s² ≥ 0 for all r, s, so \|N_n − qⁿ − 1\| ≤ 2g q^(n/2) | logic | **Yes:** positivity ⇒ zeros on the line is the same algebra (Weil's criterion) |
| W8 | the bound for all n gives \|α_i\| ≤ √q, and α ↦ q/α gives equality | **S6** | **Yes:** with the mirror an upper bound is enough (073). For ζ one side of the walk is enough (Landau; 052, Lean historical) |

Deligne's proof in higher dimension avoids Hodge index, but its tensor-power trick needs
finite-dimensional cohomology: finite genus again.

### 1.3 Bombieri–Stepanov, step by step

Stepanov (1969), Schmidt, Bombieri (1973): for q a square and q > (g + 1)⁴,
N ≤ q + (2g + 1)√q + 1, with Riemann–Roch as the only geometry. P₀ is a rational point, and L(mP₀)
holds the functions with poles only at P₀, of order ≤ m.

| step | operation | N1 | integers |
| --- | --- | --- | --- |
| B1 | f ↦ f^q is a ring map ((f + g)^q = f^q + g^q in characteristic p), and f^q(P) = f(P) at every rational point P | **S1:** rational points are centers of period 1, home at every tick; f ↦ f^q is the tick acting on arrangements | **No.** In characteristic 0, p-th powers are not additive, and Z has no global Frobenius. The shadow is a^p ≡ a mod p, one clock at a time |
| B2 | ℓ(mP₀) = m + 1 − g for m ≥ 2g − 1 | **S6**, S4 (the reach is the pole order at P₀), and a field of constants | **Partial:** Minkowski and Siegel's lemma count lattice points; h⁰ = log θ is exact but not a dimension |
| B3 | linear algebra (by B2) gives f_i, g_i with Σ f_i^(p^μ) g_i = 0 and X = Σ f_i^(p^μ) g_i^q ≠ 0. By B1, X vanishes at every rational point P ≠ P₀, to order ≥ p^μ (X is a p^μ-th power) | an arrangement that comes home deep at every period-1 center at once | **First order only.** Chebyshev's (2n choose n) is divisible by every birth in (n, 2n]; Nair's integrals give lcm(1, …, n) ≥ 2ⁿ (n ≥ 7). Integer auxiliary objects (also Thue–Siegel–Roth, Bombieri–Pila) never vanish to high order at all births at once |
| B4 | zeros ≤ poles: p^μ(N − 1) ≤ deg(poles of X) | **S2 and the ruler:** a tick where many centers come home deep is far along the ruler | **Yes:** the product formula Π_v \|x\|_v = 1. With Chebyshev's object it gives Σ_{n<p≤2n} log p ≤ n log 4 |
| B5 | optimize: N ≤ q + (2g + 1)√q + 1 | arithmetic | arithmetic |
| B6 | lower bound: the same bound for the twists of a Galois cover, whose counts add up to an exact count on the line. All n, with rationality, give \|α_i\| = √q | **S3:** a family of arrow fields averaging to an exact count | **Partial:** orthogonality of characters averages twisted walks exactly, and for ζ one side suffices (052, 079). No rationality |

### 1.4 The steps with no integer analogue

1. **W4–W6: the square and Hodge index.** The integers have the trace (the explicit formula is
   Lefschetz's, term by term) and the quadratic form (Weil's), so W2, W7 and W8 transfer. Missing: a
   two-dimensional object carrying the graph of growing time and the diagonal, with an ample class
   (the fibres: home and its mirror) and Riemann–Roch on it, from which Hodge index, and so
   positivity, follows (Grothendieck's proof).
2. **B1 with B3: Frobenius at all rational points, in characteristic p.** It gives high-order
   vanishing everywhere at once, for free. The integer form (Chebyshev, Nair) works only at first
   order and reaches only Chebyshev's constant factors.
3. **The common root: a global Frobenius.** In the twin one operator is both the tick on points (S1)
   and the unit step of growing time; even its birth rule runs on growing time (1.1). In the
   integers these are two directions of time (MODEL §1): ticking runs the births on Ẑ, and growing
   has no unit step, because the rhythms log p are independent (081). No single operator carries
   both drawings (074): this is 076's "carrying over", as a missing object.
4. **Absent, not replaceable: finite genus.** The twin's frequencies are 2g eigenvalues of one
   operator on a finite-dimensional space. The integers have infinitely many, counted by space's
   phase (1.1). A proof for Z cannot be a finite eigenvalue argument.

**What transfers:** the trace formula, the mirror (Riemann–Roch as Poisson summation), the product
formula, the discriminant algebra, and "one side plus the mirror is enough".

## 2. RH and GRH criteria as N1 structures

"Equivalent" below cites a known theorem: it moves the problem without shrinking it.

```
-- lock(F, S): the force of arrow field F cancels at S.   split(S): Re S = 1/2.   beyond(S): Re S >= 1.
-- allowed(F): F obeys S1-S3 (a Dirichlet character).    mirrored(F): F obeys S6.   one: the trivial field.
claim grh:        |- all(imp(allowed(_0), all(imp(lock(_1, _0), split(_0)))))        -- 082
claim littlewood: |- all(imp(allowed(_0), grows(walk(_0), half)))  -- equivalent to grh; rh form: lib/rh.n
claim nyman:      |- eq(limit(gap(home, clocks)), zero)                              -- equivalent to rh
claim weil:       |- all(imp(test(_0), nonneg(energy(_0))))                          -- equivalent to rh
claim li:         |- all(imp(tick(_0), nonneg(li(_0))))                              -- equivalent to rh
claim newman:     |- eq(newman, zero)                 -- equivalent to rh; nonneg(newman) is proven
claim edge:       |- all(imp(beyond(_0), not(lock(one, _0))))         -- proven (Mathlib; 081)
claim dh:         |- not(all(imp(mirrored(_0), all(imp(lock(_1, _0), split(_0))))))  -- proven
```

`grh` and `dh` differ in one premise: `allowed` (S1–S3) against `mirrored` (S6) alone.

**2.1 Nyman–Beurling, Báez-Duarte (S1, S2, S4).** RH ⇔ d_N → 0, where
d_N² = inf_c ∫_0^∞ |[t ≥ 1] − Σ_{k≤N} c_k {t/k}|² dt/t² (Nyman 1950, Beurling 1955; Báez-Duarte
2003 for the dilations 1/k).
- *N1:* home, the constant arrow on every tick, is a limit of combinations of the first N clock
  positions, at the equal-split sphere weight (dt/t² puts the distance on σ = ½). The births'
  choice c_k = −μ(k) gives exactly 1 − t·m(N) for 1 ≤ t ≤ N, by 1.1. Proven: d_N² ≫ 1/log N
  (Burnol 2002). Same family: Franel–Landau (1924), the Farey fractions of order N (all click
  positions a/k of all clocks k ≤ N) evenly spread to within N^(½+ε).
- *Lacks:* any positivity or independence that bounds the distance. It is 1.1's remainder recast as
  approximation, and it meets the simultaneous homecoming (063: at X = lcm(1, …, Y) the μ-weighted
  positions total −M(Y)/2).

**2.2 Weil's explicit formula and positivity (S1, S2, S4, S6).** For a test arrangement g on the
growing line (smooth, compactly supported in (0, ∞)), with ĝ(s) = ∫ g(x) x^(s−1) dx,

    Σ_ρ ĝ(ρ) = ĝ(0) + ĝ(1) − Σ_p W_p(g) − W_∞(g),   W_p(g) = log p · Σ_{k≥1} (g(p^k) + p^(−k) g(p^(−k))).

- *N1:* the lockings on the left; home and its mirror (the poles); one local term per place. W_p
  lives at the sizes p^k, the time circle of p at every depth (S1, S2). W_∞ is space's
  principal-value term, built from Γ_R (057 `chain_density_eq`).
- *Criterion* (Weil 1952; Bombieri 2000): RH ⇔ the force energy E(f) = W(f ∗ f̃) ≥ 0 for every
  test f, where f̃(x) = f̄(1/x)/x is f's mirror centred on the observer (S6). Proven: the formula;
  positivity where no birth enters (W6); the one-gear-at-a-time ladder (060).
- *Lacks:* the reason (1.4, item 1). The births enter with a minus sign, so positivity is a
  competition, space's energy against all births' energy, not a sum of positive pieces.

**2.3 Li (S4, S6).** λ_n = Σ_ρ [1 − (1 − 1/ρ)ⁿ], with zeros paired with their mirrors. RH ⇔
λ_n ≥ 0 for all n ≥ 1 (Li 1997; Bombieri–Lagarias 1999).
- *N1:* z = 1 − 1/s sends the equal split to the unit circle and the mirror s ↦ 1 − s̄ to z ↦ 1/z̄.
  So λ_n is the n-th tick applied to the lockings as points of the circle: an off-split pair puts
  one point outside, whose powers pull λ_n negative. Twin: Σ_i (1 − (α_i/√q)ⁿ) ≥ 0 by Weil. Proven:
  λ_n is Weil's functional at a specific test, space's part (about (n/2) log n) minus the births'
  part (Bombieri–Lagarias).
- *Lacks:* a bound on the births' part for every n. It is 2.2 on one sequence of tests.

**2.4 de Bruijn–Newman (S4, S6, space's Gaussian).** H_t(z) = ∫_0^∞ e^(tu²) Φ(u) cos(zu) du, with
H_0(z) = ξ(½ + iz/2)/8. H_t has only real zeros exactly when t ≥ Λ (de Bruijn 1950; Newman 1976).
RH ⇔ Λ ≤ 0, Rodgers–Tao (2020) proved Λ ≥ 0, so RH ⇔ Λ = 0 (Polymath 15: Λ ≤ 0.22).
- *N1:* the mirror gives the force one real axis (Hardy's Z, 082). A Gaussian in log-size u,
  space's self-mirror, runs as heat flow: heating pulls lockings onto the split, cooling pushes them
  off. RH says the births' force needs no heating; Rodgers–Tao, that it tolerates no cooling.
- *Lacks:* for t ≠ 0, H_t has no Euler product. The flow forgets the births (S2), so nothing
  arithmetic forces Λ ≤ 0. Λ ≥ 0 came from zero statistics, not from births.

**2.5 Hilbert–Pólya, Berry–Keating (growing time, S6).** A self-adjoint H whose eigenvalues are the
γ (ρ = ½ + iγ) would give RH. Berry–Keating (1999): H = xp, the generator of x ↦ eᵗx; with cutoffs
its semiclassical count is (E/2π)(log(E/2π) − 1) + 7/8, the smooth part of N(E).
- *N1:* xp generates growing time. Its eigenfunctions x^(−½+iE) are growing-time turns at the
  equal-split weight, the one weight where growing time preserves energy ((U_t f)(x) =
  e^(t/2)f(eᵗx) is unitary on L²(0, ∞)); S6 centres it. MODEL §1: the conserved rates in turning
  time are the zeros' heights.
- *Lacks:* the operator. xp reproduces space's share of the count (θ(T)/π), not the births' share
  S(T). The births would have to enter as a boundary condition, and no one knows how. The twin has
  its operator: Frobenius on H¹, of dimension 2g.

**2.6 Connes' adele class space (S1, S2, S4, S6).** X = A_Q/Q^×, with A_Q = R × A_f and Ẑ ⊂ A_f.
Connes (1999): the scaling action realizes the zeros as an absorption spectrum; RH for all Hecke
L-functions ⇔ positivity in a global trace formula; the semilocal trace formula (finitely many
places) is proven. Connes–Consani: archimedean positivity on small support (2021) and, with
Moscovici, semilocal Sonin spaces (063).
- *N1:* X is time × space modulo the agreeing line. Ẑ is the ring of all S1 clocks at once (MODEL
  §1, Time.lean), R is the ruler, and dividing by Q^× identifies a tick read on every clock with the
  same tick on the ruler (the diagonal; 064: "a click turns every gear by one notch at once").
  Growing time acts on X; its closed orbits have lengths log p, the births. The trace has one local
  term per time circle, plus space.
- *Lacks:* the positivity, which is RH, and a square of X with an intersection theory (the
  arithmetic and scaling sites are candidates, without Hodge index). Meyer (2005) realizes the zeros
  spectrally on a nuclear Fréchet space: the spectrum is not the problem, the positive (Hilbert)
  structure is.

**2.7 Littlewood (S2, S3, S4, S5).** RH ⇔ M(x) = O(x^(½+ε)) ⇔ Σ μ(n) n^(−s) converges for σ > ½
(Littlewood 1912). GRH likewise for every allowed χ (070, Lean historical: the twisted walk bound
implies GRH).
- *N1:* 082's uniform unlocking: for every allowed arrow field and every rhythm, the births'
  twisted force converges right of the split. `lib/rh.n` states the RH case; 048 has the classical
  dictionary in Lean (walk exponent θ ⇔ no zero right of θ). *Lacks:* nothing; it is GRH.

**2.8 Zero-free regions (S1, S5; 081).** Mertens (1898): 3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0
on every prime clock gives |ζ(σ)³ ζ(σ + iτ)⁴ ζ(σ + 2iτ)| ≥ 1 for σ > 1, so there is no locking on
σ = 1 (081: anti-phase at τ forces in-phase at 2τ). de la Vallée Poussin (1899): none for
σ > 1 − c/log(|τ| + 2). Vinogradov–Korobov: 1 − c/((log τ)^(2/3)(log log τ)^(1/3)).
- *N1:* doubling positivity holds one clock at a time; summing over clocks only carries it. Its
  one lever is home's pole (all clocks in phase at τ = 0), worth 3/(σ − 1).
- *Why it stops at 1 − c/log τ:* a locking at β + iτ costs 4/(σ − β), against space's term of about
  ½ log τ (the Γ factor, which also sets the density of lockings, 1.1). The pole wins only within
  about 1/log τ of σ = 1. Independent clocks plus regular counting cannot do better: Beurling systems
  with N(x) = cx + O(x^θ), θ < 1, obey every such inequality, yet some have prime errors as large as
  x·exp(−c√log x) (Diamond–Montgomery–Vorhauer 2006). Positivity that survives resizing the gears
  cannot reach ½ (059, 064).
- *Repository note:* 048 and 050 compile an external Lean proof of a zero-free half-plane
  Re s > 0.875 (Liu, arXiv 2610.12234). It is not this positivity. Its method is not analysed here,
  and the November 4 run could not rebuild it (missing dependencies).

**2.9 Zero density, Bohr–Landau (S1, S4, S5).** For each σ > ½, N(σ, T) = O(T), against
N(T) ~ (T/2π) log T (Bohr–Landau 1914): almost all lockings are within ε of the split. A positive
proportion lie on it (Selberg 1942; more than 1/3, Levinson 1974; more than 2/5, Conrey 1989).
- *N1:* the energy law (065): cross terms between distinct ticks average out over rhythms, so
  almost every rhythm has the average energy. 081: Σ p^(−2σ) < ∞ exactly when σ > ½.
- *Lacks:* every rhythm. Averages cannot see a single rhythm (072). This is 082's hole.

**2.10 Davenport–Heilbronn (S1 and S6, without S3).** f(s) = ((1 − iκ)/2) L(s, χ) +
((1 + iκ)/2) L(s, χ̄), with χ mod 5, χ(2) = i, and κ chosen so that f has the mirror (Titchmarsh
§10.25). It has lockings right of the split, beyond σ = 1 and inside the strip (073 record:
0.8085 + 85.699i).
- *N1:* an arrow field on level 5 (S1) with the mirror (S6), but merging does not compose its arrows
  (a(2)a(3) ≠ a(6)): S3 fails, so no births stand behind it. It passes the averaging tests of 2.9,
  which use only mean squares.
- *Lesson:* every proof must use S2 and S3 (the Euler product) at every rhythm, together with S6,
  and must fail for f.

**The pattern.** Every equivalent criterion pits space's term against the births' term. Space's term
is archimedean, has density log t, and is positive on its own for small support (Weil's W_∞, Li's
(n/2) log n, xp's count, the Sonin trace); the births' term is subtracted, all clocks together.
Every proven result avoids the competition: it works one clock at a time (2.8), averages over
rhythms (2.9), keeps space alone (small support), or uses the mirror alone, which 2.10 shows is not
enough. What every row lacks is 1.4: a reason for the competition to come out positive. In the
twin, that reason is the geometry of Frobenius's graph.

## 3. Three targets for an N1 attempt, ranked

### Target 1: positivity across one birth (Hodge index, semilocally)

- **Lemma (N1).** For a reach L ≥ 1, let E_L be the force energy on test arrangements f supported
  in [1/L, L]. Then f ∗ f̃ lives in [1/L², L²], so only births p ≤ L² enter (W_p(f ∗ f̃) = 0
  otherwise). E_L is home, mirror and space minus finitely many births. **Claim: E_L ≥ 0 for every
  L.** The attempt is an induction on the reach: as L grows, space's term moves continuously and S2
  adds one birth at each L = √p.

  ```
  claim energy.base: below(L, root2) |- nonneg(energy(L))   -- proven: Yoshida 1992 (084 corrects the attribution)
  claim energy.all:  |- all(nonneg(energy(_0)))              -- equivalent to rh (Weil)
  ```
- **Status.** All L together: a known equivalent of RH (Weil's criterion). L ≤ √2: proven. Each
  extension past a birth: genuinely open.
- **Why it is the bottleneck.** It is the integer form of W6, the one step of Weil's proof with
  neither an analogue nor a substitute (1.4). 2.2, 2.3 and 2.6 are this positivity in other
  coordinates.
- **What feeds it.** The explicit formula (020's Weil bridges, Lean historical; 057's chain side,
  Lean). 063 (Lean): `exact_defect` and `defect_bound` (in a log-interval of length d, adding a
  birth changes the positive trace density by exactly its Weil term, up to O(e^(−d/2))), and
  `weighted_pole_cancellation`. 062: `nudge_rigid_summable` (Lean), and forcing records saying each
  repair must be the next birth at its exact place and weight (records, not evidence). 060's
  one-gear ladder (Lean).
- **The known sub-hole (063).** The positive semilocal trace over-counts home: a finite Euler
  product has a pole of order |S| where ζ's is simple, so the raw positive part diverges as births
  are added. The step must count home once. S1 has the matching law, "only home is home on every
  level" (Time.lean `only_bang_home_everywhere`): one home on the ring. A hint, not a mechanism.
- **New structure N1 needs:** an energy record (a quadratic form on arrangements with a provable
  "≥ 0"; 065 stuck item 4); the reach as a parameter, with S2 adding births at L² = p and S4's
  space term moving continuously; test arrangements (real-weighted growing-time turns, compactly
  supported in log-size, imported as an analytic interpretation); the single home as a rule that
  renormalizes the shared pole.

### Target 2: one operator for both drawings (Frobenius = the tick)

- **Lemma (N1).** On X = (time ring × ruler)/(agreeing line) there is a positive energy (an inner
  product on arrangements) for which growing time acts by energy-preserving turns, whose closed
  orbits are the births (length log p, depths k), and whose trace over a window is the explicit
  formula (2.2). Then every locking is a rhythm of a conserved growing time, so it lies on the split.
- **Status.** With the positivity, this is a known equivalent of RH (Connes 1999: positivity of the
  global trace formula). Without it, realizations exist (Connes' absorption spectrum; Meyer 2005 on
  a Fréchet space). Constructing the positive structure is open.
- **Why it is the bottleneck.** It is the object the twin has and the integers lack (1.4, item 3).
  In Weil's proof positivity is not estimated: it comes from the geometry of Frobenius's graph.
  Target 1's inequality would then follow instead of being estimated. N1's core assumes no numbers,
  so a base below Z, over which Spec Z would be a curve, is not foreign to it. Whether placements
  can be that base is untested.
- **What feeds it.** Connes 1999 and Meyer 2005; Tate's thesis (Poisson summation on A_Q/Q, so S6
  holds exactly on X); Time.lean (in the N1 registry and `lib/import_time.n`: levels cycle and
  agree, only home is home everywhere, the mirror, the Chinese remainder split); 078 (Lean), whose
  Scale.md obstruction says finite-center arrows are not Cauchy in the odometer's square norm, so
  tick-time conservation does not transfer naively, as 076 warned.
- **New structure N1 needs:** the time ring as the limit of clock levels (S1: levels agree) and the
  ruler as a real size; the quotient identifying a tick on every clock with the same tick on the
  ruler; growing time acting on it, with closed orbits and a trace (homecomings in growing time at
  k·log p); an energy on arrangements over it; and a square of X with an intersection pairing
  (W4–W6).

### Target 3: the pair floor (the square, finitely; Stepanov's shape)

- **Lemma (N1).** With U = ⌊√N⌋,

      Q(N) = Σ_{a,b≤U} μ(a)μ(b)⌊N/(ab)⌋ ≥ −C_ε N^(½+ε).

  ```
  claim pair.floor: |- upper(neg(pairs), half)     -- 079 (Lean, historical): pair.floor implies rh
  ```
- **Status.** A known equivalent of RH: 079 proves M(N) = 2M(U) − Q(N) and
  `RH_of_pair_lower_bound`, and RH bounds both M's. Open.
- **Why it is the right finite target.** It has Stepanov's shape, one side plus the mirror (W8, B6,
  052), and the twin answers it exactly. Counting the twin's triples by shell (deg abc = n), the
  kernel q^(n − deg a − deg b) is rank one: Q_q(n) = qⁿ·m_q(⌊n/2⌋)² with
  m_q(k) = Σ_{deg a≤k} μ(a) q^(−deg a), a perfect square that is 0 for n ≥ 2. In the integers
  ⌊N/(ab)⌋ = N/(ab) − {N/(ab)}, so

      Q(N) = N·m(U)² − Σ_{a,b≤U} μ(a)μ(b){N/(ab)}:

  the twin's square minus the births' pairing of the clock positions where the ruler cuts the square
  of small births. The lemma says this pairing never exceeds the square by more than √N: 1.1's
  extra, on pairs, in finitely many terms.
- **What feeds it.** 079; 052; 046 (stacking); 044 (parity blindness: sieves see the arrow only
  through the walk); 060 and 079's J(N) ≥ 0 (the lcm kernel, Selberg's Λ², positive but blind to
  arrows); 078 (merging adds depths: product, not lcm); 063 (`uniform_sawtooth_implies_RH`).
- **The barrier.** The kernel is indefinite (079: a 2×2 minor is −5), and positive kernels built
  from homecoming counts cannot see μ (Selberg's parity problem; 044). The lever must be S3's arrows
  composing under merging, the product kernel and the Euler product: exactly what
  Davenport–Heilbronn lacks.
- **New structure N1 needs:** pair placements (a, b) with the floor as a homecoming count on the
  square; "≤" and growth records (065 stuck item 3); {N/(ab)} as an S1 reading at the reach; a
  positivity that sees arrows on pairs (064's empty quadrant).

**Why this order.** Target 1 is the exact missing step, with the most checked material around it.
Target 2 is the reason Target 1 would hold, and needs the most new structure. Target 3 is the most
native to N1 (finite arithmetic and one imported Landau step), but no structural lever is known.

## Next

R5 starts with Target 1: an energy record and the reach induction as force-module rules, the
explicit formula and the base case as named imports (K5), then the first step, past the birth 2 at
L = √2. Target 3's finite pieces (the pair identity, the twin's square) can be written now on
`lib/arrows.n` and `lib/rh.n`.

## Status

A map; nothing is proved here. Classical results are cited as known theorems and Lean results with
their recorded status. The N1 formulas are schematic, except `tick.balance` (`lib/arrows.n`). Each target is a known equivalent of RH or at least as strong.
