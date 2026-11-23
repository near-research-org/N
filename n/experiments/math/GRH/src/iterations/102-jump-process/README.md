# 102 — The first birth as a killed jump process

084's Lemma 1 writes Weil's form exactly as space's jiggle: for h on the reach I = [−a, a],

    Q(h) = 2AB + J(h) + K(h) − C_∞‖h‖² − √2 log 2 ⟨τ_{log 2} h, h⟩,

J the jumps inside the reach (weight w(s) = e^(−s/2)/(1 − e^(−2s))), K the killing for jumps out of
it, C_∞ = γ + π/2 + log 8π, the last term the birth's one jump, and A, B mirror and home. This is the
energy of a jump process on I, killed when it leaves, with the birth adding one jump of length
log 2. Computed here directly in position space (`jump.py`, Legendre bases of 16, 24, 32 functions,
output `jump.txt`); exploratory double precision, Rayleigh–Ritz.

## Validation

- **Space alone** (no birth) loses positivity at L² = 2.27: lowest even eigenvalue +1.8·10⁻⁵ there,
  −4.1·10⁻³ at 2.4 (084; Connes–Consani).
- **With the birth 2**, the lowest even eigenvalue at L² = 3 is 5.6·10⁻⁸ (Connes–Consani: below 6·10⁻⁸).
- Stable in the basis size to three digits.

## The structure (`structure.py`, output `structure.txt`)

In the even sector A = B, so home and mirror enter as the rank-one term 2A(h)². Everything else,

    M = J + K − C_∞ − √2 log 2 · τ,

couples distinct points only with negative weights (every jump, including the birth's, is a
negative off-diagonal kernel; killing and C_∞ are diagonal). So M is a Markov (positivity-preserving)
form, irreducible since w > 0, and its lowest state is strictly positive and simple (Perron–Frobenius).
Exact linear algebra then gives, for M with one negative eigenvalue:

    Q ≥ 0 on the even sector  ⇔  (i) M ≥ 0 off its lowest state,  and  (ii) 2 aᵀ M⁻¹ a ≤ −1,

with a the home functional. (i) is a spectral gap of the jump process; (ii) says the home term pays
for the positive lowest state.

| L² | M: lowest, second (with birth) | 2aᵀM⁻¹a (with birth) | M: second (space only) | 2aᵀM⁻¹a (space only) |
| --- | --- | --- | --- | --- |
| 2.00 | −1.286, +0.582 | −1.0012 | +0.582 | −1.0012 |
| 2.27 | −1.588, +0.188 | −1.000099 | +0.414 | −1.000016 |
| 2.40 | −1.721, +0.094 | −1.000026 | +0.348 | **−0.9959** |
| 2.60 | −1.897, +0.028 | −1.000003 | +0.260 | **−0.9774** |
| 2.80 | −2.045, +0.0059 | −1.0000004 | +0.185 | **−0.9302** |
| 3.00 | −2.170, +0.00095 | −1.00000006 | +0.120 | **−0.8160** |

The lowest state of M is positive in every case (min/max of h₀ on I between 0.34 and 0.49).

## What the birth does

- **It makes (ii) hold.** Space alone fails past L² = 2.27 because (ii) fails: its positive lowest
  state is not deep enough for the home term to pay for it (−0.816 at L² = 3). The birth's jump
  deepens the lowest state (−1.84 → −2.17 at L² = 3) and pins (ii) just below −1, with margin about
  6·10⁻⁸ at L² = 3: the near-zero eigenvalue of Weil's form is this near-equality.
- **It costs (i).** The birth drives the jump process's second eigenvalue down from 0.12 to 0.00095
  at L² = 3: the spectral gap closes as the reach approaches 3.

So positivity across the first birth is two inequalities about one jump process:
**(i) a spectral gap** (margin ~10⁻³ at L² = 3) and **(ii) one scalar inequality for its positive
lowest state** (margin ~6·10⁻⁸). This replaces the semilocal Sonin route, which fails here (101).

## Connection to 5.2

M is the Markov (positivity-preserving) part of Weil's form; home and mirror are the only part that
is not, and in the even sector they are rank one. That is the Hilbert-space form of effectivity
(096–098): positive sections stay positive under everything except home's own term.

## Correction (104)

The two conditions above are the **even** sector only. The odd sector adds two more, (i′) M_o ≥ 0 and
(ii′) 2⟨a, M_o⁻¹a⟩ ≤ 1; the complete statement and its proof are in [104](../104-reduction/README.md).

## Status

Exact: the decomposition (Perron–Frobenius for the Markov part, the rank-one criterion). Numerical
(exploratory, converged in the basis): the margins of (i) and (ii). Proving (i) and (ii) at L² ≤ 3
would prove the first birth's rung structurally. RH is not proved here.
