# 059 — Why the see-through side wins: it wins with zero margin

The kernel (053 `SeeThroughKernel`) asks that, at every window, the see-through
self-duality energy (the chain side) is at least the glyph energy. This note records
what the numerics (055) and one known theorem say about *how* it wins, and what that
rules out for any proof.

## 1. The integers sit exactly on the edge

High-precision scans (055 `hiscan.py`, 96 digits, 40 modes): resize one glyph and
measure the window in which Weil positivity survives.

| support S | λ_min at the integers | admissible resizing of ◆ | of ● |
| --- | --- | --- | --- |
| 1.0 | 1.1·10⁻⁶ | [−5.9·10⁻⁶, +2.9·10⁻³] | — |
| 1.3 | 5.5·10⁻¹¹ | [−1.8·10⁻¹⁰, +7.7·10⁻⁷] | [−1.8·10⁻⁷, +3.1·10⁻⁵] |
| 1.6 | 2.3·10⁻¹⁷ | [−6.3·10⁻¹⁷, +2.1·10⁻¹²] | [−1.2·10⁻¹⁴, +2.9·10⁻¹¹] |
| 1.8 | 6.6·10⁻²³ | [−4.3·10⁻²², +2.2·10⁻¹⁷] | [−2.0·10⁻²⁰, +2.3·10⁻¹⁶] |

- The window shrinks to a point as the support grows.
- The integers always sit a few λ_min above its lower edge, and λ_min falls
  doubly exponentially (Zhu's law, λ ≈ exp(−2π²e^S)). So in the limit the integers are
  *exactly* on the boundary: shrinking any glyph by any fixed amount breaks positivity
  at some window.

## 2. The same criticality, in another dial: de Bruijn–Newman

ζ's completed function is the Fourier transform of a kernel built from see-through words:
Ξ(z) = ∫ Φ(u) cos(zu) du, with Φ(u) = Σ_n (2π²n⁴e^(9u/2) − 3πn²e^(5u/2)) e^(−πn²e^(2u)).
Run it through the heat flow, H_λ(z) = ∫ e^(λu²) Φ(u) cos(zu) du. There is a constant Λ
such that H_λ has only real zeros exactly when λ ≥ Λ.

- RH ⇔ Λ ≤ 0.
- Rodgers–Tao (2018) proved Λ ≥ 0 (Newman's conjecture).
- Upper bounds: Λ ≤ 0.22 (Polymath 15, 2019), later 0.2.

So *if RH is true, it is barely true*: ζ sits exactly at the edge of the real-zero
family. Our glyph-rigidity scans show the same thing in the glyph-size dial: the
integers sit exactly at the edge of the Weil-positive region.

## 3. Where the edge comes from: each glyph's dual lattice

The glyph p enters the glyph side as P_p(g) = Σ_{k≥1} 2 log p · p^(−k/2) g(k log p).
Poisson summation over k gives

  P_p(g) = Σ_{m∈ℤ} K_g(2πm / log p) − log p · g(0),  K_g(ω) = ∫ e^(−|x|/2) g(x) e^(iωx) dx.

So glyph p acts on positivity through the *dual lattice* of its ring τp: frequencies
spaced 2π/log p. Resizing p rescales that lattice, and the change is first order:

  dP/d(log p) = −[g(0) + Σ_m (2πm/log²p) K_g′(2πm/log p)].

At the integers, all the glyphs' lattices together, with the see-through self-duality,
make up ζ exactly (Euler product × Γ_ℝ). A misplaced glyph leaves its lattice out of
step: the trip seen in 055 (a phantom zero) is the ground state responding to that
mismatch.

## 4. What this rules out

A proof of the kernel cannot be **robust**. Any argument that proves positivity with a
margin stable under small changes of the glyph sizes would also prove it for slightly
shrunken glyphs, which is false. A proof must use the glyph sizes *exactly*:

- each glyph is exactly where the chain puts it (◆ = 𝒩 blank, and the next glyph is
  the first word not built from earlier ones);
- the see-through self-duality is exact (Θ(1/t) = √t·Θ(t), 057);
- the Euler product is exact (the fold and composition, 041).

In N terms, the kernel must follow from the *exact* periodicity laws, not from any
inequality that survives perturbing them. This removes every "estimate with slack"
approach: zero-density bounds, large sieves and mean values all prove things that
survive small perturbations of the glyphs. It points to identities, the way RH for
curves over finite fields follows from an exact positivity (Castelnuovo–Severi /
Hodge index), not from estimates.

## Correction (062)

Section 4 is too strong as stated. It applies to proofs of the *exact* positivity. RH also
has robust equivalents with slack, which survive glyph perturbations:
- the walk bound M(x) = O(x^(1/2+ε)) of 047/048;
- Weil's form bounded below uniformly in support, Q(f) ≥ −C‖f‖² (062).

A resized-glyph system keeps ζ's zeros in Re s > 0 and adds a lattice on Re s = 0, so its walk
bound holds iff RH, while its Weil positivity fails. Robust statements reduce to zero-free
half-planes. They are not ruled out, but they run into the quasi-RH wall (061).

## Honest status

- Sections 1 and 3 are numerics plus a short classical derivation (Poisson). Section 2
  cites known theorems (Rodgers–Tao; Polymath 15).
- Section 4 is qualified by the correction above: finite scans do not rule out
  robust reformulations with slack or every possible proof strategy.
- None of this proves RH. It says what kind of proof is still possible.
