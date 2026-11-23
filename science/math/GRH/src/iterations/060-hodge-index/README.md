# 060 — Toward N's Hodge index: positivity as pure rotation of the glyph rings

Weil proved RH for curves from two exact facts: a duality (Riemann–Roch) and a positivity
on the product C × C (the Hodge index theorem; the proved theorem, not the open Hodge
conjecture). 059 showed that a proof for ζ must also be exact. This folder starts the
second fact in N.

## The ratio group and its rings

Kernels K(m, n) that depend only on m/n are functions on the group of glyph ratios: one
integer exponent per glyph. Its characters are choices of one angle per glyph, a
position for every ring τp. By Bochner's theorem, such a function is positive
(Σ a_m a_n K(m, n) ≥ 0 for all finite a) exactly when it is a positive superposition of
characters. Positive means pure rotations: unitary characters.

| kernel | its spectrum (ring configurations) | positivity |
| --- | --- | --- |
| the fold, fold(mn) = [m/n is see-through] | every ring at 0 or a half-turn, uniform weights (λ is one of these configurations) | **proved**: [FoldPairing.lean](FoldPairing.lean) `fold_pairing_nonneg` |
| Weil's form | coherent spins: every ring τp turned to γ·log p, one frequency γ for all rings (the infinite gear), with γ running over ζ's zeros | ⇔ RH |

`fold_pairing_nonneg` is proved exactly by its spectrum: Σ a_m a_n fold(mn) is the average,
over the 2^|P| half-turn configurations of the rings, of (Σ a_m χ(m))².

## RH, read this way

A zero 1/2 + iγ gives the coherent spin m ↦ m^(iγ): every ring turned by γ·log p. If γ is
real, this is a pure rotation and contributes |Σ a_m m^(iγ)|² ≥ 0. If γ is not real (a
zero off the line), the spin grows or damps instead of rotating, and positivity fails.

> **RH ⇔ every coherent spin of the glyph rings is a pure rotation.**

This is Weil's criterion through Bochner's theorem, in N's vocabulary. Hodge index does
the same job for curves: it forces Frobenius to act by rotations (|α| = √q).

## The ladder of exact positivities

| rung | positivity | spectrum | status |
| --- | --- | --- | --- |
| fold | Σ a_m a_n fold(mn) ≥ 0 | half-turn ring configurations | `FoldPairing.lean`: proved |
| shared glyphs, any σ ≥ 0 | Σ a_m a_n gcd(m,n)^(2σ) (mn)^(−σ) ≥ 0 | product of per-ring Poisson kernels; on the gear's line, \|ζ(σ+it)\|²/ζ(2σ) (σ > 1) | `SharedGlyphs.lean`: proved (Jordan-totient squares, one per common sub-word) |
| chain prefix, any a > 0 | Σ a_m a_n (min(m,n)/max(m,n))^a ≥ 0, i.e. e^(−a\|log m − log n\|) | real-place Poisson, on the coherent line | `SharedStructure.lean`: proved (one square per shared chain step) |
| chain × glyphs | gcd(m,n)^(2σ) min(m,n)^(2a) (mn)^(−σ−a) | couples the rings through the chain | `chain_glyph_nonneg`: proved |
| height (chain × glyphs × see-through) | gcd(m,n)^(2σ) (m²+n²)^(−σ) = (a²+b²)^(−σ) for m/n = a/b | real place couples the rings via see-through Gaussians e^(−t·m²) | `HeightKernel.lean`: proved, every σ > 0 |
| σ = 1 | 3 + 4cos θ + cos 2θ = 2(1+cos θ)² ≥ 0, ring by ring | ζ ≠ 0 on Re s ≥ 1 | `RingLadder.lean`: proved (wraps Mathlib) |
| σ > 1/2 | Re ξ′/ξ(σ+it) > 0 for every t | ⇔ RH (Lagarias); ⇔ \|ξ(σ+it)\| increasing in σ (Sondow–Dumitrescu 2010) | open; known for σ > 1 |

**What the ladder shows.** Every proved rung is *ring by ring*. The kernel is a product over glyphs of a positive kernel on that glyph's ring alone, or a sum of per-ring positive terms. Such positivities are robust: they survive resizing glyphs, so by 059 they cannot reach 1/2. They also stop exactly at σ = 1, because there the glyph weights Σ Λ(n) n^(−σ) stop diverging and a per-ring inequality no longer forces anything.

The top rung is different in kind. It says one specific function, the σ-derivative of log |ξ|, the completed shared-glyph spectrum, is positive on the coherent line, where every ring turns by t·log p at once. Read this way, RH says **the completed shared-glyph tower grows as σ moves right from 1/2**. It is the same tower whose finite-section positivity is proved for every σ; what is open is how it *changes* with σ.

At σ = 1/2 itself, Re ξ′/ξ ≡ 0 by the functional equation (see-through self-duality): the tower is flat on the line. So the open statement is first order in σ at the line, plus monotonicity off it.

## The coupling rung, and where it lands

`height_kernel_nonneg` couples the rings exactly. In (m²+n²)^(−σ) = Γ(σ)⁻¹∫ t^(σ−1) e^(−tm²) e^(−tn²) dt,
the real place enters through see-through words, the same Gaussians as Θ. Convolving the glyph
kernel with the see-through kernel on the scaling line gives the Eisenstein series
E(iy, σ) = Σ_{coprime a,b} (y/(a²+b²y²))^σ. Hecke's integral gives, for σ > 1,

  ∫_0^∞ E(iy, σ) y^(it) dy/y ∝ |Γ((σ+it)/2)|² |ζ(σ+it)|² / (Γ(σ) ζ(2σ))  ∝ |ξ(σ+it)|² up to σ-only factors.

So SL₂(ℤ), which mixes chain and glyphs through a ↦ a + b, is the natural exact coupling.
Its exact positivity is the self-adjointness of the Laplacian, and that lands back on σ = 1:

- **Maass–Selberg ⇒ ζ ≠ 0 on Re s = 1** (Sarnak's Eisenstein proof of the PNT). E(z,s) is
  normalized by ξ(2s), so its unitary axis Re s = 1/2 sees ζ on Re = 1.
- **ζ's critical line sits at E-parameter 1/4**, the poles of φ(s) = ξ(2s−1)/ξ(2s). That is
  outside the unitary region, where no norm is positive (Pavlov–Faddeev, Lax–Phillips,
  Bombieri–Garrett).
- **Hecke periods** along iℝ₊ reach critical values only as squares |ξ(1/2+it)|², which say
  nothing about the sign of Re ξ′/ξ.

## The map so far

Every exact positivity built here lands on a classical landmark:

| construction | lands on |
| --- | --- |
| ring by ring (fold, gcd, 3-4-1) | σ = 1 (de la Vallée-Poussin) |
| chain damping of Weil (061) | the zero-free half-plane dial, open below a = 1/2 (quasi-RH) |
| SL₂(ℤ) coupling, self-adjoint | σ = 1 again (Maass–Selberg) |
| SL₂(ℤ) periods | squares \|ξ\|², no sign |
| Weil's form itself | RH, the endpoint a = 0 |

The positivities available come in two kinds: squares, and norms on a unitary axis. For
GL(1) and GL(2) Eisenstein spectra the unitary axis corresponds to Re s = 1 for ζ. RH needs a
Hilbert space whose unitary axis is ζ's critical line itself, so that Weil positivity is a
norm. In the function-field case that space exists (cohomology of C × C, Hodge index). Over ℤ
the proposed candidate is Connes' adele class space, where positivity is again open.

## Next

- **Couple the rings.** The only exact coupling available is the functional equation (057's Θ(1/t) = √t·Θ(t)), which ties σ to 1 − σ. Look for a positivity that uses it, not per-ring inequalities. The function-field analogue does this through the intersection form on C × C (Castelnuovo–Severi), which is global, not a product of local pieces.
- **Damped Weil (061).** Positivity for every a > 0 is an RH-conditional
  prediction supported by finite numerics, not a theorem established here.
  The proposed margin is ≈ 0.0924·a; proving the whole family remains open.
- **The derivative kernel.** ∂σ of the shared-glyph kernel is −d(m,n)·K_σ(m,n), with d the size of the unshared glyphs. Express Re ξ′/ξ(σ+it) as the spectrum of an explicit glyph kernel (chain side minus glyph distance), and ask which finite sections of it are exactly positive.
- **The exact identity** (unchanged): Weil's kernel as a positive superposition of pure ring rotations, built from self-duality and the Euler product.

## Status

Historical Lean finite kernel positivities and classical comparisons.
The damped-family statement is conditional/exploratory; a global completed-zeta
positive pairing has not been constructed.
