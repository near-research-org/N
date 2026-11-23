# Keeping the mixed Gram kernel intact

**Result:** no off-diagonal power saving is established. The exact product-column
reduction is connected to OAI's existing reduced Poisson identity; the dual range
shows precisely why the inverse-only moment estimate does not transfer.

## Product columns, without Cauchy

For finite ideal sets A,B and fixed weights f,g, put

```text
c(I) = Σ_{a in A, b in B, ab=I} f(a)g(b).
```

Complete multiplicativity gives the exact identity

```text
(Σ_a f(a)ψ_u(a))(Σ_b g(b)ψ_u(b)) = Σ_I c(I)ψ_u(I).
```

For the detectors, f contains the Möbius coefficient and its smooth profile,
and g contains the plain profile. Normalizations can be included in f,g.
This retains all cross terms. An amplifier can be included by repeating the
same product-column construction.

The available theorem
`OAI.SevenEighths.CenteredMomentFirstEnergy.finiteHeckeEnergy_reduced_poisson`
then expresses the smoothed energy as

```text
Σ_I Σ_J c(I) conjugate(c(J)) · fixed_row_weights(I,J) · reducedFirstSum(I,J).
```

Unlike the inverse moment inequality, this identity accepts arbitrary fixed
coefficients c(I). Their independence of the outer variable u is essential.
`KernelAttempt.lean` supplies the exact product-column connection and the
actual Hecke mixed-energy Poisson identity. Both theorems passed Lean 4.34.1;
`#print axioms` contains only `propext`, `Classical.choice`, and `Quot.sound`,
with no warnings or `sorry`. The log is `build/KernelAttempt.log`.

This is a fixed-profile, fixed-height identity. The detector witnesses can
select heights and profiles depending on the outer row; their existing
maximal/Mellin wrappers require a uniform energy estimate before that varying
family can be bounded. The identity does not supply such an estimate.

## The uncontrolled term and its scale

`reducedFirstSum`, in `Moments/CanonicalFirst.lean`, first separates common prime
support, principal subsets, active conductor, and two residual generators.
For a principal subset with generator e, residual generators a,b and active
conductor q, its Fourier weight is

```text
W_hat((U / Norm(e)) · Norm(h) / Norm(abq)).
```

For generic coprime column ideals I,J, the common support and active conductor
are trivial. If their norm length is V, the nonzero dual variable has its
natural norm scale V²/U. This is a Schwartz decay scale, not a literal sharp
support cutoff.

At the critical split:

| Columns | Column length exponent | Dual norm exponent |
|---|---:|---:|
| Inverse with Q_I | r+z_I = 0.857816810 | 2(r+z_I)−1 = r = 0.715633620 |
| Inverse times plain | r+m = 1.124227147 | 2(r+m)−1 = 1.248454294 |
| Inverse times plain times Q_I | r+m+z_I = 1.266410337 | r+2m = 1.532820674 |

The inverse-only estimate sits at a recursive self-scale, because 2z_I=1−r.
Opening the plain detector adds **2m** to the dual exponent. Removing zero
frequency or the I=J diagonal does not remove this long nonzero-frequency sum.
Moreover, I≠J is not always an oscillatory pair: sixth-power-related columns
can share the same residue-character row. Those resonant blocks must also be
separated using the common-support machinery.

The required new estimate is cancellation in the weighted **I,J,h sum**, with
c(I) the moving truncated Möbius convolution—not merely a bound on each Fourier
factor or a fresh application of the existing identity.

## Why the existing moment inputs do not close it

`HeckeInverseAmplification.RawMoment` requires the fixed Möbius coefficient
with a radial profile and the short-length condition D^(1+c)≤U. The collapsed
mixed coefficient has neither that prescribed shape nor that length.

`Inversion/InitialTotalEnergy.original_input_bound` uses, in exponent notation,

```text
r + 2z ≤ m_outer − 2gap,
2r + 8z ≤ 3m_outer − 2gap.
```

Treating the full plain detector as another prime mark changes the first left
side from r+2z_I=1 to 1+2m≈1.817187, outside the available range. Treating the
whole product as a single polynomial instead returns the long dual ranges
above. Absolute values in the pair expansion discard exactly the joint
correlation being sought.

## What remains worth attempting

Retain the restricted divisor convolution inside the reduced Fourier kernel
through the first Poisson transform. The concrete missing bound is a saving
η=δ(1−x)/200 in the amplified mixed energy, uniformly near the critical split,
with all original support, zero-extension, smoothness and height hypotheses.
No theorem in this attempt supplies that saving or improves a zero-free region.

Sources inspected locally: `Moments/FirstEnergy.lean`, `CanonicalFirst.lean`,
`SourceRow.lean`, `HeckeExpansion.lean`, `Hecke/InverseAmplificationRaw.lean`, and
`Inversion/InitialTotalEnergy.lean` in the OpenAI slice.
