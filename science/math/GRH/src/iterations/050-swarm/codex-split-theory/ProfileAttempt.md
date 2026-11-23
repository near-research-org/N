# Detector-profile attempt

**Result:** the two critical detectors already have the same annular profile.
Lean proves this using OAI's actual definitions. It also proves that replacing
one annular product by a function of the product variable cannot have uniformly
small error: that error is at least 1/2. No improved moment or zero-free exponent
is proved.

## The inverse cutoff is inactive at the critical split

OAI defines

```text
inverseProfile(V,W,Dstar,D)(x) = V(D*x/Dstar) * W(x).
```

Its actual W is `positiveAnnular`, supported in (1/2,2), and V=`cutoff` is one
on [0,1]. Therefore, whenever 0≤D and 2D≤Dstar with Dstar>0,

```text
inverseProfile(cutoff,positiveAnnular,Dstar,D) = positiveAnnular.
```

`ProfileAttempt.lean` proves this as `inverse_profile_eq_annular`. It also
proves the exact detector rewrite `critical_inverse_detector_same_profile`.
The split version takes D=U^r, Dstar=U^(r+m), requiring only U>0 and U^m≥2.
At the critical m≈0.408594, this condition holds for sufficiently large U.

Consequently, an incompatible choice of inverse and plain profiles is **not**
the obstruction at the worst split. Their scales U^r and U^m still differ, as
do their Möbius/unweighted coefficients. The inverse guard matters near r=t,
including the other adverse, long-detector branch; the equality above does not
remove that branch.

## Exact and approximate product-only folding

The same Lean file proves

```text
¬ ∃ H, ∀ x>0, y>0, W(x)W(y) = H(xy).
```

For the actual OAI annular profile, W(1)=1 and W(2)=0. The points (1,1) and
(2,1/2) have the same product but profile products 1 and 0. Thus a nonzero
separable annular pair cannot itself depend only on the product norm.

More quantitatively, `annular_product_uniform_error` proves that

```text
∀ x>0,y>0, |W(x)W(y) − H(xy)| ≤ ε  ⇒  ε≥1/2.
```

This rules out obtaining a power-small **uniform profile error** simply by
replacing the dyadic pair with a product-only weight. It does not rule out
cancellation of the error after arithmetic summation or averaging over the
character family. A nonseparable kernel or a relation across several dyadic
blocks remains possible, but would need a different moment argument.

Full Möbius convolution cancellation applies after all divisors of a product
are included with a common product-only weight. A single dyadic pair retains
weights W(Na/X)W(Nb/Y), so that cancellation does not apply. Folding every scale
makes the complete convolution independent of the character; the zero-sensitive
information remains in the removed boundary or complementary blocks.

## What profile freedom the detector theorem actually has

The lower-level `terminal_uniform_lower` and `exists_dyadic_zero_witness` in
`Hecke/DetectorLower.lean` permit cutoffs V,T bounded by one, equal to one on
[0,1], with the prescribed terminal support. The exported
`exists_normalized_product` in `Hecke/DetectorNormalized.lean` fixes
`cutoff` and `positiveAnnular` after the common-frequency Fourier separation.
It does not provide arbitrary coupled two-variable profiles as a parameter.
Changing the cutoffs therefore requires re-establishing the relevant uniform
Fourier/Mellin seminorm bounds. Making the transition U-dependent can introduce
powers of U into those constants; no cancellation of such a cost was proved.

The sharp support and plateau facts are supplied by
`Dictionary/InverseUniformSource.lean` (`positiveAnnular_support_sharp`) and
`Hecke/DetectorProfilesCutoffs.lean` (`cutoff_one`). The exact profile definition
is in `Hecke/DetectorDyadicBridge.lean`.

## A tempting scale swap, and its boundary

For the Liouville-weighted detector Λ and plain detector S, finite sums satisfy

```text
Λ_X(ψ) S_Y(ψ) = Λ_Y(λψ) S_X(λψ).
```

Indeed λ(b)²=1 on nonzero ideals, so Λ_Y(λψ)=S_Y(ψ), while
S_X(λψ)=Λ_X(ψ). Equivalently, reversing the two divisor scales multiplies their
Liouville coefficient by λ(n). This statement is an elementary algebraic
observation here, not an additional Lean theorem in this file.

The resulting completely multiplicative coefficient function λψ is not supplied
with the finite-ray-conductor `HeckeFamily.Character` structure required by the
unweighted detector's L-function/functional-equation estimates. Values being
roots of unity alone do not supply that structure. Thus the swap cannot simply
turn the long Liouville factor into an admissible short unweighted Hecke factor.
For Möbius coefficients, the same identity also fails without further
squarefree/coprimality restrictions.

## Verification and next step

Lean 4.34.1 accepted `ProfileAttempt.lean`, with no warnings or `sorry`.
All five printed theorem reports contain only `propext`, `Classical.choice`,
and `Quot.sound`. It imports OAI's actual profile definitions; no replacement
axioms or assumed analytic bounds are introduced.

The next useful target is the arithmetic mixed Gram kernel **with the now-known
common annular profile retained**. A gain must come from its correlations or
from a proved relation across detector blocks, not from pretending that a
single annular pair folds exactly or has a uniformly vanishing profile error.
