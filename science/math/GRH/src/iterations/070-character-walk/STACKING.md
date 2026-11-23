# Twisting the square stacks

## N1 statement, before Lean

A flower is an unordered bracket placement around one center. Merge means merging centers;
its count on the agreeing line multiplies. A see-through flower has each child repeated an
even number of times, so it is the merge of a flower with itself. Direction is the parity of
the number of children. Class direction is zero for repeated children, otherwise direction.

Fix a modulus flower. Decorate each flower with a complex weight which multiplies under
merge, is zero off the modulus's invertible classes, and has magnitude at most one. This is
a declared Dirichlet-character interpretation of the placement, not a new bracket rule and
not a claim that every character is an additive wave.

The direction walk up to a flower W is exactly the stack, over see-through flowers UU before
W, of the class walk up to W/UU, weighted by the square of U's decoration. Conversely, the
class walk is the same stack of direction walks, additionally weighted by U's class direction.
The division here selects flowers V with UUV before W on the agreeing line.

## N1 argument and laws

1. The fold law (041, 046) says direction convolved with the undecorated chain leaves precisely
   the see-through flowers. Class direction is the convolution inverse of that chain.
   Thus see-through convolved with class direction is direction (`unfold_eq_liouville`).
2. The inverse square-stack law (047) says the class-direction decoration on square roots,
   convolved with direction, is class direction (`moebius_eq_unstack`).
3. Multiplicative decoration preserves every convolution: in a factorization W=UV, the
   weight of W equals the product of the weights of U and V. Distributivity pulls this common
   factor through each finite sum. In particular the weight of UU is the square of U's weight.
4. Read the two convolution identities along the agreeing line and regroup the finite
   factorization pairs by their see-through factor. These are exact finite sums, including
   W before the first flower (the empty sum). No convergence or zero-free assertion is used.

Under the declared arithmetic reading the identities are

`Lχ(N) = Σ_{1≤u≤√N} χ(u)^2 Mχ(N/u²)` and

`Mχ(N) = Σ_{1≤u≤√N} μ(u) χ(u)^2 Lχ(N/u²)`.

These are weighted direction/class walks. The raw character sum is different and is not the
walk used here. All characters, including principal and imprimitive characters, obey this
algebraic argument.

## Bound transfer argument

If either walk is bounded by C times the agreeing-line power N^(θ+ε), θ≥1/2, the finite
stack is bounded by C N^(θ+ε) times Σ u^(-2(θ+ε)). Character weights and class directions
have magnitude at most one. The last series converges because 2(θ+ε)>1. This step is an
explicit analytic interpretation of a stack-size bound; bracket placement alone does not
prove that either walk initially has the bound. The constant may depend on the character
and ε. No uniformity in modulus is asserted.

## Status

The N1 finite-stack argument is complete using the named existing fold and inverse laws.
Lean 4.34.1 accepts `CharacterStacking.lean` with no `sorry`. In namespace
`N.CharacterWalk`, the checked results are:

- `twist_mul`: character decoration preserves convolution.
- `liouvilleWalk_stacks` and `mertens_unstacks`: both exact finite identities above.
- `square_stack_bound`: any square stack with weights of magnitude at most one preserves
  a norm bound with exponent a > 1/2.
- `liouvilleWalk_bound_of_mertens` and `mertens_bound_of_liouvilleWalk`: both directions
  of the fixed-exponent bound transfer. Taking a = θ + ε preserves every ε when θ ≥ 1/2.

The printed axiom list for each exported identity and transfer is exactly
`[propext, Classical.choice, Quot.sound]`. Checking used the shared Lean gate with `-j 1
-M 4096`, the slice package paths, and the existing 047 build modules. No numerical
experiment is needed: the finite identities hold for every character and every cutoff.

No initial character walk bound, GRH, or additional geometric structure is proved by these
identities alone. The epsilon-bound equivalence is conditional on either walk satisfying
that bound; the identities do not assert cancellation that has not been proved.
