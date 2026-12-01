# Quaternion neighbors and a GL(2) prime ledger

## Which eigenvalues occur?

At the prime 5, take the six integral Hamilton quaternions
\(1\pm2i,1\pm2j,1\pm2ij\). Each has reduced norm 5. Reduction in
\(M_2(\mathbf F_5)\) assigns each one its kernel line. The six kernels
exhaust the six lines of \(\mathbf P^1(\mathbf F_5)\), each once.
At the auxiliary level 3 these quaternions permute the four lines of
\(\mathbf P^1(\mathbf F_3)\). Lean computes their adjacency matrix.

| Source line | 0 | 1 | 2 | ∞ |
|---|---:|---:|---:|---:|
| 0 | 0 | 2 | 2 | 2 |
| 1 | 2 | 0 | 2 | 2 |
| 2 | 2 | 2 | 0 | 2 |
| ∞ | 2 | 2 | 2 | 0 |

Thus \(T_5 f(v)=2\sum_w f(w)-2f(v)\). The constant line has eigenvalue
6. The three-dimensional zero-sum space has eigenvalue −2. In particular
its tempered bound \((-2)^2\le 4\cdot5\) is an explicit computation.
Self-adjointness uses the kernel's inner product. Over complex scalars
every nonzero eigenvector still has eigenvalue 6 or −2.
See `five_split_bijection`, `five_multiplicity`, `five_action`,
`five_selfAdjoint`, `five_spectrum`, and `five_complex_eigenvalue`.

## All local neighbor ideals at an odd prime

For every odd prime \(p\), `split_at_odd_prime` constructs an explicit
splitting of the Hamilton algebra over \(\mathbf F_p\) by solving
\(u^2+v^2=-1\). The inverse coordinate maps preserve multiplication and
identify the reduced norm with the two-by-two determinant.

Every nonzero singular matrix kills exactly one line. Its left multiples
are precisely the matrices that kill that line. Moreover every nonzero
proper left ideal of the residue quaternion algebra is obtained this way,
with a unique line. The free column and the value on a generator give
coordinates on the evaluation fibres. Each ideal therefore has \(p^2\)
elements and its quotient also has \(p^2\) elements. The finite slopes
and the vertical line give exactly \(p+1\) distinct ideals.
[SplitBrandt.lean](SplitBrandt.lean) proves these statements in
`line_fibre_coordinates`, `singular_unique_line`, `generate_kernel_ideal`
and `classify_quaternion_left_ideal`. The reduction of any integral
quaternion of norm \(p\), or of doubled Hurwitz coordinates of norm
\(4p\), is nonzero and singular. Consequently `prime_multiplier_line`
assigns each such multiplier its unique neighbor ideal.

For each line, take the integral preimage of its left ideal in the Hurwitz
order, written on the basis 1, i, j, (1+i+j+ij)/2. The kernel's
norm-Euclidean division shows that an element of smallest positive norm
generates the whole preimage. Its norm is divisible by p. The ideal
contains p, so the generator's norm divides p². A norm of p² would force
the quotient of p by the generator to have norm one. Reduction modulo p
would then kill the generator and all its left multiples, contradicting
the nonzero residue matrices in the line ideal. The generator therefore
has norm p. Every other norm-p multiplier over that line is a norm-one
left multiple. [Hurwitz generators](BrandtGenerators.lean)

The theorem `shell_neighbor_representatives` chooses one such multiplier
per line in the finite doubled-coordinate shell. The resulting list has
exactly p+1 distinct entries, and each entry kills precisely its indexed
line. Constructing the global ideal-class transition table at a specified
automorphic level, together with its weights and spectrum, remains open.
The matrix above computes the norm-five action at auxiliary level three.
At 2 the Hamilton algebra is ramified and requires a different local
correspondence.

## The adjacency bound on the regular tree

Starting from the p+1 residue-line labels, form a rooted tree of words with no immediate reversal. A non-root vertex has one parent and p forward neighbors. On each finite ball, Lean constructs its real adjacency form by summing both directions of every edge. It proves symmetry and the bound $|\langle T f,f\rangle|\le 2\sqrt p\sum_v f(v)^2$ for every real assignment with zero boundary values outside the ball. At each edge the proof bounds the parent and child contributions using $2\sqrt p|xy|\le x^2+py^2$. Counting each charge gives the stated constant. The corresponding global bound for nonconstant eigenfunctions on a finite automorphic quotient requires an additional theorem. [Regular-tree spectrum](BrandtTree.lean)

## What a GL(2) jet theorem must supply

For a good-prime sample \(P\), `primeError` evaluates
\(E=\sum_{p\in P} a_p w_p - M\). In a weight-two application
\(a_p\) is the trace of the Hecke operator on the chosen eigensystem. The
weights must include the intended normalization, such as the logarithmic
prime weight and smoothing kernel. The caller supplies the main term \(M\).
The definition also works with normalized traces if the weights are
adjusted accordingly.

1. For one nonzero integral jet, take its positive absolute value \(J\) and prove local charges
   \(p^{c_p}\mid J\) at each distinct prime. `jet_prime_product_le`
   multiplies those prime powers and bounds the product by \(J\).
2. Build the auxiliary determinant and its period normalization at
   the selected level. For determinant quantities \(x,y\), the forward
   estimate must bound the posting on \(x/y\) by
   \(n(h-mE+L)+2\delta+db\). The reverse estimate must bound the posting
   on \(y^2/x^2\) by \(2d(2L-h)\) at the same account. Both estimates
   include nonvanishing of the quantities they measure.
3. Given those estimates and the dimension and index inequalities stated
   in `gl2_star_of_ledger`, the existing product formula and scalar comparison
   prove \(mE\le4L+4x_{99}+10\log(1+b^2)\,B\) when the scalar inputs are
   specialized to those meanings. In a budget with cost proportional to
   \(d m^2\) and capacity \(dx\), `clearinghouse` cancels positive \(d\)
   exactly. Establishing that cost model for automorphic jets remains open.

The outstanding theorem must construct the determinant, prove its divisibility
and period estimates uniformly in the Hecke data, and realize the required
trace weights and scales. The finite spectral computation alone gives
none of those uniform estimates. No GL(2) global zero-free theorem follows
from the current module.

## Cubic frontier in the companion module

`../erh/NonCMFrontier.lean` computes the six dihedral actions on three
embeddings and their two-dimensional quotient on the Eisenstein lattice.
Its local Euler relation covers the three unramified cycle types, the
two-orbit transposition-inertia case, and transitive inertia. The determinant
is taken on inertia invariants in each case. Separate Euler convergence for
the cubic zeta, rational zeta, and ray L-function on \(\Re s>1\), together
with holomorphy of the pole-cleared functions, implies their factorization
on \(\Re s>1/2\) by analytic continuation. A common labeling of the
local Euler factors, including bad primes, is required. No equality of
continued L-functions is supplied as a premise.

For \(X^3-2\), the module proves the rational-root obstruction by the
2-adic valuation and counts roots modulo 5, 7, and 31. The companion
`../erh/CubicPrimes.lean` classifies the residue polynomial at every prime.
At 2 and 3 it has a triple root. Good primes congruent to 2 modulo 3 have
one linear and one quadratic factor. Good primes congruent to 1 modulo 3
have either three linear factors or one irreducible cubic. In the power-basis
splitting algebra it exhibits the obstruction to embedding-independent
conjugation. In the Eisenstein integers write \(\omega^2+\omega+1=0\). A generator
prime to 6 has a unique global unit congruent to it modulo 3. Dividing by
that unit gives a primary associate. Reducing the primary associate in
\(\mathbf F_4^\times\) yields a character of exact order three. Its
values agree precisely on invertible residues that differ by a global
unit. At the two primes \(3+\omega,3+\bar\omega\) dividing 7 the
character values are \(\omega,\omega^2\), so the trace is −1 and the
Euler denominator is \(1+X+X^2\). These equal-norm generators also
certify that the character does not descend along the absolute norm.
[EisensteinRay.lean](../erh/EisensteinRay.lean)

At every good split Eisenstein prime, the Jacobi sum for a primitive cubic
character has norm p. Its ray label vanishes exactly when 2 is a cube modulo
p. The local cubic denominator is then (1−X)³, and otherwise it is 1−X³.
At a good inert Eisenstein prime, the rational generator has trivial ray
character and residue degree two, giving (1−X)(1−X²). At 2 and 3 the cubic
denominator is 1−X and the ray factor is omitted. These identities multiply
over each finite prime list. The complete prime-ideal classification in ℤ[∛2] gives these degrees for
the actual Dedekind factors. On Re(s)>1 the three products converge to
nonzero values. The rational and cubic products carry the factor s−1, and the rational limit agrees with the pole-cleared Phase 1 Riemann zeta.
A continuation of the ray function therefore gives the pole-cleared cubic zeta.
Its nonvanishing on Re(s)>½ follows under the non-norm CM ray case and
rational RH. [All-prime Euler comparison](../erh/CubicEuler.lean) ·
[Convergence](../erh/EulerConvergence.lean) · [Dedekind product and reduction](../erh/RationalEuler.lean)

## Dihedral vertex fields of arbitrary degree

The companion `../erh/DihedralEuler.lean` proves the corresponding
factorization for every positive polygon degree. For a rotation by \(a\)
vertices of an \(n\)-gon, let \(d=\gcd(a,n)\). The product over the
Fourier eigenvalues equals \((1-X^{n/d})^d\). The proof factors a monic
polynomial at its distinct roots of unity and proves the return time
\(n/d\) from coprimality. A reflection interchanges the modes \(j\) and
\(n-j\), with inverse off-diagonal phases. Each such pair contributes
\(1-X^2\). There is one constant line. For even \(n\) the alternating
line contributes \(1-(-1)^a X\). The fixed-vertex calculation verifies
the split into zero, one or two fixed vertices.

The global implication uses independently convergent Euler products and
holomorphy for the field, the rational zeta, and each constituent. At a
finite list of exceptional primes, local inertia polynomials must still
be identified for the chosen extension. Under that realization,
nonvanishing for the base, any alternating character, and the induced
ray characters gives nonvanishing for the vertex field. Reduction
specifically to CM ray characters requires an imaginary quadratic
resolvent. A general dihedral extension can have a real quadratic
resolvent.
