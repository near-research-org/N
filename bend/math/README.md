# Zeta from the spin readings

Run `python3 -B python/orbits.py` at the repository root to take fresh
readings and recheck the library. For just the recorded arithmetic run
`bend bend/math/check.bend --verdict`. The Bend proofs here establish exact
finite equalities and inequalities. The analysis connecting them to ζ is
given below.

[Positive denominators](positive.bend) proves the product rule from
`3bf9ddd:nc/nt/grh/rational_slice.n` for the binary implementation.
Storing a denominator one smaller than its value ensures that it is
positive. The proof covers arbitrary bit strings, including leading
zeros, and extends to powers. The [Fourier filter](../flow/fejer.bend)
uses this for the number of positions in a box.

[Radix packing](radix.bend) takes a list of binary naturals. At base
$b>0$ it stores $x\bmod b$ in the low digit and multiplies the code
of the remaining entries by $b$. `limit` proves that $d$ entries fit
below $b^d$. Euclidean division recovers the digits even for inputs
with spare high bits. `same` proves equal codes of the same width have
identical reduced entries. The [reverse direction](radix_complete.bend)
proves that unpacking any code below $b^d$ gives exactly $d$ entries
and repacking returns the same code. In base five, packing $[8,4,0]$ gives $23$
and decoding at width three returns $[3,4,0]$. See the
[public API checks](../examples/check.bend).

[Cyclic arithmetic](cyclic.bend) reduces by measured binary division.
[Vector pairing](pairing.bend) pads shorter lists with zeros.
[Weyl products](weyl_word.bend) reduce positions and phase exponents
modulo `1 + B.value(p)`. The empty product normalizes both. Use
`run` for individual moves or `apply` with `collect` for the combined
operator. [The four-move loop](weyl_loop.bend) proves return at the
modulus and first return for unit pairing from phase zero. The
initial position must have at least as many entries as the displacement
for return to the same list width. [Character cancellation](character.bend)
counts one visit per residue for any full period of consecutive phases.
[Cyclic sums](cyclic_sum.bend) prove the corresponding result for
any natural-valued function of a residue and a fixed input. Moving
the start of a complete period leaves its sum unchanged.
[Cyclic boxes](cyclic_box.bend) lift the proof to any number of
coordinates. `exchange` sums equal readings at corresponding
positions under a displacement, including the single point at rank
zero. The energy and inner product proofs share this argument.
See the [derivation](../../research/short.md#the-phase-of-a-translation).

[Character weights](character_basis.bend) recover any additive exponent
from its values on coordinate vectors. [The weighted modulation](dual.bend)
implements it on coordinate products. [Probe replay](probe_sum.bend)
checks the individual Weyl moves against the [Fourier sum](fourier.bend).
For a reduced step vector, `ready` tests invertibility of the last
nonzero step. An [affine orbit](affine_character.bend) in that digit
then visits each power once. `field` checks all nonzero residues by
search, intended for small moduli. See [signed recovery](../volume/fourier_sum.bend).

[Unit support](unit_support.bend) finds a zero digit in any nonunit
of a product of checked residue fields. [Ramified signals](ramified.bend)
expand one difference per place and prove cancellation at that digit.
For a unit last entry, [last_axis](last_axis.bend) builds the prescribed
last row and column and proves both inverse laws. [split_lift](split_lift.bend)
applies the construction at all places. See [the transfer argument](../../research/short.md#why-only-units-contribute).

[Repeated reduction](reduce_again.bend) proves that reducing an integer
modulo $p$ and then modulo a divisor $s$ gives its residue modulo $s$.
It applies entrywise to matrices. [Place digits](place_digits.bend)
handles independent residue labels. Each position contains a pair
of labels of sizes $a$ and $b$, stored as $u+av$. With $f$ positions
the code lies below $(ab)^f$. `recover_all` proves recovery of every
position in every cell of a fixed-width matrix, including when several
places use the same field. See the [worked case](../volume/place_sample.bend).

[Finite sums](sums.bend) adds pointwise comparisons over a list of
records. Its `split` proof separates the total of a sum into the two
column totals. The `transfer` and `attach` lemmas carry signed bounds
using pairs of natural numbers. [The height comparison](../rh/places.bend)
uses all three with local determinant and index readings.

## Local orders

[The factor counter](local.bend) implements the multiplicities in
`3bf9ddd:nc/nt/grh/short_forms.n` by repeated division. Supply the
modulus as its value minus two. For each positive binary input,
[the proof](multiplicity.bend) gives one exact division per counted
factor followed by a remainder strictly between zero and the modulus.
Each exact division removes at least one significant bit, so the bit
width suffices even when the input has leading zeros. Zero has no
finite order. The raw counter returns zero for it and the determinant
application tests for zero separately.

[Modular units](units.bend) carries an inverse and the quotient in
the equation `d*u = 1 + k*p`. It proves closure under multiplication
and excludes divisibility by the modulus. The order proof uses the
same [binary long division](../primes/euclid.bend) as the prime scan.
These arithmetic statements hold for every modulus at least two.
The interpretation as a prime valuation uses a prime modulus.

## Factorizations and the rational product formula

[Cofactor uniqueness](cofactor.bend) proves that if a positive
integer is a power of the modulus times an invertible cofactor,
the division counter returns the specified exponent. An attempted
early stop would give a nonzero remainder at an exact multiple.
Another division after the last power would divide the cofactor.

[The profile proof](profile.bend) runs that argument at every
site. A complete profile reconstructs the integer by multiplication
and gives a modular inverse after removing each listed power.
`exact` checks the whole vector of exponents against the measured
counter, so even two profiles with the same weighted sum must agree
coordinate by coordinate for the same input and sites. `outside`
gives order zero at any modulus where all contributing bases are
invertible. `formula` proves signed cancellation for a nonzero
fraction with complete profiles on both sides. The
[checks](check.bend) include 54/12, an omitted factor and a repeated
base. [The height proof](../rh/height.bend) uses the same equality
before summing signed local bounds.

## Fixed-point logarithms for the prime scan

For positive integer $n$ pass the bits of $n-1$ to `log(places,pred)`
in [log.bend](log.bend). The output represents a lower approximation in
units of $1/S$, with $S=2^{\rm places}$. The [range proof](range.bend)
checks $2^e\le n<2^{e+1}$ using the significant bits of $n$. Thus
$a=n-2^e$, $b=n+2^e$ satisfy $0\le 3a\le b$.

[The logarithm certificate](log_proof.bend) checks both evaluations,
one at $1/3$ for $\log 2$ and the other at $a/b$. Starting with zero
at order $1+\lfloor{\rm places}/3\rfloor$, each step returning from
order $j+1$ to $j$ gives exactly
$$
 h_j=\lfloor S/(2j+1)\rfloor+\lfloor a^2 h_{j+1}/b^2\rfloor .
$$
It checks the last floor $\lfloor 2a h_0/b\rfloor$ and multiplication
of the first reading by $e$ before addition. The certificate uses the
two [integer inequalities](floor.bend) defining a floor. The [real
error estimate](../../research/transform.md#integer-arithmetic-and-error)
of $4(e+1)/S$ follows by geometric summation in prose.

## Logarithms for the product formula

[`word_log.bend`](word_log.bend) takes a precision index and the
predecessor bits of a positive integer. Use `read` for an integer
and `ratio` for two such words. It multiplies the measured logarithm
of two by the leading bit position of the $(i+1)$st power and divides
by $(i+1)2^i$. The [Cauchy proof](log_cauchy.bend) gives an explicit
threshold for every requested accuracy. [The product theorem](product_log.bend)
handles arbitrary finite lists with multiplicities and
[the signed version](log_formula.bend) uses the observed orders of a
fraction. See the [full argument](../../research/logarithms.md) for
the bounds, the connection to the archived series and the use of
these readings in a height certificate.

## A test that distinguishes the old example from ζ

`4f7cf9d:riemann/rh/ZetaSystem.lean:309–348` makes its example's only
zero the point with real coordinate 1/2 and imaginary coordinate zero.
In this library the result at that point is

$$
-1.46036 < \zeta(1/2) < -1.46035 .
$$

The calculation uses the **real** argument 1/2. A zero elsewhere on the
vertical line through it would be completely consistent with this result.

For $0<s=p/q<1$ set $a_i=i^{-s}$, $\Delta a_i=a_i-a_{i+1}$ and
$\eta(s)=(1-2^{1-s})\zeta(s)$. The alternating series for η follows by
separating even terms for $\Re s>1$ and analytic continuation to $\Re s>0$
(pair consecutive terms for locally uniform convergence). Under the
probability measure $t^{s-1}e^{-t}dt/\Gamma(s)$ on positive $t$,
$a_i$ is the mean of $z^{i-1}$ for $z=e^{-t}$. Thus η is the mean of
$1/(1+z)$ by dominated convergence of the alternating geometric sums.
Expanding instead in $(1-z)/2$ gives

$$
0\le\eta(s)-\sum_{j=0}^{N-1}2^{-j-1}\Delta^j a_1\le 2^{-N}.
$$

Indeed the remainder before integration is $((1-z)/2)^N/(1+z)$.
This also gives $\eta(s)>0$ and hence $\zeta(s)<0$ throughout the real open strip.

[`eta.bend`](eta.bend) computes the coefficients of the finite expression
after multiplying by $2^N$. Its polynomial starts at zero and advances by
$W_{N+1}=2^N+(1-z)W_N$. Coefficients alternate, so the recurrence on
their magnitudes needs only addition. Their absolute sum is
$W_N(-1)=N2^{N-1}$.

With $D=2^{\rm places}$, [`dyadic.bend`](dyadic.bend) builds binary prefixes
and checks $i^p v_i^q\le D^q<i^p(v_i+1)^q$ for each one. The exact sum on
the rounded inputs is stored as two nonnegative words with difference $S$.
Consequently, with $A=N2^{N-1}$,

$$
S-A\le 2^N D\,\eta(s)\le S+A+D,\qquad
0<2v_2-D\le D(2^{1-s}-1)<2(v_2+1)-D .
$$

The positivity check on the left of the second chain is mandatory for a
successful certificate. Two strict cross products give bounds on
$-\zeta(s)=\eta(s)/(2^{1-s}-1)$. If the lower numerator underflows, the
strict lower test cannot pass. `center` uses 22 rows and 26 fractional bits.
A failed comparison can also mean insufficient precision.

## The Hasse construction from Git history

[`rational.bend`](rational.bend) represents $(p-n)/(1+d)$ on three binary
words. Swapping the first two reverses sign. Multiplication of denominators
uses predecessor $d+(1+d)e$ for inputs $d,e$. Equality compares the two
accumulators of a difference in both directions. These are the operations in
`3bf9ddd:nc/nt/grh/rational_slice.n`, using the observed binary gates.

[`comparison.bend`](comparison.bend) checks these predicates on arbitrary
binary inputs, including leading zeros and non-reduced fractions.
`zero_ok` proves that the basis selector's zero test compares the two
numerator values for equality. For $(p-n)/D$ and $(q-m)/E$, `le_ok`
reduces the order test to $mD+pE\le qD+nE$ on naturals. Both denominators
are successors, so this comparison preserves the order.

For integer $d\ge0$, [`hasse.bend`](hasse.bend) takes the differences
of the samples $1^d,2^d,\ldots,(d+1)^d$ and sums the first entry of each
row divided by its one-based row number. Each difference lowers the degree,
so every later row vanishes. The result is $(s-1)\zeta(s)$ at $s=1-d$,
including the limiting residue at 1. See the [series argument](../../research/series.md).
The checks cover the residue and the values at 0, −1, −2, −3, −4. The
negative even zeros are excluded by the statement of RH.

## Normalizing a returned value

[`reduce.bend`](reduce.bend) cancels the two signed numerator rails
and reduces the remaining magnitude with Euclid's algorithm using
[binary division](../primes/README.md). After a remainder $r<d$, either
$r\le d/2$ or $d\bmod r=d-r<d/2$. Twice the bit width of the positive
denominator therefore suffices. Zero is represented as $0/1$. The exact
Bend examples include a negative fraction and consecutive Fibonacci numbers.
The Euclidean argument is in prose.

## Reading a quadratic element at a prime

[`quad_order.bend`](quad_order.bend) checks finite certificates for
$a+bs$ with $s^2=-D$. Use `Ramifies` with `Twice` if $D$ has order
one. Use `Root` with `Split` for a simple root of known positive
precision. The latter checks a strict error bound before accepting
the measured order. Both take signed rational coordinates and use
binary division. The caller supplies a prime modulus and pairs the
root or ramification evidence with the matching coordinate tests.
See the [argument and example](../../research/heights.md#two-images-above-one-prime).

[`polynomial_place.bend`](polynomial_place.bend) extends simple-root
evaluation to any monic polynomial in the power basis. `lift` starts
at precision one and tries the next residue digit at each step.
`check` validates the residual and derivative independently of the
search. This search is intended for small primes. See
[the field lattice calculation](../../research/lattice.md#changes-in-a-power-basis).

## Building a rational with prescribed orders

[`signed_floor.bend`](signed_floor.bend) uses binary division to compute
the floor of $(a-b)/d$ for $d=1+t$. It proves both endpoints of the
defining half-open interval. The negative branch divides $b-a+t$ by $d$
and negates the quotient, so exact multiples stay exact.

[`scale_product.bend`](scale_product.bend) takes two lists of exponents
on the same support and builds the corresponding rational. Give
[`copowers.bend`](copowers.bend) a modular inverse in both directions for
each pair of bases. It derives all the cofactor inverses, even when
exponents are zero. `orders` proves the two lists returned by binary
division equal the inputs. The bases may be pairwise coprime composites.
For prime orders, use prime bases. `outside` takes inverses of the active
bases modulo the external base. [The checks](check.bend) recover both
lists for $54/12$, verify $9/2$ as its value and test order zero at 5.

[`log_order.bend`](log_order.bend) proves monotonicity for the
measured logarithm at every precision. For positive factors,
`bottom` bounds the reading of their product below by the sum
of the readings. The upper bound needs one extra binary digit.
The [branch calculation](../rh/chain_height.bend) uses both bounds
to compare a squared factor with a rational allowance. The
[orbit estimate](../rh/orbit_height.bend) uses this to price the
group and class sizes together.
