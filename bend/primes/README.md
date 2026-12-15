# A finite interval in the prime comparison

Run `bend bend/primes/check.bend --verdict`. The modulus is 18480 and the
auxiliary prime is 9239. This verifies an instance of the
[fourth-power comparison](../../research/fourth-powers.md) for the entire
real range $1\le n\le38$ and $n\le m\le2n$. The code checks the integer
certificates. The continuous part of the argument follows here. The choice
9239 is **not** certified to be a zero-avoiding twist for any height.

## Arithmetic

* [Long division](division.bend) consumes bits from the high end. After a
  prefix of value $a$ has been processed, $a=qD+r$ with $0\le r<D$.
  For the next bit $b$, $2r+b<2D$ so one measured subtraction suffices.
  A successful subtraction gives the next quotient bit 1. The divisor is
  encoded internally by its predecessor. The [Euclidean proof](euclid.bend)
  establishes reconstruction and the remainder bound for every binary
  input by induction over the same steps. It covers the public
  `divmod` operation including detection of zero. [Floor bounds](../math/floor.bend)
  also give $qD\le a<(q+1)D$. Modular powers consume the exponent from
  the low end, squaring the base at each step.
* [Lucas certificates](lucas.bend) check a complete factorization of
  $p-1$, the return $g^{p-1}=1$ modulo $p$, and failure to return at
  $(p-1)/q$ for each distinct prime factor $q$. Every factor supplied
  is at most 168 and checked through divisor 12. The return implies
  invertibility. Every proper divisor of $p-1$ divides one of the shorter
  exponents, so the order is exactly $p-1$. Thus all $p-1$ nonzero residues
  are units, implying primality. The negative control is the base-two
  pseudoprime 341. The factor-size cutoff restricts accepted certificates.
* [The class calculation](class.bend) checks the general identity
  $(2v-1)^2-1=4v(v-1)$, with $v=4620q$ in the replication. It also computes
  the Legendre symbol by Euler's criterion, distinguishing 0, 1, and −1.
  The 1 case at 18481 contributes zero despite being prime.

## A bound for all intermediate points

Set $r=m/n$, $1\le r\le2$ and note $\varphi(18480)=3840$. All prime
weights are nonnegative. For $L\le n\le N$ use any list of distinct
nonsplit primes $p\equiv1\pmod{18480}$ with $p\le L^4$.
Then $\lambda(p)=2\log p$. Let $b$ be the sum of the integer parts of
their binary logarithms. Dropping every other contribution gives
$$
D(n,m)\le \frac{\log r}{960}
-\frac{2b\log 2}{N^4}(1-r^{-4}).
$$
The right side is convex in $\log r$, hence at most the larger endpoint
value. The endpoint at 1 is zero. At 2 it is
$\log 2\,(1/960-30b/(16N^4))$. Use $\log 2\le25/36$ from the
[log series](../../research/series.md) with ratio 1/3 and one term.
If the parenthesis is negative the desired upper bound is automatic.
Otherwise the test for $D\le N^{-2}$ becomes exactly
$$
25\cdot16N^4\le36\cdot16\cdot960N^2+25\cdot30\cdot960 b .
$$
This implies the required bound for every $k\ge13$ on the given interval.

[`window.bend`](window.bend) checks the ordering, cutoffs, primality,
quadratic characters and bit lengths before applying the test. The empty
list suffices through 37. It fails the test at 38. The three primes
258721, 794641 and 850081 contribute $17+19+19=55$ and extend the
certificate to 38. The argument deliberately drops primes entering the
window after its left endpoint. This loss prevents it from serving as an
asymptotic argument.
