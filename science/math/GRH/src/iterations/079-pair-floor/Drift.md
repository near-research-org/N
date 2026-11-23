# The partial birth walk has a computable drift

## N1 statement

Keep only centers born before a chosen tick y, but read their arrows up to a
later tick x. Once y is at least the square scale of x, every missing center
can occur only once in a word before x. Its cofactor is a smaller word whose
class arrow is already determined. The missing births therefore change the
partial tally by an exact sum of smaller class walks.

The partial tally need not resemble the full tally. In particular, stopping
at any fixed power x^θ, with 1/2≤θ<1, leaves a negative drift of order
x/log²x. Stopping at x/2 instead leaves a positive drift of order x/log x.
These are different cutoff regimes, not evidence against the full-walk bound.

## Exact N steps

Let G_y(x) be the partial tally, M(x) the full class walk, and π(x) the number
of births by x. Write H=x/y, with 1≤H≤√x.

1. A word before x has at most one center born after y, and only at first
   depth. This is the chain order and monotonicity of composition.
2. Removing that center reverses the full class arrow. Its cofactor m≤H≤y
   has no missing center. Repeated depths in the cofactor give zero on both
   sides, so this also handles words with zero class arrow.
3. For fixed m, count the possible late centers between y and x/m. Finite
   distributivity then gives the exact identity

    G_y(x) = M(x) + 2 Σ_(m≤H) μ(m) [π(x/m)−π(x/H)].                 (1)

Real cutoffs mean their integer floors throughout. These steps use the birth,
period, depth and class-arrow laws already identified in 078.

## Analytic interpretation and proof

The following are explicit classical inputs, not new N axioms or consequences
of a physics model: the [Mertens estimate](https://dlmf.nist.gov/27.11.E12)
|M(t)|≪t exp(−c√log t), and the [prime-count estimate](https://dlmf.nist.gov/27.12.E5)
|π(t)−li(t)|≪t exp(−b√log t), for some b,c>0.

For x≥4, replacing π by li in (1) costs
O(x(1+log H) exp(−b√(log x/2))). Summation by parts cancels the endpoint:

    Σ_(m≤H) μ(m)[li(x/m)−li(x/H)]
      = x ∫_1^H M(t)/(t² log(x/t)) dt.                             (2)

Set ℓ=log x and I_j(H)=∫_1^H M(t)(log t)^j/t² dt. Every absolute
logarithmic moment of M(t)/t² is integrable by the stated Mertens estimate.
For 0≤v≤ℓ/2 the exact expansion is

    1/(ℓ−v) = 1/ℓ + v/ℓ² + v²/ℓ³ + v³/[ℓ³(ℓ−v)].

Its integrated remainder is bounded by
2ℓ⁻⁴ ∫_1^∞ |M(t)|(log t)³/t² dt. Thus, uniformly for 1≤H≤√x,

    G_(x/H)(x) = 2x[I_0(H)/ℓ + I_1(H)/ℓ² + I_2(H)/ℓ³]
                  + O(x/ℓ⁴).                                    (3)

M(x) and the prime-count error were absorbed into this remainder. In particular,
(3) is not a square-root estimate. Bounding the Taylor errors termwise against
|μ(m)| would lose the cancellation; (2) is what justifies the remainder.

From the [reciprocal-zeta series](https://dlmf.nist.gov/27.4.E5), summation by
parts gives ∫_1^∞ M(t)t^(−s−1)dt=1/[sζ(s)] for real s>1. The Mertens
estimate permits right differentiation at s=1. The
[Laurent expansion](https://dlmf.nist.gov/25.2.E4) gives

    1/[(1+h)ζ(1+h)] = h − (1+γ)h² + O(h³),
    I_0(∞)=0,     I_1(∞)=−1,     I_2(∞)=−2(1+γ).

For any fixed 1/2≤θ<1, H=x^(1−θ). The tails of these three moments are
smaller than every inverse power of log x. Consequently

    G_(x^θ)(x) = −2x/log²x − 4(1+γ)x/log³x + O_θ(x/log⁴x).          (4)

This is an unconditional consequence of the imported classical estimates.
No novelty is claimed. The constant −2 here is a drift coefficient, not a
temperature-independent value for the thermal sum in 076.

## The final births behave differently

For fixed H, the leading coefficient in (3) is instead

    I_0(H) = Σ_(m≤H) μ(m)/m − M(H)/H.

H=2 gives I_0=1/2, hence G_(x/2)(x)∼x/log x. At H=1 the exact identity
is G_x(x)=M(x). Therefore (4) is not uniform as θ approaches one.

More quantitatively, putting V=log H, the error on replacing the truncated
moments in (3) by their full values is
O(x(1+√V) exp(−c√V)/ℓ). In particular, (4)'s two displayed terms and an
O(x/ℓ⁴) remainder remain valid if exp(K(log log x)²)≤H≤√x and c√K>3.
This is a sufficient range, not a sharp transition threshold.

## The residual that still needs control

Keep E(t)=π(t)−li(t) and D(x,H)=2x∫_1^H M(t)/(t² log(x/t))dt.
Equations (1)–(2) give, exactly,

    M(x) = G_(x/H)(x) − D(x,H)
           − 2 Σ_(m≤H) μ(m)[E(x/m)−E(x/H)].                       (5)

Any experiment subtracting the smooth drift must retain the last prime-count
term. The cancellation needed is between these terms together. Subtracting
any fixed number of inverse-logarithm terms leaves an error scale much larger
than x^(1/2+ε) for small ε. Thus the drift explains partial-center records but
does not supply the missing RH estimate.

## Status

The exact identities and the remainder argument are N/prose derivations with
the analytic imports stated above. Two independent audits agree on the signs,
endpoint cancellation and uniform remainder. They are not Lean certificates.
The separate PairFloor.lean certificate does not verify this document.
No improved power bound for the full walk, or proof of RH, is claimed.
