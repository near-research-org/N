# A finite comparison whose uniform bound would imply RH

This is a conditional reduction. It uses the analytic results in the historical
replication at `6305be4:math/rh/grh/`. The references below point into that
snapshot. I inspected the statements and proofs without rebuilding Lean.
The fourth-power interpolation and chaining below are additional arguments.

## The comparison

Fix $M=18480$, $a=9239$. For every integer $k\ge13$ put $\beta=1/2+1/k$.
Call a prime $d\equiv a\pmod M$ good for $k$ if for every character modulo
$M$ the regularized L-function of its quadratic twist by $d$ has no zero
with $\Re s\ge\beta$ and $|\Im s|\le k$. Such primes exist by
`Landau.lean:3907–3911` since $a^2\equiv1\pmod M$ and $a\equiv7\pmod8$.

Use $\Lambda(p^j)=\log p$ for $j\ge1$ and zero elsewhere. With the Legendre
symbol $(r/d)$ define

$$
\lambda(r)=\mathbf1_{r\equiv1\bmod M}\Lambda(r)(1-(r/d)),\qquad
F(x)=\sum_{1\le r\le x}\lambda(r)(1/r-1/x).
$$

**Open estimate.** For each $k$ there must exist a good $d$ and an integer
$N\ge1$ such that for every integer $n\ge N$ and every integer $n<m\le2n$,

$$
D(n,m)=\frac{4\log(m/n)}{\varphi(M)}-\big[F(m^4)-F(n^4)\big]
\ \le\ n^{-2+2/k}.
$$

Only the lower bound on the increment of $F$ is needed. Each comparison
uses a finite rational linear combination of prime logarithms. Equivalently,
$n^{2k-2}\max(D,0)^k\le1$. Certified log intervals can verify a strict
inequality or expose a violation. Finite runs cannot establish the quantifiers.

## Why it suffices

Write $R(x)=F(x)-\log(x)/\varphi(M)-\kappa$ for the historical
`primeError` (`Arithmetic.lean:668–676,696`, `LFunctions.lean:779–792`).
The constant cancels in $D(n,m)=R(n^4)-R(m^4)$.

1. **Chain.** Put $p=2-2/k>1$. Double $n$ until the last step can reach
   any specified integer $m>n$ by a factor at most two. Telescoping gives
   $R(n^4)-R(m^4)\le n^{-p}/(1-2^{-p})<2n^{-p}$.
2. **Remove the far endpoint.** By `Landau.lean:3393–3398,368–372`, use
   $E(u)=E'(u)=R(e^u)$ and multiplier zero in the polar window lemma.
   For every sufficiently large $t$ some $u\in[t,t^2]$ satisfies
   $R(e^u)\le e^{-t}$. Set $m=\lfloor e^{u/4}\rfloor$. Since $\lambda\ge0$,
   $F$ is nondecreasing, so $R(m^4)\le e^{-t}+4\log(1+1/m)/\varphi(M)$.
   Letting $t$ grow with $n$ fixed gives $R(n^4)\le2n^{-p}$.
3. **Interpolate.** On $[A,B]=[(n+1)^{-4},n^{-4}]$, $F(1/v)$ is convex
   as a finite sum of nonnegative multiples of $\max(1/r-v,0)$. The other
   varying term of $R(1/v)$ is $\log(v)/\varphi(M)$. Adding
   $v^2/(2A^2\varphi(M))$ makes the whole function convex. Its chord gives

   $$
   R(1/v)\le2n^{-p}+\frac{(B-A)^2}{8A^2\varphi(M)}
   \le2n^{-p}+\frac{225}{8n^2\varphi(M)}.
   $$

   Here $B/A-1=(1+1/n)^4-1\le15/n$. Thus for some constant $C_k$ and all sufficiently large real
   $x$, $R(x)\le C_k x^{-1/2+1/(2k)}$. The extra $1/(2k)$ absorbs the constant, giving $R(x)\le x^{\beta-1}$.
4. **Exclude zeros.** For any candidate $1/2<\Re\rho<1$, choose $k$ with
   $k\ge|\Im\rho|$ and $\beta<\Re\rho$. The same good $d$ supplies both
   hypotheses of `Landau.lean:3319–3323`. This excludes a zero of every
   regularized character at level $M$, including the lifted modulus-one
   principal character. The level change in `Endgame.lean:913–917` at
   $q=1$ then excludes a zeta zero. Reflection gives the other half of
   the strip, as in the modulus-one argument of `Endgame.lean:849–865`.

## Relation to the replication

There is also a direct route to step 3. For the same good prime and
$\varepsilon=1/(16k)$, apply the argument in `Endgame.lean:767–819` only at
$x=n^4$. It needs the data of `StarBound` (lines 185–192) at these points
and its shifted inequality only for admissible $u$ between $10^6\log x$ and
$(10^6\log x)^2$. This gives $R(n^4)\le n^{-p}$ directly. That argument
does not supply the two-endpoint estimate above.

The trajectory library must still justify a uniform estimate by either
route, link the prime weights and comparisons to its trajectories, and
replicate the analytic steps used here. Even a proof for every pair of
endpoints at one fixed $k$ would cover only a bounded height and a narrower
portion of the critical strip for zeta.
