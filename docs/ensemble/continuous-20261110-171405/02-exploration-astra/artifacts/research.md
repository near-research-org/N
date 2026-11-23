# Continuous divisor feedback: a positive interaction kernel and its missing susceptibility bound

Status: **unaudited research; no RH proof and no accepted-theory change.** The main construction is a continuous, reciprocal feedback system whose unique equilibrium is the actual FTN spin vector. Its interaction matrix is positive definite, its energy decreases, and its entries count simultaneous arithmetic homecomings. This supplies an explicit state-changing model for part of the user's continuous-interaction hypothesis. It does **not** derive feedback in the accepted `Isomorphism.next`, or identify finite-time states with FTN ticks.

There are two useful mathematical outcomes. First, a reciprocal coupling is supplied by a least-common-multiple Gram matrix, whose positive definiteness avoids the negative minors of the earlier product-cutoff matrix. Second, a related causal relaxation has a provably excessive absolute impulse response, despite having only stable eigenvalues. The remaining RH target in the reciprocal model is a precisely identified susceptibility, not stability or positivity alone.

## 1. Sources and scope

The read-only checkout is `repo/`, commit `59037662eef8fb2d9a431477f7f6d5f20dbcc766`; its Git status was clean before the work. I read the working-directory instructions, the supplied FTN/RH/audit and earlier-wave texts, `repo/math/GRH/Statements.lean`, the earlier astra remainder-approximation note, and the relevant portion of `repo/physics/ToE/src/THEORY.md`. The latter describes projection-dependent interactions and identifies open physical bridges; none of its empirical or derivational claims is used as a mathematical premise here.

The source assumptions are FTN's positive-tick identification `spin(n)=mu(n)` and exact ordinary-prime births. The local benchmark asks for every epsilon>0 a constant bounding `|M(N)|` by `N^(1/2+epsilon)` at every N, and states a bridge from this bound to ordinary RH. I did not compile Lean or independently audit that analytic bridge. All new results below are finite linear algebra, elementary bounds, or explicitly labelled research targets. No zeta continuation or assertion about zeta zeros is needed for their derivations.

No network, external models, child agents, installed packages, background jobs, or literature search were used. There is no novelty claim. Scripts and outputs are outside `repo/`. The words *energy*, *angle*, and *susceptibility* below have explicit mathematical definitions. I use `exp` for Euler's exponential and `s` for auxiliary relaxation time; the user's ambiguous spoken E is not assigned a meaning. In particular, `s` is neither the tick n nor automatically FTN's log clock.

## 2. Arithmetic input and a causal continuous interaction

Fix N>=1 and index vectors by 1,...,N. Define

\[
 Z_{nd}=[d\mid n],\qquad H=Z-I,\qquad e=(1,0,\ldots,0)^T.
\]

Z is lower triangular with diagonal 1. Every nonzero entry in H goes from a proper divisor to a multiple at least twice as large, so

\[
 H^{K+1}=0,\qquad K=\lfloor\log_2N\rfloor.
\]

FTN's local rule gives the elementary identity

\[
 \sum_{d\mid n}\mu(d)=[n=1]. \tag{1}
\]

For n>1, the squarefree divisors correspond to subsets of its distinct primes; summing their signs gives a product of factors 1-1. Thus (1) uses the actual +/-/zero rule, not a hypothesis about cancellation over intervals. It follows that

\[
 Z\boldsymbol\mu=e,\qquad
 (Z^{-1})_{nd}=[d\mid n]\mu(n/d). \tag{2}
\]

Consider the continuous system

\[
 x'(s)=e-Zx(s),\qquad x(0)=0. \tag{3}
\]

In coordinates, `x_n'=[n=1]-x_n-sum_{d|n,d<n} x_d`. Changing a divisor state changes its multiples' derivatives. This is actual coupling of changing states, rather than expressing a fixed discrete sum in continuous notation. It is directed, not reciprocal. Because Z has only the eigenvalue 1,

\[
 x(s)=\int_0^s e^{-uZ}e\,du\longrightarrow Z^{-1}e=\boldsymbol\mu.
\]

The arithmetic bridge is therefore exact **at equilibrium**. At finite time the coordinates are generally not in {+1,-1,0}. For distinct primes p,q,

\[
 \begin{aligned}
 x_1(s)&=1-e^{-s},\\
 x_p(s)&=-1+(1+s)e^{-s},\\
 x_{p^2}(s)&=-\tfrac12s^2e^{-s},\\
 x_{pq}(s)&=1-(1+s+s^2)e^{-s}.
 \end{aligned} \tag{4}
\]

Thus the eventual zero at a prime square can be a nonzero transient, and the eventual positive state at pq starts negative before reversing. No orthogonality explanation for squareful zeros has been inferred from this.

The system is compatible under truncation: the first N coordinates do not depend on larger coordinates. However, its ordinary divisibility couplings are supplied from arithmetic; a derivation from interacting FTN prime-clock trajectories is still absent.

## 3. Stable eigenvalues do not give a useful force estimate

### 3.1 Explicit transient amplification

For a perturbation y satisfying y'=-Zy, the Euclidean energy derivative is `-2 y^T Z y`. Let r be the number of primes <=N, put y_1=1, y_p=-1/sqrt(r) at each prime, and put all other coordinates zero. Then

\[
 \|y\|_2^2=2,\qquad y^TZy=2-\sqrt r.
\]

For r>4 the energy initially increases. This does not contradict the eigenvalues: Z is not symmetric. More explicitly, the coordinates of `e^{-sZ}e` at 1 and each prime are `e^{-s}` and `-s e^{-s}`, respectively. Hence

\[
 \|e^{-Z}e\|_2\ge e^{-1}\sqrt{1+r}. \tag{5}
\]

There is no dimension-independent Euclidean contraction bound. This is a rigorous obstruction for this auxiliary relaxation, not a failure of FTN.

### 3.2 Exact impulse response and factorization chains

Let `a_k(n)` count ordered factorizations of n into k factors >=2, with `a_0(n)=[n=1]`, and let `A_k(N)=sum_{n<=N}a_k(n)`. These are the entries of `H^k e` and their sums. Define the scalar impulse response and step response by

\[
 h_N(s)=\mathbf1^Te^{-sZ}e
       =e^{-s}\sum_{k=0}^K\frac{(-s)^k}{k!}A_k(N),
 \qquad F_N(s)=\mathbf1^Tx(s)=\int_0^s h_N(u)\,du. \tag{6}
\]

Termwise integration is finite and `integral_0^infinity e^{-s}s^k/k! ds=1`, so

\[
 M(N)=\int_0^\infty h_N(s)\,ds
     =\sum_{k=0}^K(-1)^k A_k(N). \tag{7}
\]

The continuous interaction reorganizes the cancellation into competing lengths of ordered multiplication chains. It does not remove that cancellation.

### 3.3 A proved obstruction to absolute-time estimates

**Paper proposition.** For every N>=256,

\[
 \int_0^\infty |h_N(s)|\,ds
 \ge \frac{3N}{512e(\log N)^2}. \tag{8}
\]

**Proof.** Put L=log N. For k>=1, after fixing the first k-1 factors, there are at most N divided by their product choices for the last factor. Dropping the product restriction then gives

\[
 A_k(N)\le N\left(\sum_{m=2}^N\frac1m\right)^{k-1}\le NL^{k-1}.
\]

Also A_0=1 and A_1=N-1. If `0<=sL<=1/4`, the part of the polynomial in (6) from k>=2 has absolute value at most

\[
 Ns\sum_{k=2}^\infty\frac{(sL)^{k-1}}{k!}
 \le Ns\frac{sL}{2(1-sL)}\le Ns/4.
\]

On the band `1/(8L)<=s<=1/(4L)`, N>=256 ensures s<=1 and Ns>=4. Therefore the polynomial is at most

\[
 1-(N-1)s+Ns/4=1+s-3Ns/4\le-Ns/4.
\]

It follows that `h_N(s)<=-Ns/(4e)` throughout this band. Integrating the lower bound for its absolute value gives exactly (8). For the endpoint inequalities, N/log N increases for N>e and log 256<8, so `N/(8log N)>4` at and above 256. QED.

Consequently, an estimate `integral |h_N| <= C_epsilon N^(1/2+epsilon)` is false for every fixed epsilon in (0,1/2). Even if RH holds, this particular continuous realization has too much unsigned temporal response. A proof must retain cancellation between times, or use a different realization. This conclusion is independent of prime-counting asymptotics and of numerical experiments.

## 4. Reciprocal repair: a genuine positive arithmetic interaction kernel

The directed matrix Z can be replaced by the gradient of the arithmetic residual energy

\[
 \mathcal E_N(x)=\tfrac12\|Zx-e\|_2^2,
 \qquad x'=-\nabla\mathcal E_N(x)=e-C_Nx,
 \qquad C_N=Z^TZ. \tag{9}
\]

Here `Z^T e=e`. Directly counting common multiples gives

\[
 (C_N)_{ij}=\sum_{n\le N}[i\mid n][j\mid n]
          =\left\lfloor\frac N{\operatorname{lcm}(i,j)}\right\rfloor. \tag{10}
\]

C_N is symmetric positive definite because Z is invertible. Along the continuous flow,

\[
 \frac{d}{ds}\mathcal E_N(x(s))=-\|\nabla\mathcal E_N(x(s))\|_2^2\le0.
\]

Its unique equilibrium is `C_N^{-1}e=mu`, by (2). This supplies reciprocal coupling, an explicit decreasing energy, and the correct equilibrium without assuming RH.

For a precise projection interpretation, define the homecoming vectors

\[
 v_d=([d\mid1],\ldots,[d\mid N])\in\mathbb R^N.
\]

Then `C_ij=<v_i,v_j>`, and the angle between these nonzero vectors satisfies

\[
 \cos\theta_{ij}=\frac{\lfloor N/\operatorname{lcm}(i,j)\rfloor}
 {\sqrt{\lfloor N/i\rfloor\lfloor N/j\rfloor}}.
\]

The vectors are orthogonal exactly when lcm(i,j)>N. In the equation for x_i, the term `-C_ij x_j` pushes in opposite directions depending on the current sign of x_j and is absent when the channels are orthogonal. This is a concrete version of signed projections changing states. It is not a spatial attraction law: the coordinates are arithmetic amplitudes, and the coupling is chosen by (9). Composite d label auxiliary divisor channels, not newly asserted FTN prime births.

This differs substantively from the earlier angle-average positivity attempt. There the product-cutoff matrix `floor(N/(ij))` has negative minors. Here the lcm kernel is an exact Gram matrix and remains positive definite while its inverse first column retains all Möbius signs. Positivity is achieved without deleting all off-diagonal entries. The price is that the observable of interest is an inverse response, rather than the original quadratic tally.

Unlike (3), this reciprocal flow is not compatible under truncation: changing N changes its couplings and intermediate trajectories. Its equilibria do agree on shared coordinates. Neither flow supplies an exact finite-relaxation-time update matching `Isomorphism.next`.

## 5. The susceptibility identity: the exact remaining RH target

Let `q=Z^{-T}mathbf1`. Equation (2) gives

\[
 q_d=M(\lfloor N/d\rfloor).
\]

Define the susceptibility to a uniform forcing by

\[
 \mathcal S_N:=\mathbf1^TC_N^{-1}\mathbf1
       =\|q\|_2^2
       =\sum_{d=1}^N M(\lfloor N/d\rfloor)^2. \tag{11}
\]

This terminology is literal: adding a constant field `eta*mathbf1` to the drive in (9) changes the equilibrium total `sum x_i` at rate S_N with respect to eta. The equilibrium under the original drive has total M(N). Also

\[
 e^TC_N^{-1}e=1,\qquad
 \mathbf1^TC_N^{-1}e=M(N),\qquad
 M(N)^2\le\mathcal S_N. \tag{12}
\]

The last inequality follows from Cauchy--Schwarz in the C_N^{-1} inner product. Its exact remainder is

\[
 \mathcal S_N-M(N)^2=\sum_{d=2}^N M(\lfloor N/d\rfloor)^2.
\]

So positivity by itself has not furnished a noncircular bound for the cross response.

**Paper equivalence.** The all-scale FTN `SpinBound` is equivalent to

\[
 \forall\epsilon>0\ \exists B_\epsilon<\infty\ \forall N\ge1:
 \quad \mathcal S_N\le B_\epsilon N^{1+2\epsilon}. \tag{13}
\]

One implication follows immediately from the d=1 term of (11). Conversely, if `|M(k)|<=A_epsilon k^(1/2+epsilon)` for every k, then

\[
 \mathcal S_N\le A_\epsilon^2N^{1+2\epsilon}
 \sum_{d=1}^\infty d^{-1-2\epsilon}
 \le A_\epsilon^2(1+(2\epsilon)^{-1})N^{1+2\epsilon}.
\]

This is an exact reformulation of the missing benchmark bound, not a proof of (13). It offers a positive scalar target for a genuine interaction dynamics. Its apparent simplicity must not hide that the explicit inverse already contains M(N).

There is also a continuous response formulation. Put

\[
 g_N(s)=\mathbf1^Te^{-sC_N}e.
\]

Since C_N is positive definite, integration of its exponential yields C_N^{-1}. Cauchy--Schwarz first in the positive `e^{-sC_N}` inner product and then in s gives

\[
 |M(N)|\le\int_0^\infty|g_N(s)|\,ds
 \le\sqrt{\left(\int_0^\infty\mathbf1^Te^{-sC_N}\mathbf1\,ds\right)
             \left(\int_0^\infty e^Te^{-sC_N}e\,ds\right)}
 =\sqrt{\mathcal S_N}. \tag{14}
\]

Thus the reciprocal absolute-response bound at every exponent is also equivalent to SpinBound. Unlike the causal response (8), it is not ruled out by the chain-count lower bound. This is a concrete reason to prefer the reciprocal repair for further work. The cancellation needed for RH has moved into the uniform-channel susceptibility, while the driving channel's integrated self-response is exactly 1.

### No uniform spectral-gap shortcut

Let `Q_sf(N)=sum_{n<=N}mu(n)^2`. Since `mu^T C_N mu=1`, the Rayleigh quotient gives

\[
 \lambda_{\min}(C_N)\le1/Q_{sf}(N)\le4/N. \tag{15}
\]

For the elementary last bound, every nonsquarefree n is divisible by m^2 for some m>=2, and
`sum_{m>=2}m^{-2}<=1/4+integral_2^infinity t^{-2}dt=3/4`. The union bound gives `Q_sf(N)>=N/4`.

Therefore the smallest relaxation rate tends to zero at least along this upper bound; one cannot assume a fixed positive gap independent of N. This concerns the slowest possible perturbation, not a proved settling-time lower bound for the particular initial condition x(0)=0. A useful estimate must track how the forcing and the total-output vector couple to slow modes.

An explicit inverse formula, also useful for independent checks, is

\[
 (C_N^{-1})_{ij}=\sum_{d\mid\gcd(i,j)}\mu(i/d)\mu(j/d). \tag{16}
\]

It follows by multiplying `Z^{-1}Z^{-T}`. In particular the inverse's diagonal is `2^{omega(i)}`; positive definiteness does not imply nonnegative inverse entries.

## 6. Calculations actually run

`experiment.py` uses only Python's standard library; run from this directory:

```sh
python3 -B experiment.py > results.json
```

There is no randomness or seed. Ordered-factorization coefficients and inverse identities use exact integers. Scalar exponentials and antiderivatives use 60-digit Decimal arithmetic; they are high-precision evaluations, not interval certificates. The reciprocal simulation uses binary64 explicit Euler with step `1/max_i sum_j C_ij`; since C is symmetric positive definite, every eigenvalue is at most that maximum row sum, so this step lies in the quadratic-energy descent range.

Actually checked:

- The alternating ordered-factorization formula equals independently sieved mu(n) for all 1<=n<=32768: 32,768 exact checks.
- The coefficient recurrence was independently checked by direct divisor enumeration at n<=256 and k<=8: 2,048 exact checks.
- `Z^T q=mathbf1` at N=128,1024,8192,32768: 42,112 exact coordinate checks.
- At N=24, all 576 entries of `C*C_inverse=I`, the equilibrium equation, and the susceptibility identity were checked exactly.
- At N=24, 4,096 Euler steps were checked for nonincreasing residual energy, with trajectory samples in `results.json`.

The causal negative band is the band in the proof of (8). Its integral was computed using the finite antiderivative from (6), not numerical quadrature:

| N | M(N) | Negative band integral | Integral times (log N)^2/N | S_N/N |
|---:|---:|---:|---:|---:|
| 128 | -2 | 0.089350 | 0.016434 | 1.367188 |
| 1024 | -4 | 0.433765 | 0.020352 | 1.448242 |
| 8192 | 22 | 2.125694 | 0.021069 | 1.632935 |
| 32768 | 26 | 6.417394 | 0.021171 | 1.596100 |

The proved constant in (8) is `3/(512e)`, approximately 0.002156, and its stated range starts at N=256; the N=128 row is an additional finite observation. The apparent stabilization of the scaled integral or S_N/N is not asserted as an asymptotic theorem.

At N=32768 the causal step response is about 407.849 at s=1, 18.194 at s=4, 15.415 at s=16, and 26 to displayed precision at s=64. Its equilibrium is exactly M(N)=26. At N=128 the prime-star test has r=31, `y^T Z y=2-sqrt(31)<0`, and the lower bound in (5) is about 2.081. The examples distinguish eventual stability, transient response, and cancellation in the output.

The reciprocal experiment has N=24, exact target M(24)=-2, and step size 1/84. Its energy starts at 0.5 and decreases; saved samples include both energy and coordinate error, so a small energy is not silently equated with an exact equilibrium. These finite tests do not establish a rate as N grows or (13).

Both the scalar and reciprocal calculations run in the same bounded script. The final timing and observed peak RSS are recorded in `results.json`; the run is well below one second and 30 MB on this host. A 55-second wall alarm and 50-second CPU limit are installed. Memory is observed rather than enforced by an address-space limit; the largest coefficient arrays have 32769 entries each and only 16 rows. No package was missing or installed. No Lean or repository build was run.

## 7. Exact missing steps and proposed work, not run

1. **A susceptibility bound from the arithmetic kernel.** Prove (13) directly from `floor(N/lcm(i,j))`, or prove the equivalent reciprocal absolute-response bound in (14). Replacing the inverse by (16) and assuming estimates on its signed sums would be circular. This is the central open step.
2. **An arithmetic bound for coupling to slow modes.** The positive energy and exact unit driving-channel response already hold, but do not bound the uniform output channel. A possible discriminator is to measure, for small N, the spectral weights of e and `mathbf1` near the small eigenvalues and compare their signed cross weights. No eigenvalue computation or large matrix sweep was run. A universal lower spectral gap is ruled out by (15).
3. **Compression without losing positivity.** The scalar identity (11) groups by the approximately 2 sqrt(N) distinct values of floor(N/d). Compressing the full reciprocal dynamics to comparable size while preserving its Gram structure and the two observed channels might expose a useful multiscale relation. Merely counting that many states does not bound the inverse response. No such compressed dynamics has been constructed.
4. **A finite-time FTN bridge.** These are two auxiliary continuous realizations with the right equilibrium. They neither change the accepted clock trajectories nor show that one finite physical tick performs their relaxation. A proposed new interaction rule would need a precise projection/readout and an exact theorem matching the accepted spins, as well as a proof of the force bound. No such rule is proposed for adoption.
5. **Audit targets.** Equations (2), (10)--(12), (16), and the chain-count bound (8) are finite algebra or elementary estimates suitable for isolated formalization. No formalization was attempted. A literature/source check would be needed before any novelty or priority claim.

The retained partial idea is the lcm Gram interaction: genuine reciprocal state changes, decreasing energy, orthogonal arithmetic channels, and exact signed equilibrium coexist. The causal comparison shows why this is more than replacing a sum by an integral: two realizations of the same arithmetic inverse have materially different absolute-response barriers. The remaining susceptibility estimate is equivalent to the known missing FTN bound, and has not been proved. None of the obstacles here establishes a defect in the +/-/zero inference rule.
