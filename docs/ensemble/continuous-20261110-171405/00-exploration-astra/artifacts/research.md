# Exploration: arithmetic remainder approximation and two alternatives

## Status and context

This is isolated research, not an RH proof or an amendment to FTN. The selected
mechanism replaces a direct force estimate with approximation by bounded
divisibility remainders. Two different mechanisms—sign matching and birth energy—
are retained below, with concrete obstacles. No conjecture has been assumed in
accepted theory. There is no complete proof claim and no `proof_claim.json`.

The supplied FTN text identifies positive-tick spin with μ and force with
M(N)=∑_{n≤N}μ(n). Its exact prime births and local +/−/zero arrows are the arithmetic
input. The supplied audit is treated as reference evidence, not independently
recompiled. The directory initially contained only AGENTS.md; no Lean project,
Statements.lean, or other historical attempts were available here. No external
source search, network access, dependency installation, or accepted-theory edit
was performed. Standard analytic facts used in the conditional implication below
are stated explicitly; they were not formalized or source-audited in this run.
There is no novelty or literature-verification claim.

## 1. Selected mechanism: bounded remainder synthesis

For integer n≥2 and 0<x≤1 set

    h_n(x) = floor(1/x)/n − floor(1/(nx)).

On I_k=(1/(k+1),1/k], ignoring endpoints of measure zero,

    h_n(x) = (k mod n)/n,       |I_k| = 1/[k(k+1)].

Indeed floor(t/n)=floor(floor(t)/n) for integer n. Thus 0≤h_n<1.
Although their individual floor terms are unbounded near zero, these differences
are bounded. This cancels the common trend before attempting any global estimate.
It differs from interpolating the local arrow's trace: the actual FTN spin stays μ.
The coefficients below are auxiliary real weights, not alternative spins.

**Research target (unproved):** construct finite combinations

    H_j = ∑_{n=2}^{N_j} a_{j,n} h_n

such that ||1−H_j||²_{L²(0,1)}→0. Mere boundedness or a small fixed error is insufficient.

### Why this target would imply ordinary RH

For Re(s)>1, absolutely convergent integration of the floor sums gives

    ∫₀¹ h_n(x)x^{s−1} dx = (1/n − n^{−s}) ζ(s)/s.             (1)

The left side is holomorphic for Re(s)>0 because h_n is bounded. Using the standard
meromorphic continuation of ζ, the right side is holomorphic there too: its pole
at s=1 is removed by 1/n−n^{−s}. The identity theorem therefore extends (1) to
Re(s)>0. This use of analytic continuation is an explicit analytic input, not a
claim that a Dirichlet series converges in this larger domain.

If ζ(ρ)=0 with σ=Re(ρ)>1/2, then ∫H_j(x)x^{ρ−1}dx=0 for every j. Consequently

    1/|ρ| = |∫₀¹ (1−H_j(x))x^{ρ−1}dx|
           ≤ ||1−H_j||₂ / sqrt(2σ−1).

Hence every such zero forces

    ||1−H_j||₂² ≥ (2σ−1)/|ρ|².                              (2)

The proposed convergence would exclude all zeros right of the critical line.
The standard functional equation's symmetry of nontrivial zeros then gives RH.
This establishes a mathematical *sufficient condition*, not that the condition
holds. No converse is needed or claimed here. Equations (1)–(2) also explain why
finitely many decreasing errors cannot settle RH: the positive obstruction from
a possible high zero can be arbitrarily small as its height increases.

This is connected to the classical fractional-part/Hilbert-space approach often
called the Nyman–Beurling approach. That connection is a research orientation,
not a checked literature citation or a claim that this reformulation is new.
The implication needed here has been written out rather than importing a named
equivalence with unstated hypotheses.

### A precise link back to FTN spins

The local arrow implies the elementary divisor identity

    ∑_{d|m} μ(d) = [m=1],

by multiplying 1+(−1)=0 over the distinct prime divisors of m>1; squareful divisors
give zero. Summing this identity gives ∑_{n≤k}μ(n)floor(k/n)=1 for k≥1.
For the natural baseline a_n=−μ(n), 2≤n≤N, put A_N=∑_{n≤N}μ(n)/n.
For every 1≤k≤N the residual is exactly

    1−∑_{n=2}^N (−μ(n)) (k mod n)/n = k A_N.                 (3)

The n=1 term contributes zero to the remainder sum but contributes 1 to A_N.
In particular,

    ∫_{1/(N+1)}¹ |1−∑_{n=2}^N (−μ(n))h_n(x)|² dx
       = A_N² ∑_{k=1}^N k/(k+1)
       = A_N² (N+1−H_{N+1}),                               (4)

where H_m is the harmonic number. Thus one cannot infer success merely by
noticing that the divisor identity is exact. Even the displayed part requires
control of N A_N²; the remaining interval near zero still has to be bounded.
The relation A_N=M(N)/N+∑_{k=1}^{N−1}M(k)/[k(k+1)] follows by summation by parts,
but does not supply the missing cancellation estimate.

An unusual useful feature: the optimized coefficients need not vanish at squares.
For N=24 the experiment assigns a_4=0.126826, although μ(4)=0. These weights may
compensate approximation errors without changing FTN's exact zero at squareful
ticks. Requiring all auxiliary weights to equal spins would discard this freedom.

### Composition is an exact identity, not a force law

Extend h_n by the same formula to x>0 (it vanishes when x>1). Direct cancellation gives

    h_ab(x) = h_a(x)/b + h_b(ax).

Thus composite remainder features can be built from prime features plus dilations.
This is a genuine composition relation with ordinary integer factors. However,
closure under these dilations is extra structure; prime features alone with
constant coefficients have not been proved sufficient. Nor does the identity
prove a decay estimate for the approximation error. It suggests testing whether
prime-factor dilation chains can organize a constructive coefficient sequence.

### Calculations actually run

Run `python3 experiment.py` from this directory. It uses only the standard library,
no randomness (seed is null), and writes `results.json`. The four truncations
N=4,8,16,24 were fit by floating-point least squares on intervals k≤10,000.
Coefficients were rounded to integers divided by 10⁶. The resulting fixed rational
coefficients were then evaluated through K=100,000 by an integer upper-bound
calculation, independently of whether the fitting solve found an actual minimum.

For r_k=1−∑a_n(k mod n)/n, choose the common integer denominator
D=10⁶ lcm(2,…,N), and write r_k=R_k/D. The script sums

    ceil(10¹⁸ R_k² / [D² k(k+1)]) / 10¹⁸

for 1≤k≤K. This is an upper bound, with upward rounding error at most K/10¹⁸.
For the entire remaining interval it uses

    ∑_{k>K} r_k²/[k(k+1)] ≤ (1+∑|a_n|)²/(K+1).             (5)

All bounds are stored as integer numerator/denominator pairs. The decimal table
is descriptive; the stored rationals define the actual upper bounds.

| Largest n | Evaluated partial energy | Tail upper bound | Full energy upper bound, approximately |
|---|---:|---:|---:|
| 4 | 0.06594935 | 0.00013213 | 0.06608148 |
| 8 | 0.02424293 | 0.00022208 | 0.02446501 |
| 16 | 0.01793456 | 0.00052007 | 0.01845463 |
| 24 | 0.01557595 | 0.00077019 | 0.01634613 |

These are finite constructions with mathematically bounded infinite tails, not
formal Lean certificates, optimality claims, or a proof of convergence. The
experiment additionally checked (3) in exact rational arithmetic for all
2≤N≤40 and 1≤k≤N: 819 successful checks. The general derivation above is separate
from those finite checks.

The final run took about 0.77 seconds and reported peak RSS 11,288,576 bytes on
this macOS host, far below 512 MB. A 50-second CPU limit was installed. The initial
attempt to install RLIMIT_AS failed with `current limit exceeds maximum limit`;
the script records that platform limitation and continues with these small,
bounded loops. Memory was observed rather than enforced by that unavailable cap.
The initial failed run stopped before any experiment; the subsequent runs completed.
An optional `py_compile` check was blocked because this host redirects bytecode
caches outside the working directory; an in-memory `ast.parse` syntax check then
passed without cache writes. The experiment itself had already executed successfully.

### Exact missing steps and proposed experiments (not run)

1. Find a coefficient rule or a provably convergent approximation process. The
   four small least-squares fits provide no asymptotic rate and no such rule.
2. Control both residual energy and coefficient growth. For the crude tail bound
   (5), K must grow faster than (1+∑|a_n|)² to force its contribution to zero.
   Larger K alone does not improve the true energy of a fixed combination.
3. Test filtered versions of −μ(n), comparing the exact baseline (4) with the
   small-x tail, and compare prime-dilation feature sets with unrestricted h_n.
   These are proposed discriminating tests, not calculations already performed.
4. If an analytic convergence argument emerges, independently audit its use of
   ζ continuation and the functional equation, then formalize the implication
   and the convergence separately. The hard missing theorem is convergence,
   not the finite Gram matrix calculation.

## 2. Different mechanism: sign transport on the squarefree graph

Vertices are squarefree integers n≤X, carrying their actual FTN sign μ(n).
Join n to pn when p is prime, p∤n, and pn≤X. Each edge joins opposite signs.
Any disjoint matching cancels its paired signs exactly, so if U vertices remain,

    |M(X)| ≤ U.

**Initial research hypothesis:** perhaps arithmetic structure supplies matchings
leaving only O_ε(X^{1/2+ε}) vertices. This restricted matching mechanism has a severe
and explicit obstruction: every prime X/2<p≤X is a leaf whose only neighbor is 1.
At most one such leaf can be matched. Thus every matching leaves at least

    #{p prime: X/2<p≤X}−1

vertices unmatched. Actual prime-leaf counts computed were 10, 73, and 560 at
X=100, 1,000, and 10,000 respectively. They force at least 9, 72, and 559 unmatched
vertices, regardless of the matching algorithm; no matching search was needed.

There is also an elementary asymptotic obstruction, using the standard fact
∑_p 1/p=∞: if these dyadic prime counts were O(X^θ) for any fixed θ<1, grouping
primes in dyadic intervals would make ∑_p1/p converge. Therefore this local-edge
matching cannot give the desired sublinear power bound for all X. This uses only
the stated classical prime-reciprocal fact, not a numerical extrapolation or PNT.

Preserve the broader idea: allow exchanges involving several prime factors,
fractional flows, or partners beyond the cutoff with a separately controlled
boundary flux. Each would require a new identity and a quantitative boundary
bound. Arbitrary pairing of opposite signs would merely restate M(X) cancellation;
it supplies no mechanism. The local matching obstruction is not a defect in FTN.

## 3. Different mechanism: a birth-energy estimate with cross-scale correlations

Let v(k)=G_S(k), D_pv(k)=v(floor(k/p)), and v(0)=0. The supplied birth identity is

    G_{S∪{p}} = (I−D_p)² v.

In any fixed real weighted finite inner-product space, write w=D_pv and z=D_p²v.
Exact expansion gives

    ||v−2w+z||²−||v||²
      = −4<v,w> + 2<v,z> + 4||w||² − 4<w,z> + ||z||².       (6)

The potentially helpful object is the *cross-scale correlation*, not just the
local coefficient 2. A Lyapunov argument would need a justified inequality among
these terms for the actual successive-prime states, perhaps with additional
cross terms in the energy and a boundary budget. No independence assumption is
available from coprimality alone: all terms sample the same deterministic tally.

The small experiment found a direct failure of pointwise squared-force
monotonicity: S={2,3}, p=5, reach k=5 has G_S(5)=0 and G_{S∪{5}}(5)=−2. Its squared
value increases from 0 to 4. This does not rule out a suitably weighted integrated
energy or a compensated Lyapunov functional. It does rule out using pointwise
contraction as an unproved shortcut. No general weighted-energy test was run.

One possible next target is an energy containing <v,D_pv> terms and a bound on
their cumulative change across births. Any such construction must finally
control the all-primes tally uniformly in reach; a contraction for a fixed
periodic finite-prime state alone is insufficient.

## Handoff

The strongest concrete output is the bounded-remainder formulation: a direct
sufficient condition for RH, exact FTN-based baseline identities, and reproducible
rational upper bounds for four small approximants. Its unresolved convergence
problem remains substantial. The other two mechanisms contribute useful negative
design constraints—prime leaves obstruct local sign matching, and pointwise
birth energy can increase—while preserving broader transport and compensated
energy ideas. Physics supplies only an energy analogy here; no physical or
economic law, observation, or prediction was inferred.
