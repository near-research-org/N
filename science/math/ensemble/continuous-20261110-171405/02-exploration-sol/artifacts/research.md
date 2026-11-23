# Continuous prime-subset interaction: an exact index, protected modes, and octave lifetimes

**Status: isolated, unaudited research; no RH proof.** This proposal gives actual
continuous state evolution, an exact arithmetic reading of its collective index,
and an explicit obstruction to obtaining root cancellation from its positive
energy alone. The finite-dimensional arguments below are paper proofs, supported
by reproducible calculations. No accepted definition or theory was changed.
There is no complete proof claim and no `proof_claim.json`.

The substantive change from the earlier prime-toggle matching idea is to allow
coherent interactions through a differential and its adjoint, including exchanges
between different prime subsets. This is more than a new matching order. The
resulting heat flow has an exactly computable space of stationary modes. Their
individual lifetimes under increasing reach can also be computed exactly.

## 1. Arithmetic state space and the meaning of the readings

Fix an integer reach N >= 1. Let V_N be the real or complex Hilbert space with
orthonormal basis e_n for squarefree integers 1 <= n <= N. If
n = p_1 ... p_k with p_1 < ... < p_k, identify

\[
e_n=e_{p_1}\wedge\cdots\wedge e_{p_k},\qquad e_1=1.
\]

This is a finite exterior-algebra construction with a product budget, rather
than the full exterior algebra. Its grade is k = omega(n). Define the parity
operator Gamma by Gamma e_n = (-1)^k e_n. A positive integer with a repeated
prime is represented by zero: repeated exterior creation at that prime vanishes.
Thus the reading of an integer state is exactly

\[
\text{reading}(n)=
\begin{cases}\langle e_n,\Gamma e_n\rangle=(-1)^{\omega(n)},&n\text{ squarefree},\\
0,&n\text{ not squarefree}.
\end{cases}
\tag{1}
\]

It equals mu(n), hence the actual FTN positive-tick spin under the supplied and
locally inspected identification. At a prime already occupying a state,
I - 2 P_p is the minus reading; at an unoccupied prime it is the plus reading.
Here P_p is the orthogonal occupancy projection. Nilpotent creation supplies the
repeated-prime zero. Equation (1) reconstructs the arithmetic readings; it does
not derive FTN's ordinary prime births from an independent physical principle.

There are two different possible zero readings in this note. The zero in (1)
means exclusion of a repeated prime and represents FTN's squareful zero. A zero
expectation during a superposition below means equal positive and negative
parity probabilities. These have different mechanisms and cannot be identified
without an additional bridge.

## 2. A generator that really changes states

Define the boundary, including the vacuum e_1, by

\[
d e_n=\sum_{j=1}^k(-1)^{j-1}e_{n/p_j},\qquad d e_1=0.
\tag{2}
\]

Every term remains within the product budget. Deleting two different primes in
the two possible orders has opposite signs, so d^2 = 0. Use the stated
orthonormal inner product to define d*. Set

\[
Q_N=d+d^*,\qquad H_N=Q_N^2=dd^*+d^*d.
\tag{3}
\]

Q_N is self-adjoint and reverses parity. H_N is self-adjoint, nonnegative, and
preserves each grade. Both are coupled operators, not diagonal relabelings.
For example, write A_N(n) for the primes q not dividing n with nq <= N. Then

\[
(H_N)_{n,n}=\omega(n)+|A_N(n)|.
\tag{4}
\]

For distinct a,b, the off-diagonal entry vanishes unless they have the same
grade k and share a face g = gcd(a,b) of grade k-1. In that case

\[
(H_N)_{a,b}=
\begin{cases}
0,&\operatorname{lcm}(a,b)\le N,\\
[d e_a:e_g][d e_b:e_g],&\operatorname{lcm}(a,b)>N.
\end{cases}
\tag{5}
\]

Indeed, a common lower face contributes through d*d. If the common upper face
exists, dd* contributes its negative, by d^2 = 0; otherwise that second path is
missing. Thus the product-budget boundary creates actual two-prime exchanges.
The signs depend on oriented basis conventions, so they are not yet physical
attraction or repulsion constants.

There are two natural continuous evolutions, with auxiliary time s:

\[
U_N(s)=\exp(-isQ_N),\qquad v(s)=\exp(-sH_N)v(0).
\tag{6}
\]

The first conserves norm and moves amplitude between parities. The second
decreases the state energy

\[
\mathcal E(s)=\|v(s)\|^2,\qquad
\mathcal E'(s)=-2\|dv(s)\|^2-2\|d^*v(s)\|^2\le0.
\tag{7}
\]

Here exp is Euler's exponential and mathcal E is a defined quadratic energy.
The user's spoken E is not identified with either one by assumption.

**An exact continuous projection.** If P = pi(N) > 0, put
\(b=P^{-1/2}\sum_{p\le N}e_p\), summing over ordinary primes. Directly,

\[
Q_N e_1=\sqrt P\,b,\qquad Q_N b=\sqrt P\,e_1.
\]

The second identity uses cancellation of the two endpoint contributions to
every prime-pair face. Hence

\[
U_N(s)e_1=\cos(\sqrt P s)e_1-i\sin(\sqrt P s)b,
\quad
\langle U_N(s)e_1,\Gamma U_N(s)e_1\rangle=\cos(2\sqrt P s).
\tag{8}
\]

As phi = sqrt(P)s runs through 0, tau/8, tau/4, with tau = 2 pi, this reading
is +1, 0, -1. The state itself changes. This supplies a precise version of one
continuous-projection idea. It does not synchronize these auxiliary times with
FTN's ball(p,t) clocks, or show that FTN's individual tick spins follow (8).
Also Q_N uses the complete reach-N prime set from the outset; it is not yet a
causal execution of the birth rule. Those are explicit missing bridges.

## 3. Exact collective reading: the heat supertrace is the FTN force

Define the supertrace by Str(A) = Tr(Gamma A). For every s >= 0,

\[
\boxed{\operatorname{Str}(e^{-sH_N})=M(N).}
\tag{9}
\]

Here is a finite proof. Q_N anticommutes with Gamma and commutes with H_N. On
each positive-eigenvalue eigenspace H_N = lambda I, Q_N/sqrt(lambda) is an
invertible parity-reversing map. Thus the even and odd multiplicities are equal,
and their heat-supertrace contributions cancel. Only ker H_N remains. At s=0,
the supertrace is the sum of (-1)^omega(n) over squarefree n <= N, namely M(N).
This proves (9) for every s without limits or infinite spectral arguments.

Equation (9) is a genuine interacting representation of the total force, and
(7) is a genuine decreasing energy. Neither gives a bound for the magnitude of
the force. The following computation explains exactly where it survives.

## 4. Complete chain normal form and the protected modes

For every odd squarefree m <= N define

\[
z_m=e_m-e_2\wedge d e_m.
\tag{10}
\]

All terms of e_2 wedge d e_m have labels 2m/p <= 2m/3 < m, so they are available
when e_m first appears. For m=1 that term is empty and z_1 = e_1. We have

\[
d z_m=0,\qquad d e_{2m}=z_m\quad\text{when }2m\le N.
\tag{11}
\]

The vectors z_m for odd squarefree m <= N, together with e_{2m} for odd
squarefree m <= N/2, form a basis of V_N. This is an invertible change of basis:
each z_m has its own odd coordinate e_m with coefficient 1 and otherwise only
even coordinates. Equations (11) put d into a direct sum of two-term complexes
e_{2m} -> z_m and single unpaired cycles z_m with N/2 < m <= N.

Consequently the degree-k homology dimension is exactly

\[
\beta_k(N)=\#\{m:N/2<m\le N,\ m\text{ odd and squarefree},\ \omega(m)=k\}.
\tag{12}
\]

These are also the dimensions of ker H_N in degree k. For completeness, a cycle
has a unique decomposition into a boundary and a cycle perpendicular to all
boundaries. The latter is in ker d intersect ker d*, hence ker H_N by (3).
This proves the finite-dimensional homology/harmonic identification used here.
The explicit cycles z_m need not themselves be the orthogonal harmonic
representatives.

If B(N) = sum_k beta_k(N), (9) becomes

\[
\dim\ker H_N=B(N),\qquad
M(N)=\sum_k(-1)^k\beta_k(N).
\tag{13}
\]

Thus all nonzero-energy modes cancel exactly in the collective parity reading.
The unresolved arithmetic is the imbalance between stationary modes of different
grades. This is an extension of the earlier prime-2 matching reduction to a full
chain normal form and a coupled continuous system; it does not remove that
earlier arithmetic obstruction.

**A protected state with an elementary closed form.** If p > N/2 is prime,
there is no allowable pair face containing p. Let w = sum_{q<=N, prime} e_q and
P = pi(N). From (2)-(3), H_N e_p = w and H_N w = P w. Therefore

\[
e^{-sH_N}e_p=e_p-\frac{1-e^{-Ps}}P w,
\qquad
\|e^{-sH_N}e_p\|^2=1-\frac1P+\frac{e^{-2Ps}}P.
\tag{14}
\]

The state interacts with every prime state, yet retains the fraction 1-1/P of
its initial norm squared forever. The earlier graph leaf has become a strongly
coupled state with protected memory, rather than a route around the obstruction.

## 5. A rigorous linear obstruction to using unsigned heat energy

There is an elementary bound requiring no prime-counting asymptotics:

\[
\boxed{B(N)\ge\frac{3N}{16}-\frac{\sqrt N}{2}-1.}
\tag{15}
\]

Proof: the interval (N/2,N] contains at least N/4 - 1 odd integers. A nonsquarefree
odd integer is divisible by d^2 for some odd d >= 3. For fixed odd d, the number
of odd multiples of d^2 in this interval is at most N/(4d^2) + 1. There are at
most sqrt(N)/2 candidate odd d between 3 and sqrt(N). Finally,

\[
\sum_{d\ge3,\ d\text{ odd}}d^{-2}
=\sum_{j\ge1}(2j+1)^{-2}
\le\frac14\sum_{j\ge1}\frac1{j(j+1)}=\frac14.
\]

The union bound therefore removes at most N/16 + sqrt(N)/2 odd integers,
proving (15). Multiple counting only weakens this valid upper bound. End proof.

For every s >= 0, positivity and the zero modes give

\[
|M(N)|\le\operatorname{Tr}(e^{-sH_N}),\qquad
\operatorname{Tr}(e^{-sH_N})\ge B(N).
\tag{16}
\]

Even choosing s as a function of N cannot make this unsigned upper-bound budget
O(N^(1/2+epsilon)) when epsilon < 1/2. This rules out that particular inference
from heat positivity, not an arithmetic estimate for the signed supertrace.
Nor does it show any defect in FTN's inference rule.

## 6. Unusual surviving structure: every homology class dies within one doubling

Under the inclusions V_N -> V_{N+1}, the cycles z_m have compatible definitions.
Equation (11) shows that the class z_m is born at reach m and killed at reach
2m. Thus the persistence intervals are exactly

\[
[m,2m),\quad m\text{ odd squarefree},\quad\text{in degree }\omega(m).
\tag{17}
\]

This is an exact decomposition, not a fitted description. On the log clock all
these intervals have the same length log 2. In fact the entire inclusion
i: V_N -> V_{2N} has a norm-one chain homotopy:

\[
h_N e_n=\begin{cases}e_{2n},&n\text{ odd},\\0,&n\text{ even},\end{cases}
\qquad d_{2N}h_N+h_Nd_N=i,\qquad\|h_N\|=1.
\tag{18}
\]

The identity follows directly from the signs in (2). It means that the induced
map on every homology group is zero. This is stronger information than merely
counting unmatched vertices: all current classes become boundaries within one
doubling, with a uniformly bounded explicit operator. Nevertheless new classes
are continuously born, and their unsigned count is linear by (15).

The exact signed renewal formula is

\[
M(e^u)=\sum_{m\text{ odd squarefree}}\mu(m)
\mathbf1_{[\log m,\log m+\log2)}(u),\qquad u\ge0.
\tag{19}
\]

Here M(x) means the sum through floor(x); the half-open intervals handle deaths
at integer reaches correctly. In particular finite memory by itself does not
prove cancellation. To expose this on the transform side, for Re(s)>1 absolute
convergence gives

\[
\int_0^\infty M(e^u)e^{-su}\,du
=\frac{1-2^{-s}}s\sum_{m\text{ odd}}\frac{\mu(m)}{m^s}
=\frac1{s\zeta(s)}.
\tag{20}
\]

The last equality is the ordinary absolutely convergent Euler-product identity.
The lifetime factor 1-2^(-s) has no zero for Re(s)>0; its zeros satisfy Re(s)=0.
Consequently this fixed lifetime introduces no zero-cancelling factor within the
critical strip. No continuation or RH conclusion is deduced from (20).

A possible next mechanism is a signed energy estimate for the births in (19),
using (18) to compare successive scales. The exact active-bar reformulation of
the required benchmark is

\[
\left|\sum_{N/2<m\le N,\ m\text{ odd squarefree}}(-1)^{\omega(m)}\right|
\le C_\epsilon N^{1/2+\epsilon}\quad\text{for all }N.
\tag{21}
\]

Equation (21) is unproved and is just the original hard force bound in these
coordinates. Neither short lifetime nor bounded homotopy supplies a signed
birth estimate. It must not be used as an assumed research premise to complete
an RH proof.

## 7. Calculations actually run

Reproduce from this directory:

```sh
python3 -B interaction_experiment.py > interaction_results.json
```

The script is deterministic, standard-library Python; seed is null. It does not
import repository scripts. Its actual checks are:

- 232 direct FTN local-arrow-product versus exterior-reading checks at the
  reaches 1,2,3,6,10,30,60,120.
- 149 exact integer checks of the contraction d h + h d = I - projection onto
  the cycles (10), and 149 checks of the doubling homotopy (18).
- 7,294 exact off-diagonal-entry checks of (5), plus d^2 = 0 at those eight
  reaches.
- Exact rational Gaussian elimination of the graded boundary matrices at those
  reaches. The resulting homology dimensions agree with (12), independently of
  the cycle-count method.
- 50 exact cycle/boundary checks for odd squarefree m <= 120: d z_m = 0,
  d e_{2m} = z_m, and every coordinate of z_m is available by reach m.
- Six exact integer identities Str(H_30^j) = 0, j=1,...,6.
- A small floating-point Jacobi eigensolve for the 19-dimensional H_30,
  followed by five heat-trace evaluations and four state-evolution comparisons
  with the independent formula (14).
- An exact check of the invariant two-dimensional subspace in (8), followed by
  its three elementary trigonometric projection evaluations.
- Four bounded sieve counts through 100,000, recording the stationary-mode
  counts by grade and their signed sums. No large matrices are built there.

Selected exact count data:

| N | Positive stationary modes | Negative stationary modes | Total B(N) | Signed count M(N) |
|---:|---:|---:|---:|---:|
| 100 | 11 | 10 | 21 | 1 |
| 1,000 | 101 | 99 | 200 | 2 |
| 10,000 | 1,003 | 1,026 | 2,029 | -23 |
| 100,000 | 10,106 | 10,154 | 20,260 | -48 |

At N=30 the graded homology dimensions are beta_1=4 and beta_2=1; all others
vanish. The ordinary heat trace drops from 19 at s=0 to approximately 5.02704
at s=5, while the heat supertrace remains -3 to floating error below 3e-15.
For the state e_17, the norm squared drops from 1 to approximately 0.9000000002
by s=1, in agreement with the exact limit 0.9 from (14).

The approximate positive spectrum at N=30 consists of two copies each of
1,1,2,3,4,6,10, together with five zero eigenvalues. This statement is numerical;
no integrality theorem for general N is claimed. The maximum eigensolver
residual was below 2e-13. Floating heat and projection values are not interval
certificates. All rank and combinatorial checks above use exact arithmetic.

The saved run used about 0.15 seconds and about 17 MB peak RSS; exact timing,
RSS, Python version, and script hash are in the JSON. The maximum dense matrix
dimension is 75 and sieve arrays have 100,001 entries. The script installs a
55-second wall alarm and 50-second CPU limit, and checks measured peak RSS is
below 512 MiB. It does not claim an OS-enforced address-space cap. No package
was missing or installed. Numerical evidence is finite evidence, not an RH proof.

## 8. Exact missing steps, proposed work, and source limitations

**Not run or proved:**

1. A signed birth estimate improving (21). A spectral gap for H_N away from
   its kernel would only accelerate removal of modes already cancelling in
   (9). A useful estimate must compare even and odd stationary sectors or use
   signed scale-to-scale birth correlations. None has been established here.
2. A causal arithmetic interaction rule connecting the auxiliary time in (6)
   or (8) to FTN's original periods, ordinary births, and force update. A
   continuously varying expectation is insufficient to make that identification.
   No feedback into FTN's clock trajectories has been derived.
3. An interscale compensated-energy calculation using the explicit bounded
   homotopy (18). A next discriminator would separate transported old cycles,
   which die within a doubling, from new cycles and measure the signed cross
   terms. Merely counting surviving cycles or total energy is already ruled
   out as a root-scale argument by (15)-(16).
4. An isolated formal audit of (2), (10)-(13), (15), and (18). These are finite
   algebra and elementary counting candidates. No Lean was compiled, and no
   audit or adoption is claimed.

The checkout revision is `0d9d3348e9cd760babcdc52b9985fac1e0181620`, matching
`SOURCE_REVISION.txt`. I read the working `AGENTS.md`, inspected the definitions
in `repo/FTN.lean` and the benchmark/bridge use in `repo/math/GRH/Statements.lean`,
read the early force/projection sections of `repo/physics/ToE/src/THEORY.md`, and
read the earlier sol and astra exploration artifacts. The supplied angle-average
and trace-audit texts are reference context, not assumed proofs of the present
claims. A limited local text search checked for overlapping supertrace/fermion
language; it was not an exhaustive repository or literature review. There is
no novelty claim, no external literature verification, and no claim to have
recompiled FTN, RHBridge, or the trace audit.

The physics connection is restricted to continuous coupled evolution, a parity
projection, and an explicitly defined decreasing quadratic energy. The historical
physical force formulas were not used as mathematical premises, and no physical
or economic prediction is inferred. The Hodge language here refers to the finite
boundary/adjoint identity (3), not an arithmetic Hodge-index theorem or a new
geometric positivity axiom.

All new artifacts are outside `repo/`. No network, child agents, external
model/API calls, background jobs, credentials, installations, commits, publication,
or accepted-theory changes were used. The useful handoff is the interacting
generator (3)-(8), exact stationary-mode normal form (10)-(13), linear energy
obstruction (15), and bounded doubling homotopy (18). Ordinary RH and the
all-scale sublinear force estimate remain unproved.
