# What shared-pole renormalization changes

Read-only audit of the proposed next step in Claude's 2026-11-04 17:57 UTC
message. The identities below are mathematical derivations, not Lean results.

## The shared local pole is not the zeta pole at 1

Use `z` for the conventional zeta variable and `t` for the complex frequency
parameter. For a finite set of `k` primes,

\[
E_{\mathcal P}(z)=\prod_{p\in\mathcal P}(1-p^{-z})^{-1}.
\]

At `z=0`,

\[
E_{\mathcal P}(z)
=\frac{z^{-k}}{\prod_{p\in\mathcal P}\log p}\,(1+O(z)).
\]

Thus its common pole has order `k` at **0**. At **1** it is regular, with
value `product p/(p-1)`. Every other local pole lies on a lattice
`z=2 pi i m/log p`; lattices for distinct primes meet only at zero.
The latter follows from unique factorization: a nonzero common point would
give `n log p=m log q` for nonzero integers and hence `p^n=q^m`.

The finite completed product

\[
\Lambda_{\mathcal P}(z)=\Gamma_{\mathbb R}(z)E_{\mathcal P}(z)
\]

has a pole of order `k+1` at zero, because `Gamma_R(z)~2/z`. It remains
regular at 1. In contrast the global completed zeta has simple poles at
both 0 and 1. Its simple pole at 1 is not a pole shared by its finitely
many local Euler factors.

For the scattering phase in the README,

\[
\Theta_{\mathcal P}(t)
=\frac{\Lambda_{\mathcal P}(1/2-it)}
       {\Lambda_{\mathcal P}(1/2+it)},
\]

the common pole is at `t=-i/2`, of order `k+1`, with a reflected zero at
`t=+i/2`. At real frequency **t=0**, the ratio is regular and equals 1.
The large real-frequency peak is therefore not a finite-product pole on
the integration line.

In the local coordinate `w=p^(-it)`, the glyph factor is `w/b(w)`, with
`b(w)=(w-r)/(1-rw)` and `r=p^(-1/2)`. Its common lower-half-plane pole
occurs at `w=r`, not at `w=1`. At `t=0`, `w=1` and `b(1)=1`.

## A common-pole Blaschke factor adds a Poisson term

Let

\[
b_0(t)=\frac{t+i/2}{t-i/2}.
\]

This is inner in the lower half-plane and unimodular on the real line.
Multiplication of `Theta_P` by `b_0^k` cancels `k` orders at the common
pole, leaving a simple pole there. It changes the phase-speed symbol by

\[
-\frac d{dt}\arg(b_0(t)^k\Theta_{\mathcal P}(t))
=-\frac d{dt}\arg\Theta_{\mathcal P}(t)
  +\frac{k}{t^2+1/4}.
\]

For the even test functions in this project, the added quadratic term is

\[
\frac{k}{\pi}\int_0^\infty\frac{|F(t)|^2}{t^2+1/4}\,dt
=k\int_{\mathbb R}g(u)e^{-|u|/2}\,du,
\]

where `g` is the autocorrelation, with Fourier transform `|F|²`.
This is a positive **Poisson-kernel form**, not the rank-one Weil pole
term `2 F(i/2)^2`. It remains strictly positive for a nonzero test function
even if `F(i/2)=0`. Consequently a theorem about the modified form would
still need to control this added term to imply positivity of the original
form.

If only the Euler part is being changed from order `k` to order 1, use
`b_0^(k-1)` instead. The same distinction holds with `k-1` in the formula.

## Unimodular changes cannot lower the positive trace

First consider a change of states. Let `H` be a closed subspace of the
frequency Hilbert space, `v` any unimodular multiplier, and `A_w` a
nonnegative bounded multiplier. Then

\[
P_{vH}=M_vP_HM_v^*,\qquad
\operatorname{Tr}(A_w^{1/2}P_{vH}A_w^{1/2})
=\operatorname{Tr}(A_w^{1/2}P_HA_w^{1/2}).
\]

This follows by unitary invariance of the positive trace and the fact
that the two multipliers commute. It remains valid for an infinite
positive trace. Multiplying all states by a Blaschke phase therefore
does not renormalize the trace divergence.

Changing the Toeplitz symbol while retaining the Hardy constraint is a
different operation, but it also cannot cure divergence in this direction.
Write

\[
H_\Theta=H^2\cap\Theta\overline{H^2}.
\]

For any lower-half-plane inner function `b`,

\[
bH_\Theta\subseteq H_{b\Theta},\qquad
H_{b\Theta}\cap bH^2=bH_\Theta.
\]

Proof: multiply the two defining conditions by `b`, using `bH² subset H²`.
For the equality, divide a member of `bH²` by `b` and check the two
conditions in reverse. The boundary multiplier is unitary, so there is
no division problem on the real line.

It follows that

\[
\boxed{\displaystyle
\operatorname{Son}_{b\Theta}(w)\geq
\operatorname{Son}_\Theta(w).}
\]

If `b` is a finite Blaschke product of degree `j`, the quotient
`H_(bTheta)/(b H_Theta)` has dimension at most `j`: it injects into
`H²/(bH²)`. When the traces are finite, their increase is between 0 and
`j ||w||_infinity`.

Thus the natural operation that cancels the common lower-half-plane pole
**enlarges the Toeplitz kernel up to a trace-preserving unitary image**.
It cannot lower its positive localized trace.

## What a genuine subtraction would require

Removing an explicitly specified `j`-dimensional subspace from a Hilbert
space decreases the positive localized trace by at most
`j ||w||_infinity`. A fixed number of such conditions cannot remove a
trace divergence. A number of conditions growing with the prime set is
not ruled out by this bound, but then one must identify the removed
subspace and calculate its trace contribution. Subtracting an arbitrary
scalar counterterm from a positive trace does not preserve positivity.

There is one further guardrail. If the complete global product is replaced
by its meromorphic continuation, the functional equation gives

\[
\frac{\Lambda(1/2-it)}{\Lambda(1/2+it)}=1
\]

as a meromorphic identity, unconditionally. Numerator and denominator
zeros cancel. This constant ratio does not retain the Weil zero measure.
A limiting phase or trace construction must preserve the nonuniform
boundary behavior and multiplicities before taking such a cancellation.

**Conclusion:** the proposed coordinate-level explanation needs correction.
Pole subtraction for test functions remains a legitimate operation and is
already treated in `CODEX-MULTIPRIME.md`. But cancelling the common local
pole by the natural Blaschke phase either leaves the positive trace
unchanged or increases it. A different, explicitly controlled positive
compression would be needed for a renormalized trace route to RH.
