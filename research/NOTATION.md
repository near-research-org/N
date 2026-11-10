# FTN notation

Agreed with Pedro on 2026-11-10. The Lean that follows it is
`research/direct/ftn-proper/FTNCalculus.lean`; `FTN.lean` itself is unchanged.

1. **τ**: spin.
2. **t**: time. Continuous. Addition lives here.
3. **t·τ**: t spins. The time goes in front of τ. τ alone is 1·τ.
4. **Derivative**: how fast something is changing as t moves. The speed.
   - For plain 2t: the number next to t. It is 2.
   - For a base raised to t: the number next to t, times the base's own number,
     times the thing itself.
5. **Integral**: how much has built up from the start to time t. The distance.
   It is the opposite of the derivative. t·τ is the integral of spinning at τ.
5a. **Two clocks**, both ε spinning:
   - the tick clock, ε ^ (t·τ): the number next to τ is t;
   - the log clock, ε ^ (own t · τ): the number next to τ is own t. It is the
     distance the log clock has gone when the tick clock is at t.
6. **ε**: the base of time. 1 is not prime, so spin 1 is ε.
   - ε ^ (t·τ): the spin of time itself, at time t.
   - Every base has its own number: the power of ε that equals it. For ε it is 1.
   - ε is the natural base because its own number is 1. That is why ε ^ t is its
     own derivative and its own integral.
7. **Tick**: ε is at the origin. The unit of time.
8. **p ^ (t·τ)**: spin p, at time t. The base names the spin. p is prime.
9. **Origin**: a spin is at the origin when it has done a whole number of spins.
   For ε that is when t is whole; for spin p, when t/p is whole.
10. **Composition**: spins meeting at the origin.
11. **Birth**: a tick where no spins compose. A new spin is born with that tick
    as its base.
12. **ε over all the spins**: ε is also the base of every spin together.
13. **Births' product**: every spin born so far, composed.
14. **The gap**: the births' product at time t against ε ^ t.

## In Lean

| notation | Lean | proved |
|---|---|---|
| p ^ (t·τ) | `p ^τ t` | `spin_one_eq_eps`: spin 1 is ε; `spin_origin` |
| a base's own number | `own b` | `eps_own`: ε ^ own b = b; `own_eps`: own ε = 1 |
| derivative | `derivative F t` | `derivative_linear`, `derivative_base`, `derivative_eps` |
| integral | `integral f t` | `derivative_integral`, `integral_const`, `integral_spin`, `integral_eps` |
| births' product | `birthProduct t` | `birthProduct_eq`: it is ε ^ birthPower t |
| births' integral | `birthIntegral t` | `birthIntegral_eq_Ab` |

In Lean a spin is written with i in the exponent, ε ^ (i·τ·t/p), with ε as the
base of every spin and p dividing the time. `p ^τ t` is notation for that.

## The gap

The law is defined in `FTN.lean` itself (`N.ProductLaw`):

> The spins composed by time t are ε at time t, off in t by no more than ε at
> half the log clock's distance: ε ^ (½ · own t).

`research/direct/ftn-law/RHLaw.lean` is `riemann_hypothesis :
RiemannHypothesis` (Mathlib's statement). It fails with exactly one goal, that
law. `RH_of_productLaw` proves the law gives RH, standard axioms only.
