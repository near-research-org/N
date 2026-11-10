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

> The pairs spin no further than time does.

Left: the integral, over every two readings of the spins, of the projection of
one on the other. Right: the distance time has spun by t, which is t·τ, the
integral of τ up to t.

In Lean: `research/direct/pair-projection/GapFTN.lean`. `riemann_hypothesis :
RiemannHypothesis` (Mathlib's statement) fails with exactly one goal,
`N.PairSpinLaw`. `RH_of_pairSpinLaw` proves the law gives RH, standard axioms
only. The same gap is also stated in `FTN.lean` as `N.ProductLaw`.
