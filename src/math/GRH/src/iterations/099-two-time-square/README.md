# 099 — The two-time square, at finite levels of time

Ideas 1, 2 and 4 combined. The square is N's two times (MODEL §1: ticking +1 and growing ×). The
diagonal Δ is the agreeing line (066); the graph Γ_λ is growing by λ; the fibres are home and mirror.
Sections on the line are flowers with bounded homecomings. Dimensions are to come from the finite
levels of time (the clocks of M, states ℤ/M), normalized as the level grows.

## Test: is Γ_λ · Δ Weil's number Λ(λ) at finite levels?

Exact integer counts (`levels.py`, output `levels.txt`; finite records, not numerics), at levels
M = 210, 2520, 3,880,800, for λ = 2 … 12.

**(a) Points = clock states ℤ/M.** Γ_λ · Δ = #{x : λx = x} = gcd(λ − 1, M), which settles at λ − 1.
It sees nothing of the births: 6 and 7 get 5 and 6, while Λ(6) = 0 and Λ(7) = log 7. **Fails.**

**(b) Points = clock states up to growing by fractions (units mod M).** The classes are the divisors
d of M, and growing by λ fixes d exactly when, for every prime p, p ∤ λ or d holds p's full power.
So the fixed classes number Π_{p∤λ}(e_p + 1), and

    log(#classes / #classes fixed by λ) = Σ_{p | λ} log(e_p + 1).

- **The selectivity is right.** Growing by λ collapses exactly the clocks of λ's births, so it
  collapses a single clock exactly when λ = p^k: the single-birth criterion of 092 (`isppw`).
  λ = 2, 4, 8 all give the same count (one clock, 2's), and 6 = 2·3 collapses two.
- **The weights are wrong.** The weight of a collapsed clock is log(e_p + 1), set by the level and
  growing without bound as the level grows, instead of log p.

## What it shows

The finite levels of ticking decide **which** births a growth closes (Λ(λ) ≠ 0 exactly when one
clock collapses), but not **how much**: log p is the length of the closed orbit in the growing
direction, along the ruler (092: orbit length log p). So the square cannot be built from the levels
of ticking alone, and its dimensions cannot be normalized by the levels alone:

- **ticking levels** give the selectivity (which clock collapses);
- **the ruler** (continuous growing) gives the weights (orbit length log p).

Each birth's closed orbit, as a circle in the growing direction of length log p, is Connes–Consani's
curve C_p = ℝ₊*/p^ℤ. So the two-time square at level M is: classes of ℤ/M up to units, times the
ruler, up to growing. Its Γ_λ ∩ Δ is the union of the circles C_p over the births of λ, each of
length log p when λ = p^k.

## With the ruler: Γ_λ · Δ = Λ(λ), Lean-checked (`RulerLength.lean`, standard axioms)

On the ruler (log scale), the births that growing by λ closes generate the subgroup of ℝ spanned
by their log p. The length of the circle it closes is Γ_λ · Δ:

- **One birth** (`one_birth_circle`): the subgroup is ℤ · log p, a circle of length log p, and
  Λ(p^k) = log p.
- **Two distinct births** (`two_births_not_cyclic`, `two_births_dense`): log p and log q have no
  common generator (p^b = q^a is impossible), so the subgroup is dense in the ruler
  (`AddSubgroup.dense_or_cyclic`): no circle, length 0, and Λ = 0.
- **No birth** (λ = 1, the diagonal itself): nothing is closed and the whole ruler is left: infinite
  length, the diagonal's divergent self-intersection (093).

So on the two-time square (ticking levels × ruler, up to growing), **Γ_λ · Δ is exactly Weil's
intersection number Λ(λ)**: the levels select the births, the ruler weighs them, and the
independence of the births' rhythms (081) is what makes every mixed growth close nothing.

## Sections on the two-time square, and the restriction formula (5.1b)

**The shape of the square at level M.** A point is a class d of ℤ/M up to units (a divisor of M)
and a position on the ruler, up to growing. Growing by p moves the ruler and fixes d exactly when
d holds p's full power. So over each class d the fibre is the ruler modulo the births d closes,
S(d) = {p : d holds p's full power}:

| S(d) | fibre over d |
| --- | --- |
| no birth | the whole ruler, a line |
| one birth p | the circle C_p, length log p (Connes–Consani's curve) |
| two or more | a dense quotient, length 0 (`two_births_dense`) |

The ticking direction is a finite set at each level, and its limit is the profinite ring of all
clocks, which is totally disconnected (0-dimensional). The only continuous direction is the ruler.
So this square is **fibred over a 0-dimensional base, with 1-dimensional fibres**.

**Sections.** Flowers with bounded homecomings restrict fibre by fibre, so O(D) on the square is the
family of O(D|fibre) over the classes, and h⁰, χ are sums (normalized over the level) of the
fibres' values.

**The restriction formula holds.** Removing a curve C = C_p changes only the fibres it lies in, so
χ(D) − χ(D − C) = χ(D|_C), with Riemann–Roch on C_p computing the right side (Connes–Consani, Thm 6.7).

**But the quadratic term vanishes.** On each fibre (a line or a circle), Riemann–Roch is linear:
χ(nD|fibre) = n·deg + const. Summed over fibres, χ(nD) is linear in n, so its second difference,
which is D·D by Riemann–Roch on a surface (097, `second_difference`), is 0. Weil's pairing has
D·D ≠ 0. So this square has the right Γ_λ · Δ = Λ(λ), and a Riemann–Roch of a curve, not of a
surface: **the ticking direction is 0-dimensional, and the quadratic term needs a second continuous
direction.**

## Where the second continuous direction can come from

N's physics names two continuous readings of time besides ticking (MODEL §1): **growing** (the ruler,
sizes, log scale) and **turning** (the phase clocks, prime p turning at speed log p, RH's time τ,
"in turning time the conserved rates are the heights of ζ's zeros"). Turning is the frequency dual
of growing. Growing × turning is a phase space, where the zeros up to height T are counted by area
(Riemann–von Mangoldt: (T/2π) log(T/2π) − T/2π + 7/8, the area under a hyperbola with cutoffs).
Candidate for the surface: **growing × turning**, with ticking supplying the selectivity (099's
levels) as before.

## Status

Exact finite counts: (a) fails; (b) gets the selectivity. With the ruler, Γ_λ · Δ = Λ(λ) for every λ
(Lean, standard axioms). This is step 4's intersection number from N's two times, not step 5. On this square the
restriction formula holds but χ(nD) is linear: the ticking direction is 0-dimensional, so the
quadratic term (D·D) is 0, not Weil's pairing. Next candidate surface: growing × turning. RH is not proved here.
