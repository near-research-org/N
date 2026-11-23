# 112: P4 in N terms — effective curves are verita

## N1 statement (`verita.n1`)

Effective curves on the square are **verita**: composites of the named curves (home fibre, mirror
fibre, and the graph `gr(P)` of each birth's growing motion) by **forward spins only**:

    verita(fhome)   verita(fmirror)   birth(P) ⊢ verita(gr(P))
    verita(A), verita(B) ⊢ verita(comp(A, B))      verita(A), tick(N) ⊢ verita(spin(N, A))
    inductive verita by these five          (closed world: no backward spin makes a verita)

`vm(D)`: some forward repeat `spin(N, D)` is a verita.

The open pieces are hypotheses, not rules:

| piece | N1 hypothesis |
| --- | --- |
| P3 | `all(imp(birth(_), hdeg(gr(_))))`: every birth's graph meets H positively |
| P4 | `all(imp(possq(_), imp(ample(tw(_)), imp(meetsp(_, tw(_)), vm(_)))))`: a class with positive square meeting its ample twist positively has a verita repeat (Riemann–Roch onto verita) |
| T5 | `all(imp(zdeg(_), ample(tw(_))))`: the twist D + nH is ample (5.3; Lean derives it from P3 and P5, `ampleness_of_effectivity`) |

## N proof

- `verita.meets`: verita(E), P3 ⊢ hdeg(E). By the verita's own induction (`verita.induct`): the
  fibres meet H (`p3.home`, `p3.mirror`), births by P3, and composition and forward spins keep
  positive degree (`deg.comp`, `deg.spin`). **Forward composites of births meet H positively.**
- `vm.meets`: vm(D), P3 ⊢ hdeg(D) (`vm.induct`, `deg.unspin`).
- `verita.hodge`: zdeg(D), P3, P4, T5 ⊢ not(possq(D)). A pole-free D with positive square meets
  its twist positively (`twist.meets`), the twist is ample (T5), so D has a verita repeat (P4),
  so D meets H positively (`vm.meets`), contradicting D.H = 0 (`deg.clash`).

Laws used (layer library): the five verita constructors, `vm.intro`; the pairing laws `p3.home`,
`p3.mirror` (fibre·H = 1), `deg.comp`, `deg.spin`, `deg.unspin`, `deg.clash`, `twist.meets`
(bilinearity; Lean: `ConeSquare.dot_cone_left/right`). Logic: `all.elim`, `mp`, `absurd`, `lem`,
`or.elim`, `ax1`, `ax2`.

    N1_PATH=src/iterations/112-verita python3 N/src/lang/n1.py check verita
    16 theorem(s) checked by the N1 kernel; no other prover was called.

## Does square.n1's law carry to Weil's pairing? (checked)

`square.n1` proves x·x ≥ 0 by majority of signs, and sums of such squares with nonnegative weights
(`energy.bound`). Weil's form is W(f,f) = ∫ |F(t)|² ν_X(t) dt (Lean: `NWeilBridge.square_real_integral`,
ν_X = μ + Π_X + P_X, Zeta23/Defs.lean). |F(t)|² is a plain square; the law carries iff the weight is ≥ 0.
Experiment (numerics, `weight_sign.py`): ν_X is negative on part of [0, 40] in every window tried:

| L | ν_X(0) | min on [0,40] | share of grid with ν_X < 0 |
| --- | --- | --- | --- |
| 0.5 | −0.038 | −0.038 | 11% |
| 1 | +0.039 | −0.090 | 18% |
| 2 | −0.056 | −0.383 | 38% |
| 3 | −0.073 | −0.340 | 43% |
| 5 | +0.128 | −0.590 | 45% |

So the majority law does not carry pointwise. What would carry is a sum-of-squares rewrite of
Weil's form, each square covered by `sq.dom`; the finite rung certificates (106, 111) are exactly
that on one window. Such a rewrite for every window is equivalent to RH.

## Correction: P4 onto named curves is false even over finite fields

Take a supersingular elliptic curve E over F_{p^2}. There Frobenius is multiplication by ±p, so every
Frobenius graph is the graph of an integer multiplication, and fibres plus graphs span only the
rank-3 lattice <F1, F2, Δ> in NS(E×E), which has rank 6. Pick δ ≠ 0 orthogonal to that span
(δ·δ < 0) and D = H + εδ: D·D = 2 + ε²δ·δ > 0 and D·H = 2 > 0, so P4 (in Lean's `ConeSquare.P4`
and in 112's N1 hypothesis) asks for a multiple mD in the cone of fibres and graphs. But mD has a
nonzero δ-component and the cone has none. So P4 fails on E×E, where Weil's theorem holds.

Weil's proof uses effective = **all** curves on C×C: Riemann–Roch produces curves that are not
combinations of graphs. Restricting P4 to pole-free D (D·H = 0) makes it true under RH, but then it
is Weil positivity itself. So `RH_of_cone` and `verita.hodge` are valid implications whose P4
hypothesis is too strong to be the route. The same obstruction blocks the smoothed-graph square
(graphs at every log(m/n), effective as limits): a single-test limit only matches a ratio, and
generic pole-free directions are not reached. What the chain needs is a notion of **actual curve**
on the square, not only graphs.

## Status

N proof, kernel-checked: P3 ∧ P4 ∧ T5 ⇒ no pole-free class has positive square (Weil positivity,
hence RH via 108's `hbridge` and 020). Conditional on the named holes P3, P4, T5 (T5 from P5).
`gr(P)` and the pairing of graphs with pole-free curves are not built yet; P4 is the open content.
RH is not proved here.
