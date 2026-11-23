# 113: effective = drawn by the movie in two times

## N1 statement (`two_time.n1`)

A point of the square is `pt(S, T)`: tick S in the first time, tick T in the second. A drawn curve is
two clocks running together, `line(P, Q, I, J)`: start at `pt(I, J)`, each step the first time ticks P
clicks and the second Q. A fibre is one time standing still (`fib1(I)`, `fib2(J)`). `on` is generated
by these six rules alone (`inductive on`), so every drawn point comes from running.

Proved (27 theorems, N1 kernel):

- `gr.on`: the graph of growing by P is drawn, every `pt(S, P·S)`, as `line((), P, (), P)`;
- `tickgr.on`: the tick graph is drawn, every `pt(S, S+1)`, as `line((), (), (), (()))`. It is
  drawn by ticking and is not a graph of growing: drawn curves go beyond the births' graphs;
- `fib1.on`: the fibre is drawn.

    N1_PATH=src/iterations/113-drawn python3 N/src/lang/n1.py check two_time

## The chain with effective = limits of drawn curves (`Drawn.lean`)

`DrawnSquare`: Weil's square with a family `curve : ι → V` of drawn curves. Effective (`LimEff`) is a
limit of nonnegative combinations of drawn curves, tested against each class and against H. Proved,
axioms `propext`, `Classical.choice`, `Quot.sound` only:

    DrawnSquare.hodge      : P3 → P4 → P5 → ∀ D, D·H = 0 → D·D ≤ 0
    DrawnSquare.RH_of_drawn : P3 → P4 → P5 → RiemannHypothesis

P3: drawn curves meet H positively. P4: Riemann–Roch onto limits of drawn curves (positive square,
meeting an ample class positively, gives an effective multiple). P5: H is interior (each class is
bounded by H on drawn curves). Unlike 112's named-curve P4, these hold over a finite field when the
drawn curves are all curves on C×C: H ample (P3), classical Riemann–Roch (P4), H interior to the nef
cone of the finite-rank Néron–Severi group (P5). So the hypotheses are not vacuous in the model case.

Build: `../108-chain` first, then `./build.sh Drawn.lean -o olean/Drawn.olean`.

## The pairing on drawn lines; P3 and P5 proved (`Pairing.lean`)

The square, concretely: home fibre F₁, mirror fibre F₂ (F₁·F₂ = 1, Fᵢ·Fᵢ = 0), and the pole-free
curves D_f (D_f·D_g = −Re W(f, g), symmetrized). A drawn line with clock rates P, Q ≥ 1 is

    Q·F₁ + P·F₂ + √(PQ)·D_ψ(· + log Q − log P),

a profile ψ shifted to log(Q/P), over all pole-free profiles with weighted norm `wnorm ψ ≤ B`.
Proved, axioms `propext`, `Classical.choice`, `Quot.sound` only, no RH used:

- `norm_W_le`: ‖W(f, g)‖ ≤ wnorm f · wnorm g · Σ_ρ order/(1 + (Im ρ)²);
- `wnorm_shift_le`: shifting by s costs at most e^{|s|/2} (the zeros lie in |Im γ| < 1/2);
- `P3_holds`: every drawn line meets H in P + Q > 0;
- `P5_holds`: every class is bounded by H on the drawn lines, using
  √(PQ)·e^{|log Q − log P|/2} = max(P, Q) ≤ P + Q (spins compose without blowing up);
- `RH_of_P4zero : (drawnSq B).P4zero → RiemannHypothesis`.

**Which P4.** The chain only uses P4 at classes with D·H = 0 (`P4zero`). The general P4 is not
claimed: with a bounded profile budget it fails on this square even under RH (a class pointing
along a pole-free curve whose weighted norm far exceeds its Weil norm has positive square but no
drawn line reaches that direction). On this square `P4zero` is equivalent to RH: the chain gives one
direction; under RH, a class with D·H = 0 is x(F₁ − F₂) + D₀ with square −2x² + D₀·D₀ ≤ 0, so P4zero
holds vacuously.

## Earlier note: the pairing on drawn curves (now built above)

To instantiate `DrawnSquare`, each drawn line needs its class in Weil's square, i.e. its pairing with
H and with the pole-free curves. Naive point counting in ℕ×ℕ is not it: the graph of growing by P ≥ 2
meets the diagonal in no point, while Weil's pairing gives the birth's prime term there. A line
`line(P, Q, I, J)` sits at log-ratios log((Qk + J)/(Pk + I)), which accumulate at log(Q/P); offsets
spread it around that point. Its class should be Weil's pairing on that weighted measure, regularized
where it accumulates. Defining this, and proving P3 and P5 for it, is the next step; P4 is the open
content.

## Status

N1 kernel-checked: drawn curves (lines, fibres, graphs, the tick graph) as the movie's closed world.
Lean-checked, standard axioms only: on the concrete drawn square, P3 and P5 are proved, and
P4zero ⇒ RiemannHypothesis. P4zero is open and, on this square, equivalent to RH. The profile of a
line is any bounded pole-free profile; deriving each line's profile from its drawn points (the
weighted log-ratio spread) is not done. RH is not proved here.
