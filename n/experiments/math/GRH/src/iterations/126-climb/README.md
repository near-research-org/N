# 126: the step across the stretch with no births

**N1 statement.** Below reach log 2 no birth is read (122 `short_reach`), so positivity there is
space alone: for every pole-free curve f of reach L, ∫ |F(r)|² · slowing(r) dr ≥ 0.

**Proof (Lean, `Climb.lean`).** A curve of reach L has |F(r)| ≤ ∫|f| and (∫|f|)² ≤ L ∫|f|² (123),
so its energy below frequency 120 is at most 240·L·∫|f|². Plancherel puts its total energy at
2π ∫|f|² (123). Space's slowing is > −2π everywhere and ≥ 1 above 120 (123). For L ≤ 1/300,
(1 + 2π)·240·L ≤ 2π, so space wins. Laws used: Plancherel, Cauchy–Schwarz on the support, the
digamma bounds of 123. Pole-freeness is not needed for this.

- `space_positive_climb`: space alone is positive on every compactly supported C² curve of reach ≤ 1/300.
- `posAt_climb : PosAt (1/300)`.

This is the recursive step carried out from the base reach L₀ = 1/(120K²) ≈ 6·10⁻¹¹ up to 1/300,
in one step.

- `Climb2.lean`: a sharper split frequency. Stirling gives slowing ≥ 1.8 above frequency 44
  (`gammaBracket_ge_44`, using log π ≤ 1.15), so space wins up to reach 1/64:
  `space_positive_climb2`, `posAt_climb2 : PosAt (1/64)`. This crude bound (|F| ≤ ∫|f|) tops out
  near 1/60; going further needs pole-freeness or the uncertainty principle.

- `Climb3.lean`: pole-freeness enters. F(±i/2) = 0 makes F a second-order remainder below
  frequency 2/L (123's moment bound), so the band |r| < 20 holds energy of order L⁵, not L.
  Slowing ≥ 1 above 20 (`gammaBracket_ge_20`). `space_positive_climb3`, `posAt_climb3 : PosAt (1/14)`.

- `Climb4.lean`: space's slowing is ≥ 0 above frequency 10 (`gammaBracket_nonneg_10`), so only
  the band |r| < 10 costs, while pole-freeness keeps the bands' energy of order L⁵.
  `space_positive_climb4`, `posAt_climb4 : PosAt (1/10)`.

- `Climb5.lean`: integrate the pole-free bound over each band instead of taking its maximum
  (`poly_int`: ∫_{−R}^{R} (1.25r² + 1/2)² = 2(0.3125R⁵ + (1.25/3)R³ + R/4)); slowing ≥ 0.64 above 14
  (`gammaBracket_ge_14`). `space_positive_climb5`, `posAt_climb5 : PosAt (1/7)`.

- `Climb6.lean`: the real-part Stirling estimate (|Re ψ(1/4+it) − ½log(1/16+t²)| ≤ 4/t²) gives
  slowing ≥ 0 above frequency 9 and ≥ 0.48 above 12. `posAt_climb6 : PosAt (1/6)`. These bounds (a
  crude second-order remainder, Stirling with error 4/t², and cost 2π on the whole low band) top
  out near 1/5. Reaching log 2 needs the sharp archimedean analysis (Connes–Consani).

- `Climb7.lean`: charge each band only its own cost. Stirling with log bounds from log 2
  (`slow_t0`) makes the slowing a step function of |r| (`slowing_step`): > −2π below 2, ≥ −5.15
  from 2, ≥ −1.46 from 4, ≥ −0.5 from 6, ≥ −0.27 from 7, ≥ −0.02 from 8, ≥ 0.14 from 9.
  `posAt_climb7 : PosAt (2/9)`.

- `Climb8.lean`: a finer step function of the slowing (bands of width 1 from 2 to 11, slowing
  ≥ 0.42 above 11), the pole-free band bound up to frequency 2/L = 8, and beyond 8 the plain bound
  |F|² ≤ L ∫|f|² on each annulus (`int_annulus`). `posAt_climb8 : PosAt (1/4)`.

- `Sharp.lean`: a sharper second-order remainder at every frequency, with no restriction:
  ‖e^{ix} − 1 − ix‖ ≤ x²/2 (mean-value inequality against t²/2) and |e^s − 1 − s| ≤ (3/4)s², so
  |F(r)| ≤ (L/2)² (r²/2 + (3/8)(1/2 + |r|)) ∫|f| (`norm_paperFT_sharp`).
- `Climb9.lean`: the sharp bound on |r| < 8, the plain bound beyond, slowing bands of width 1 from
  2 to 12. `posAt_climb9 : PosAt (1/3)`.

- `SlowC.lean`: the slowing from the complex Stirling estimate ‖ψ(w) − log w + 1/(2w)‖ ≤ 3/t²:
  Re ψ(1/4+it) ≥ ½log(1/16+t²) − (1/8)/(1/16+t²) − 3/t² (`slowC`).
- `Climb10.lean`: those bounds as bands of width 1 from 2 to 11, the sharp pole-free bound on |r| < 7,
  the plain bound beyond. `posAt_climb10 : PosAt (3/8)`.

- `Climb11.lean`: bands of width 1/2 from 2 to 12 (slowing ≥ 0.55 above 12), sharp pole-free bound
  on |r| < 6.5, plain bound beyond. `posAt_climb11 : PosAt (2/5)`. What limits these bounds now is
  the plain bound |F|² ≤ L ∫|f|² at middle frequencies (7 to 13), not the low ones: pole-freeness
  already makes the low band cheap. Going further needs a sharper energy-concentration bound
  (prolate-type) or sharper slowing near its zero (r ≈ 6.3).

- `Optimal.lean`: the best bound at a single frequency. A pole-free curve is orthogonal to cosh(u/2)
  and sinh(u/2), so `paperFT_eq_kern`: F(r) = ∫ f(u)(e^{iru} − p cosh(u/2) − iq sinh(u/2)) du for any
  real p, q, and `norm_paperFT_sq_le_kern`: |F(r)|² ≤ ∫|f|² · ∫_{−h}^{h} |kernel|² (Cauchy–Schwarz
  on the support). Choosing p, q optimally makes this the exact maximum of |F(r)|²/∫|f|². An
  experiment (numerics, not a proof) suggests that this bound, with the Stirling slowing bounds of
  `SlowC`, carries space's positivity across the whole stretch with no births, up to reach log 2,
  with margin.
- `KernInt.lean`: the kernel integral in closed form (`kern_integral`, by an explicit antiderivative)
  and the optimal bound `norm_paperFT_sq_optimal`: for pole-free f of reach 2h,
  |F(r)|² ≤ ∫|f|² · (2h − P(r)²/(h + sinh h) − Q(r)²/(sinh h − h)), with
  P(r) = 2(r sin(rh) cosh(h/2) + ½ cos(rh) sinh(h/2))/(r²+¼) and
  Q(r) = 2(½ sin(rh) cosh(h/2) − r cos(rh) sinh(h/2))/(r²+¼). Next: certified values of sin and cos at
  the band points, then the assembly up to reach close to log 2.
- `Trig.lean`: certified sine and cosine (`trig_cert`): for |θ| ≤ 4, cos θ and sin θ are within
  1/40000 of their degree-17 Taylor polynomials (complex exponential bound at x = iθ).
- `Helpers.lean`: the kernel energy in closed form as a function of r (`kint_closed`), its mirror
  symmetry (`kint_neg`), moving the frequency inside a band (`kint_shift`: K(r) ≤ (1+ε)K(ρ) +
  (1+1/ε)(r−ρ)²·2h³/3), a product lower bound, and certified cosh and sinh (`hyp_cert`).

- `Prelude.lean`, `Climb12.lean`: **the climb to reach 0.69.** 42 frequency bands of width 1/4 up to
  10.5; at each band's midpoint the optimal kernel energy is certified (`kint_bound` with certified
  sin, cos, cosh, sinh), moved across the band (`G_band`), and chained into band energies
  (`int_annulus'`); the slowing is a step function on the same bands. `space_positive_climb12`,
  `posAt_climb12 : PosAt (69/100)`. The design ratio (cost / budget) is 0.87. This covers the
  stretch with no births up to 0.69, just short of log 2 ≈ 0.6931 where the first birth (n = 2)
  is read.

- `Margin.lean`: the same assembly keeping the surplus: `space_margin_069`: ∫|F|²·slowing ≥ (3/10)·∫|f|²
  for every pole-free curve of reach 0.69 (so space's energy is at least (3/(20π))·∫|f|²).
- Beyond log 2 (experiment, numerics, not a proof): the per-frequency (trace) method fails as soon
  as the first birth n = 2 is read. In frequency the birth is a full-size oscillating weight
  −√2 log 2 · cos(r log 2), and the trace bound adds the worst case frequency by frequency (cost/budget
  ≈ 1.4 already at reach 0.70, exact slowing). In physical space the same birth only couples the two
  edges of the curve, which are a distance log 2 apart and of width L − log 2. Crossing it needs
  space's energy to control the mass on those edges. That is an eigenvalue-type estimate, not a
  frequency-by-frequency one: it is the open part of the step at the first birth.

- **Experiment (numerics, not a proof): how much room the step has.** `n/experiments/eig_min.py`
  computes the smallest value of W(f)/∫|f|² over pole-free curves of reach L by Rayleigh–Ritz:
  Legendre polynomials up to degree 14, exact slowing, every birth read at reach L. Rayleigh–Ritz
  only overestimates the true minimum.

  | reach L | 0.69 | 0.75 | 0.8 | 0.9 | 1.0 | 1.1 | 1.2 | 1.3 |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | min W/∫|f|² (≤) | 0.55 | 0.37 | 0.22 | 0.064 | 0.012 | 9·10⁻⁴ | 9·10⁻⁵ | 9·10⁻⁶ |

  The margin falls about tenfold for every 0.1 of reach past log 2. So a step that carries a margin
  from L to L + δ cannot run for all L. Every certificate would need precision shrinking
  exponentially, and the margin itself tends to 0. The recursive step needs an exact mechanism
  that keeps W ≥ 0 at zero margin (in Weil's form, the zeros), not an estimate with room to spare.

- `Tail.lean`: tools for a lower bound past log 2. `norm_tay`: ‖e^{ix} − Σ_{m<n} (ix)^m/m!‖ ≤ |x|^n/n!
  for every real x and every n (by induction, mean-value inequality). `norm_integral_sq_le`:
  Cauchy–Schwarz on the support for any continuous kernel. `tail_low_freq`: a curve orthogonal to
  the polynomials of degree ≤ N has |T(r)|² ≤ ∫|t|²·2|r|^{2N+2}h^{2N+3}/((2N+3)((N+1)!)²), so its
  energy sits at high frequency, where the slowing is large and the births are outweighed. That
  is the coercive tail for a finite-dimensional (Galerkin) lower bound at the first birth.

- `Edge.lean`: `pair_edges`: for f within [−h, h] and 0 ≤ x ≤ 2h,
  |k(x)|² ≤ ∫_{[x−h, h]} |f|² · ∫_{[−h, h−x]} |f|² (with `cs_Icc`, Cauchy–Schwarz on an interval). At reach
  log 2 + w, the first birth reads k(log 2), so it couples only the two edges of width w. What
  remains open at the first birth is to show space's energy (with its margin) controls the edge mass.

- **Experiment (numerics): the circle.** `n/experiments/circle_samples.py`. Closing the window into a circle of
  length L reads the weight w = slowing − births only at r_k = 2πk/L. Negative samples: 1 at L ≤ 1.0, 3 at
  1.2, 14 at 2, 49 at 3, 115 at 5. The plainly sampled circle form is therefore not positive, and it is a
  different form from the line form (which is positive exactly when the zeros sit on the line). So plain
  sampling cannot carry the step. Connes–Consani's zeta cycles use a finer subspace, not plain sampling.

**Status.** Lean-checked, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Proved: PosAt (69/100). Open:
the last sliver from 0.69 to log 2 (still no births), and every reach beyond log 2, where births enter through the
cross Cauchy–Schwarz of 125.
