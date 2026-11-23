# 098 — The square with L² coefficients and von Neumann dimension

Read against [096](../096-signed-h1/README.md) (exact subtraction) and
[097](../097-integral-square/README.md) (real dimensions). Together they force Hilbert-space
coefficients with von Neumann (type II) dimension. This iteration tests that square against what
5.1b needs.

## The space

The square's points are pairs of adele classes (all clocks at once with the ruler, up to growing by
fractions); growing acts by the scaling action of ℝ₊*, step 1's motion on every clock. The Hilbert
space is L² of the adele class space, where Connes (Selecta Math. 5, 1999; arXiv:src/math/9811068)
writes Weil's explicit formula as a trace formula.

## What each piece of 5.1b becomes

| piece | in the L² square | status |
| --- | --- | --- |
| exact subtraction | Hilbert spaces | **holds** |
| real dimensions | von Neumann dimension | **holds** |
| additivity: χ(D) − χ(D − C) = χ(D on C) | von Neumann dimension is additive on exact sequences, so the restriction formula's shape is automatic once the sheaves O(D) exist as Hilbert modules | **holds in form** |
| Γ_λ · Δ = Weil's terms (step 1 on the square) | Connes's trace formula: the trace of growing by λ, restricted to the diagonal, is the explicit formula term by term (Lefschetz form), each birth p weighted log p | **proved semilocally** (Connes 1999); the global version with all births is equivalent to RH |
| the quadratic term: χ(D) = ½ D·D + … with D·D Weil's pairing | positivity of the trace pairing on curves meeting neither fibre | **this is step 5 again**: Connes, RH ⇔ positivity of the Weil distribution; Connes–Consani–Marcolli, RH ⇔ positivity of the trace pairing on the cyclic-homology H¹ |

## Result

The L² square has everything 5.1b needs except the one thing that carries the content: the
quadratic law for χ, which is the positivity of the trace pairing, and that positivity is
equivalent to RH. The proven parts of the ladder are the same as in step 5's birth-by-birth
breakup:

- **No birth (archimedean place):** Connes–Consani 2021, Theorem 1: Weil's form ≥ Tr(ϑ(f) S ϑ(f)*)
  for support in [2^(−½), 2^(½)], a trace of a positive operator (Sonin projection) (084).
- **Birth 2 (S = {∞, 2}):** the semilocal version is proposed by Connes–Consani and not proved;
  084's Target M is that statement, with home counted once.

So in the L² square, 5.1b reduces to Target M and its successors, one birth at a time.

## Status

The L² square realizes exact subtraction, real dimensions, additivity, and (semilocally) the
intersection numbers. Its Riemann–Roch quadratic law is positivity of the trace pairing,
equivalent to RH; proven for no births, open from the birth 2 (Target M). RH is not proved here.
