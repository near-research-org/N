# 107 — Idea 4: the sections that cut out the square's diagonal and growth graphs

Step 5.2 (effectivity) needs sections on the square whose zero sets are its curves: classically x − y
for the diagonal Δ and y − λx for the graph Γ_λ. The integers have no subtraction there. The idea: use
the kernel's own equality of placements instead, and work on the two-time square, where points are
clock states up to growing by fractions (099).

## N1 statement (`N/src/lang/lib/grow.n1`, kernel-checked)

On the Q-clock a point is S = it(N, H). S and S₂ = it(N₂, H) are **the same point of the quotient** when
growing S by a unit U (a growth with an inverse V: U·V clicks are one click) gives S₂.

| theorem | says |
| --- | --- |
| `unit.one` | one click is a unit |
| `same.refl` | growing by one click changes nothing: the relation is reflexive |
| `unit.inv` | the inverse of a unit is a unit |
| `same.symm` | if U takes N to N₂, its inverse takes N₂ back to N: symmetric |
| `same.trans` | U₁ then U₂ is U₁·U₂: transitive |
| `unit.mult` | the product of units is a unit, with inverse the product of the inverses |

So "equal up to invertible growth" is an equivalence on every clock, and the units form a group under
growing: the quotient the two-time square is built on is defined natively, with no new rule.

**The section.** For a growth λ, s_λ(S) := "growing S by λ lands on S's own point of the quotient".
Its zero set is Γ_λ ∩ Δ:

- **Growth by a birth P:** every state off P's clock is in the zero set: growing by P and then by its
  inverse K returns it (`orbit.return`, 092), and K is a unit (`unit.inv`). The part on P's own clock
  stays home (`orbit.home.part`). So the zero set is the birth's whole circle C_p.
- **Mixed growth (two or more births):** the births' steps are dense on the ruler and close no circle
  (`two_births_dense`, 099, Lean), so the zero set carries no length.
- **No growth (λ = 1):** every point is in it: the diagonal itself, with its divergent self-intersection
  (093).

With the ruler's weights (099: circle length log p), the zero sets have exactly Weil's intersection
numbers Γ_λ · Δ = Λ(λ).

## The plain equality section fails, and why the quotient is needed

Without the quotient (points = clock states), the section "growing by λ fixes S" cuts out Δ exactly,
but counts gcd(λ − 1, M) points at level M (099 (a)): it sees nothing of the births. The quotient by
invertible growth is what makes its zero sets the circles C_p.

## What this gives 5.2, and what it does not

- **Gives:** native sections whose zero sets are the square's diagonal and growth graphs, on the right
  square, with the right intersection numbers. On each circle C_p, effectivity holds (Connes–Consani,
  Thm 6.7: positive degree ⇒ equivalent to an effective divisor; 094).
- **Does not give:** sections for the general curves D_f = ∫ f(λ) Ψ_λ d*λ (blends of growth graphs), and
  h⁰ for them. 5.2 needs "carries a section ⇒ effective" for those. The next step is to build their
  sections as products of the s_λ, using `unit.mult`.

## Status

Kernel-checked: the quotient relation and the unit group (six theorems, 445 in the module), and the
zero sets for growth by a birth (`orbit.return`, `orbit.home.part`). Mixed growths: Lean (099). 5.2 for
general curves on the square remains open. RH is not proved here.
