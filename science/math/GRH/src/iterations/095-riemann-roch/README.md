# 095 — Step 5.1: Riemann–Roch on the square, by the classical steps

Hodge index on the square is proved from Riemann–Roch on the square (094). Riemann–Roch on a surface
is proved from Riemann–Roch on its curves: for a curve C on the surface,
χ(D) − χ(D − C) = χ(D restricted to C), Riemann–Roch on C computes the right side, and induction on
D gives χ(D) = ½ D·(D − K) + χ(O). This iteration copies those steps.

**Step 5's pieces:** 5.1 Riemann–Roch on the square (5.1a line, 5.1b restriction, 5.1c induction),
5.2 effectivity, 5.3 ampleness. With all three, 094's argument gives Hodge index, which is step 5.

## Step 5.1a: Riemann–Roch on the line — done

For an Arakelov divisor of degree d on the line (Spec ℤ with its ruler),
h⁰(D) = log Θ(e^(−2d)), with Θ(t) = Σ_n e^(−π n² t) (057's see-through function; van der Geer–Schoof).
The canonical divisor has degree 0.

`N.RiemannRoch.riemann_roch` (`LineRR.lean`): **h⁰(D) − h⁰(K − D) = deg D**, from 057's
`seeTheta_self_dual`. Fresh build: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
N1 package: 52,315 declarations, audit and fresh-kernel replay passed, no `sorryAx`, standard axioms
(`n1-package/receipt.json`; request `N/src/requests/lean/line-riemann-roch.json`).

`PiSeeThrough.lean` is 057's file, copied unchanged so the build has its import beside it.

## Step 5.1b: restriction to a curve on the square — next

For a curve C on the square and a curve D: χ(D) − χ(D − C) = χ(D|_C), with D|_C a divisor on C
of degree D·C. This needs h⁰ for curves on the square, defined so that D·C is Weil's pairing (093).

## Step 5.1c: induction — after 5.1b

χ(D) = ½ D·(D − K) + χ(O) on the square, then 094's law Grow.

## Test: Connes–Consani's scaling site as the candidate for 5.1b

Sources: Connes–Consani, "The Scaling Site" (arXiv:1507.05818, Thm 6.5, Thm 6.7) and "The
Riemann–Roch strategy: Complex lift of the Scaling Site" (arXiv:1805.10501, §1, §3.1, §3.4), read
through their ar5iv HTML. §4.3–6 of the second paper were not read verbatim.

| what 5.1b needs | Connes–Consani | result |
| --- | --- | --- |
| Riemann–Roch on the curves of the square | on each periodic orbit C_p = R₊*/p^ℤ (step 1's birth p): Dim H⁰(D) − Dim H⁰(−D) = deg D, real dimensions and degrees, no genus term (Thm 6.7); Jacobian ℤ/(p − 1)ℤ (Thm 6.5) | **supplied**, on curves |
| intersection numbers = Weil's pairing | s(f, f) = D·D for D = ∫ f(λ) Ψ_λ d*λ, Ψ_λ the Frobenius correspondences; D·D' = ⟨D ∗ D̃', Δ⟩ with Λ(n) at n (1805.10501, eq. (13), (14)) | **agrees with 093**: the same pairing, the same births term |
| h⁰ and χ for curves on the square | "the problem, which is still open at this time, has to do with an appropriate definition of the sheaf cohomology (as idempotent monoid) H¹" on the square (1805.10501, §1) | **missing** |
| Riemann–Roch on the square with topological side ½ D·D | their step 3, "a Hirzebruch–Riemann–Roch formula on Γ², whose topological side 1/2 c₁(E)² is 1/2 s(f,f)", "the most problematic" (§3.4) | **missing** |
| effectivity | their steps 4–5: positivity of s(f, f) gives H⁰ of a lifted divisor; tropical descent makes D(f) effective (§3.4) | proposed, not proved in the part read |

**Result.** The candidate supplies Riemann–Roch on the square's curves C_p, and its intersection
numbers are 093's (Weil's pairing). It does not supply h⁰ or χ on the square: Connes and Consani
state that defining H¹ on the square of the scaling site is open, and call the square's
Riemann–Roch the most problematic step of their strategy. Their strategy is 5.1 and 5.2 in this
numbering. 5.1b stays open.

## Status

5.1a is proved (Lean, standard axioms; N1 package passed, 52,315 declarations). The scaling site supplies Riemann–Roch
on the square's curves C_p but not on the square (open by its authors' account). 5.1b and 5.1c are open. Step 5 and
RH remain unproved here.
