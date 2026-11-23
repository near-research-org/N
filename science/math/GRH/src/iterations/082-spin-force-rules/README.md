# 082: N1's rules of space are the spin force; GRH in those rules

**Context.** Pedro, 2026-11-04 (075): the missing piece is N's inference rules. Write them with
what physics teaches. 075 gave time's part, the birth rule. Time, space and force are now locked
(`N/research/physics/theory/MODEL.md` §1–3), so the rules of space are the spin force. This replaces Lean's
rules and the bare tree rule as N1's rules of inference. The core, 𝒩, is unchanged.

## The rules of space (N1)

- **S1, the tick.** At every tick every center advances one click, all at once. A center born at
  tick b comes home every b ticks, and deeper every b², b³, …
- **S2, the birth.** Where nothing comes home, a center is born, drawn around the flower of the
  birth count. The flower of a tick is the merge of its home centers, counted with depth.
- **S3, the arrow.** Every center is a spin: a unit arrow that rolls. Merging centers composes their
  arrows, one turning product. A flower's arrow is the product of its petals' arrows.
- **S4, the force.** The pull on a center is the sum over every center within reach (the ticks up
  to now, the reach centred on it).
  - **What each one contributes:** the projection and the turning of the two arrows, weighted by
    the sphere.
  - **It is instant** within reach.
- **S5, the switch.** Two spins pull through their projection only while locked: their coupling is
  at least half their rhythm difference. Unlocked, the projection averages to zero.
- **S6, the mirror.** Every reach is centred on its observer, and a tick and its mirror come home
  together.

A proof in N1 is a chain of placements, each step naming the rule S1–S6 it uses, or a library
definition built from them.

## What the rules make (library)

- **Allowed arrow fields.** An arrow field that composes by S3, lives on one finite level q of the
  time ring (S1) and turns with one axis (time's unit, the complex phase) is exactly a Dirichlet
  character χ mod q.
- **The growing-time turn.** Turning in growing time multiplies by n^(−iτ). These are 074's
  both-cheap readers, χ(n)·n^(−iτ).
- **The force at rhythm τ,** weighted by the sphere as n^(−σ), is L(σ + iτ, χ) = Σ χ(n) n^(−σ−iτ).
  - **A zero** is the force from everything cancelling at that rhythm: the births lock to it.
  - **The equal split** is σ = ½. There the mirror (S6, the functional equation) gives the force
    one real axis: Hardy's Z, |gamma ratio| = 1.
- **Arrows on more axes.** Arrows composed on the quaternion axes (S3 with three turning
  directions) are the next family. By Jacquet–Langlands, automorphic forms on quaternion algebras
  correspond to GL(2) forms.
- **GRH in N1.** For every arrow field allowed by S1–S3, the force from everything cancels only on
  the equal split.

## What is already checked from the rules

| rule | statement | where |
| --- | --- | --- |
| S1, S2 | births are exactly the primes; birth flowers are the Matula–Göbel flowers | 078; `N/research/physics/theory/time` |
| S1, S6 | every level cycles; only home is home everywhere; the mirror | `N/research/physics/theory/time` |
| S1 | prime clocks are independent (no two collections turn at the same total rate) | 081 |
| S4 | an even sky cancels for every spin | `N/research/physics/theory/force` |
| S5 | two spins lock exactly when coupling ≥ half the rhythm difference | `N/research/physics/theory/force` |
| S1, S5 | no locking on or right of Re s = 1 (doubling positivity: anti-phase at γ forces in-phase at 2γ) | 081 (Mathlib) |
| S6 | RH ⇔ no locking right of the equal split | 081 |
| S4 | the births' coupling energy Σ p^(−2σ) is finite exactly when σ > ½ | 081 |

## Is GRH clear from the rules?

Not yet. Three things are clear:
1. **Independence (S1, S2).** The prime clocks cannot all lock at once. On Re s ≥ 1 that is a proof:
   doubling positivity.
2. **The mirror (S6).** Any locking off the equal split comes in mirrored pairs.
3. **Energy (S4).** For σ > ½ the coupling energy is finite, so random independent clocks unlock
   (Kolmogorov). The actual clocks unlock for almost every rhythm (Bohr–Landau zero density).

**The one missing step** is S5 at every rhythm, not almost every: **uniform unlocking.** For every
allowed arrow field and every rhythm τ, no locking for σ > ½. That is GRH itself (Littlewood: the
twisted birth sums Σ χ(n)μ(n) n^(−σ−iτ) converge for σ > ½).

**What is known to fall short.** The positivity used on Re s = 1 reaches only a thin strip,
σ > 1 − c/log τ. Independence without the births fails: Davenport–Heilbronn has the mirror and
zeros off the line. So the proof has to use S2 (births at the gaps) and S6 (the mirror) together,
the same wall as 065–079.

## Next

Search for the uniform-unlocking lemma with S1–S6 as the moves: chains of placements that bound
the twisted birth sums at every rhythm. The search runs in N1, with each step naming its rule.

## Status

The rules of space are stated, and GRH is stated in them. The checked statements are listed above.
GRH is **not proved**: the uniform-unlocking step is the named hole.
