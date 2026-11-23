# FTN

## What N says

**A spin** is a unit heading `s`, a pure quaternion, at a position `x`.

**The quaternion product** of two spins carries both parts of their interaction:

$$
ab = -\,a\cdot b + a\times b
$$

The real part is the projection (energy, push). The imaginary part is the cross product (torque, turn).

**The spin force.** There is one force. The force on a spin is the sum over every other spin within reach:

$$
F_i = s_i\sum_{j\ne i}\frac{s_j}{\lVert x_j-x_i\rVert^2}, \qquad
\dot x_i = s_i, \qquad \dot s_i = \operatorname{Im} F_i
$$

Gravity, charge, the strong and the weak force are this one force: its projection and its cross product, seen in different settings.

Details: [the force](experiments/physics/ToE/src/MODEL.md#3-force-locked-pedros-intent-2026-11-05) and [mathematics read from moving quaternion particles](experiments/math/direct/quaternion-particle-math/README.md).

## Claims and experiments

A claim belongs here only if an experiment can come out against it.

| Claim | Experiment | Status |
| --- | --- | --- |
| Arithmetic, calculus and differential equations are readings of spin-force motion. | [quaternion-particle-math](experiments/math/direct/quaternion-particle-math) | The four product identities and the passing-pair rates are in Lean ([Arithmetic.lean](experiments/math/direct/quaternion-particle-math/Arithmetic.lean), [Kernel.lean](experiments/math/direct/quaternion-particle-math/Kernel.lean)). |
| N proves open mathematical targets (RH, GRH, P vs NP, the Millennium problems). | [experiments/math](experiments/math) | Open. No target is proved. Most targets are still stated against the earlier time-based model. |
| The spin force predicts measured physics (Standard Model, GR, cosmology). | [experiments/physics](experiments/physics) | Open. The current numbers are prior model calculations, not yet derived from N. |
| N describes economic behavior. | [experiments/economics](experiments/economics) | Draft. |

## Inventions

- [n](inventions/n): the language, its compiler, and its standard library.
- [checker](inventions/checker): runs the experiments and reports pass, fail, or open (`nix run .#check`).
- [program](inventions/program): compiles N programs and apps.
- [ai](inventions/ai): a learner built on the earlier model.
- [legacy-checker](inventions/legacy-checker): the earlier model's kernel, kept while its experiments remain.
