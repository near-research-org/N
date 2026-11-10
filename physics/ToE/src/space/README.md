# Space, in N1 and checked in Lean

The locked model of space ([MODEL.md](../MODEL.md) §2): the parts that are mathematics.

## N1 statement

1. **Lengths multiply.** The quaternions keep lengths when multiplying, so they are a clean number
   system.
2. **Directions.** A direction in space is a quaternion with no real part, one of its three turning
   parts.
3. **Turning keeps a direction a direction.** Turning by a quaternion q (v ↦ q v q̄) keeps a
   direction a direction.
4. **Turning keeps lengths,** for a unit quaternion.
5. **No origin.** Shifting every point by the same amount changes no distance.
6. **The cross product** (the turning part of forces) is at right angles to both arrows.
7. **Its size is the area between them:** |a × b|² = |a|²|b|² − (a·b)² (Lagrange).

## Numerics (theorems confirmed, not proofs)

- **Only sizes 1, 2, 4, 8 keep lengths.** Size 16 fails (suite/algebra.py).
- **Cross products only in 3 and 7 directions,** found by a blind search (suite/cross.py).
- **Symmetries.** The quaternions have 3 (turning in space). The octonions have 14, of which 8 keep
  one unit fixed (colour's SU(3) on 3 complex directions) and 3 keep a quaternion part fixed.

## Lean

[Space.lean](Space.lean) checks items 1–7:
- `lengths_multiply`, `turn_keeps_direction`, `turn_keeps_length`, `no_origin`;
- `cross_right_angles`, `cross_length`.

It uses Lean 4.34.1 with Mathlib, built the same way as [time](../time/README.md). There is no
`sorry`, and the axioms are only Lean's standard ones.

## Through N1's prover

On 2026-11-05 this file went through Codex's `n` pipeline:
1. `n build` with the slice environment;
2. `n import lean` with the named roots in
   [n1-requests/space.json](../n1-requests/space.json);
3. `n check`: source audit plus replay in a fresh trust-zero kernel. Every check passed; the axioms
   are `propext`, `Classical.choice` and `Quot.sound`;
4. `n install`, into the local registry.

## Status

- **Lean-checked:** the mathematical structure of space.
- **Numerics:** the uniqueness theorems (Hurwitz, Massey). They are known theorems, not yet imported.
- **Put in, not derived:** why nature uses the quaternions for space and the octonions for colour.
