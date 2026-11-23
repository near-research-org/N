# The combinatorial hierarchy, counted and checked

## N1 statement

Spins compose by multiplying signs, which is adding mod 2. Take n independent spins.
- **A closed set** is a set of spins that stays closed when they compose. There is one for every
  nonempty choice of the n spins: 2ⁿ − 1 in all.
- **The next level.** Each closed set is marked by an operator, and the operators are the next
  level's spins.
- **The room.** A level on d dimensions has room d² for the next.

Checked statements:
1. n spins have 2ⁿ − 1 nonempty choices.
2. Starting from 2: levels 3, 7, 127, each fitting its room (4, 16, 256). The next, 2¹²⁷ − 1, does
   not fit in 65536, so the hierarchy stops. 3 + 7 + 127 = 137.
3. Starting from 1 never grows (2¹ − 1 = 1).
4. Starting from 3 or more spins, the second level has no room: 2^(2^s − 1) − 1 > (s²)².

So 2 is the only start that builds more than two levels.

## Lean

[Hierarchy.lean](Hierarchy.lean) checks `nonempty_choices`, `from_two`, `sums`, `from_one` and
`from_three_or_more`. There is no `sorry`. The axioms are only Lean's standard ones: `propext`,
`Classical.choice` and `Quot.sound`.

## Through N1's prover

On 2026-11-05 this file went through Codex's `n` pipeline:
1. `n build` with the slice environment;
2. `n import lean` with the named roots in
   [n1-requests/hierarchy.json](../n1-requests/hierarchy.json);
3. `n check`: source audit plus replay in a fresh trust-zero kernel. Every check passed; the axioms
   are `propext`, `Classical.choice` and `Quot.sound`;
4. `n install`, into the local registry.

## Status

- **Counting:** N proof, Lean-checked.
- **The explicit construction over Z2** (3, 7 and 127 independent operators found): numerics, in
  [suite/hierarchy.py](../suite/hierarchy.py).
- **The physics, not derived:**
  - why the running sums are the strengths' inverses (137 for electricity, 2¹²⁷ + 136 for gravity);
  - the 0.036.
