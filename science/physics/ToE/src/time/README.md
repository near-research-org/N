# Time, in N1 and checked in Lean

The locked model of time ([MODEL.md](../MODEL.md) §1), stated in N1 and checked by a fresh Lean
kernel. This covers time only. The rest of the theory (space, force) is not stated yet, so this file
connects to nothing physical yet.

## N1 statement

Ticks are placements of 𝒩 in a line, counted from home, with +1 as the step. Level m is the
clock that comes home every m ticks. A tick is home on level m when m's period divides it.

1. **Every finite level cycles:** tick t and tick t + m read the same on level m.
2. **Levels agree:** if m divides n, the level-m clock reads the level-n clock. Together, the
   levels make one ring with every period (the profinite ring).
3. **Home is the Big Bang:** tick 0 is home on every level.
4. **The whole never closes:** only tick 0 is home on every level.
5. **The mirror around home:** a tick and its mirror (−t) come home on the same levels.
6. **Growing:** a tick home on level m stays home when multiplied by anything.
7. **Ticking runs straight through independent clocks:** for coprime a and b, level ab is the
   pair of levels a and b (Chinese remainder). So a tick is one straight step on every prime circle at
   once.
8. **Births are first homecomings:** a tick n ≥ 2 where no earlier level comes home is exactly a
   prime.

## N proof, laws used

- **Laws:** the line of ticks with +1 (sequential placement), the period/divisibility law, and
  multiplication as growing.
- **Arithmetic:** the integers and their quotients ℤ/m, as standard library. This does not derive
  arithmetic from bare 𝒩.
- **Item 8** is also proved in the process form in [078](https://github.com/near-research-org/GRH/blob/main/src/iterations/078-birth-certificate/README.md)
  (`birth_iff_prime`, with the Matula–Göbel flowers).

## Lean

[Time.lean](Time.lean) checks items 1–8 with Lean 4.34.1 and Mathlib (Codex's slice, as in 078):
- `level_cycles`, `levels_agree`, `bang_home`, `only_bang_home_everywhere`;
- `mirror`, `growing_keeps_home`, `straight`, `birth_iff_prime`.

There is no `sorry`. The axioms are only Lean's standard ones: `propext`, `Classical.choice` and
`Quot.sound`.

To check it:

```sh
slice=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice
export LEAN_PATH="$slice/.lake/build/lib/lean"; for p in "$slice"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean Time.lean
```

## Next

- **State the ring as the product of the prime towers:** Ẑ = ∏ ℤ_p, once Codex's library import
  brings in the p-adic numbers.
- **Then the adeles:** time × space.

## Through N1's prover

On 2026-11-05 this file went through Codex's `n` pipeline:
1. `n build` with the slice environment;
2. `n import lean` with the named roots in
   [n1-requests/time.json](../n1-requests/time.json);
3. `n check`: source audit plus replay in a fresh trust-zero kernel. Every check passed; the axioms
   are `propext`, `Classical.choice` and `Quot.sound`;
4. `n install`, into the local registry.

## Status

- **Time's structure:** N1 statement, N proof, Lean-checked.
- **Not stated yet:**
  - time as energy (Noether);
  - the arrow as drift from home;
  - the exchange rate between ticking and growing (the eras);
  - RH as the consistency of the two times.
  These need the force or remain open.
