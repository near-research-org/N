# 090 — The large walk and the agreeing line (step 2)

## N1 statement

- **L:** the walk exceeds C·N^(1/2+ε) at some tick. This is the negation of `rh.littlewood`
  (`N/src/lang/lib/rh.n1`), the birth-universe inequality.
- **G:** counting and composition agree on the line the birth rule draws. Lean: 066
  `agreeing_line_unique`, 078 `Birth.lean`. In N1 so far only for finite ticks (`lib/movie.n1`, `merge.*`).
- **Step 2:** `imp(L, not(G))`, a large walk breaks agreement. With `agreeing_line_unique`, this
  would finish the elimination argument.

## N proof (kernel-checked, `large_walk.n1`)

- `step2.collapse`: G, imp(L, not(G)) ⊢ not(L). With agreement, step 2 gives the inequality.
- `step2.of.small`: not(L) ⊢ imp(L, not(G)). The inequality alone gives step 2.

Laws used: logic only (mp, absurd, lem, or.elim, ded). No rules of space.

```sh
N1_PATH=src/iterations/090-large-walk python3 N/src/lang/n1.py check large_walk
```

7 theorems checked by the N1 kernel; no other prover called.

## What this shows

Agreement holds at every tick with no assumption on the walk (078). So step 2 and the
birth-universe inequality are the same statement: proving step 2 means proving the inequality
directly. Elimination through uniqueness gives no shortcut. The work is a derivation, from the
birth rule, of a bound on the walk itself.

## Status

N proof of the equivalence, checked by the N1 kernel. Step 2 and the birth-universe inequality
remain open. RH is not proved here.
